import AbcLFunctions.EulerRestoration

/-! A conductor-uniform lower bound for the actual omitted Euler factors. -/

namespace AbcLFunctions

open scoped BigOperators

noncomputable section

/-- Each affine fiber of a Weierstrass equation has at most two points. Counting the affine
fibers and the point at infinity gives a uniform bound in every characteristic. -/
theorem weierstrassPoint_card_le_two_mul_add_one {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) : Nat.card W.toAffine.Point ≤ 2 * Nat.card F + 1 := by
  classical
  let Y (x : F) := {y : F // W.toAffine.Equation x y}
  have hY (x : F) : Nat.card (Y x) ≤ 2 := by
    by_cases hex : Nonempty (Y x)
    · let y₀ := Classical.choice hex
      let encode (y : Y x) : Bool := if y = y₀ then true else false
      have hother (y : Y x) (hy : y ≠ y₀) : (y : F) = -((y₀ : F) + W.a₁ * x + W.a₃) := by
        have h₁ := (WeierstrassCurve.Affine.equation_iff' _ _).mp y.property
        have h₀ := (WeierstrassCurve.Affine.equation_iff' _ _).mp y₀.property
        have hfactor : ((y : F) - y₀) * ((y : F) + y₀ + W.a₁ * x + W.a₃) = 0 := by
          linear_combination h₁ - h₀
        have hyv : (y : F) ≠ (y₀ : F) := fun h => hy (Subtype.ext h)
        have hsum := (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hyv)
        linear_combination hsum
      have hinj : Function.Injective encode := by
        intro y z h
        by_cases hy : y = y₀ <;> by_cases hz : z = y₀
        · exact hy.trans hz.symm
        · simp [encode, hy, hz] at h
        · simp [encode, hy, hz] at h
        · exact Subtype.ext ((hother y hy).trans (hother z hz).symm)
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective encode hinj
    · let _ : IsEmpty (Y x) := not_nonempty_iff.mp hex
      simp
  let coords : W.toAffine.Point → Option (Σ x : F, Y x)
    | .zero => none
    | .some x y hy => some ⟨x, ⟨y, hy.1⟩⟩
  have hinj : Function.Injective coords := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [coords]
    obtain ⟨h, h'⟩ := h
    subst_vars
    exact congrArg Subtype.val (eq_of_heq h')
  let _ : Fintype F := Fintype.ofFinite F
  let _ (x : F) : Fintype (Y x) := Fintype.ofFinite _
  let _ : Finite W.toAffine.Point := Finite.of_injective coords hinj
  have hc := Nat.card_le_card_of_injective coords hinj
  rw [Finite.card_option, @Nat.card_eq_fintype_card (Σ x : F, Y x) _, Fintype.card_sigma] at hc
  apply hc.trans
  rw [@Nat.card_eq_fintype_card F _, Nat.mul_comm 2]
  apply Nat.add_le_add_right
  calc
    (∑ x : F, Fintype.card (Y x)) ≤ ∑ _ : F, 2 := by
      exact Finset.sum_le_sum fun x _ => by simpa only [Nat.card_eq_fintype_card] using hY x
    _ = Fintype.card F * 2 := by simp

section LocalField

open IsLocalRing

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

/-- The local Euler factor at one is at least two fifths, without a restriction on reduction. -/
theorem localEulerAtOne_lower_of_residueCard (hq : 2 ≤ Nat.card (ResidueField R)) :
    (2 / 5 : ℝ) ≤ localEulerAtOne R W := by
  let q := Nat.card (ResidueField R)
  have hq₂ : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpos : 0 < q := zero_lt_two.trans_le hq
  by_cases hg : (W.minimal R).HasGoodReduction R
  · let _ : Finite (ResidueField R) := Nat.finite_of_card_ne_zero hqpos.ne'
    let n := Nat.card ((W.minimal R).reduction R).toAffine.Point
    have hnpos : (0 : ℝ) < n := by
      exact_mod_cast (zero_lt_one.trans_le (weierstrassPoint_card_bounds ((W.minimal R).reduction R)).1)
    have hnUpper : (n : ℝ) ≤ 2 * (q : ℝ) + 1 := by
      exact_mod_cast weierstrassPoint_card_le_two_mul_add_one ((W.minimal R).reduction R)
    rw [localEulerAtOne_good R W hg hqpos]
    change (2 / 5 : ℝ) ≤ (q : ℝ) / n
    exact (le_div_iff₀ hnpos).mpr (by linarith)
  · have hbad := localEulerAtOne_bad_lower R W hg hq
    have hinv : (q : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq₂
    refine le_trans ?_ hbad
    change (2 / 5 : ℝ) ≤ (1 + (q : ℝ)⁻¹)⁻¹
    calc
      (2 / 5 : ℝ) ≤ (1 + (2 : ℝ)⁻¹)⁻¹ := by norm_num
      _ ≤ (1 + (q : ℝ)⁻¹)⁻¹ := inv_anti₀ (by positivity) (by linarith)

end LocalField

/-- For positive `N` the omitted product at `2N` is bounded below by `C N^(-δ)` uniformly
in the curve. Each local point-count bound is independent of the curve and of its conductor. -/
theorem rationalCanonicalOmittedEulerProduct_uniform_lower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (N : ℕ), 0 < N →
      C * (N : ℝ) ^ (-δ) ≤ rationalCanonicalOmittedEulerProduct E (2 * N) := by
  obtain ⟨C, hC, hlower⟩ := primeFactorProduct_lower (b := 5 / 2) hδ (by norm_num)
  refine ⟨C * (2 : ℝ) ^ (-δ), by positivity, fun E N hN => ?_⟩
  have hM : 0 < 2 * N := Nat.mul_pos (by decide) hN
  have hh := hlower (2 * N) hM (2 * N).primeFactors (fun _ hp => hp)
    (fun _ => (2 / 5 : ℝ)) (fun _ _ => by norm_num)
  have himage : (rationalOmittedPlaces (2 * N)).image rationalPlacePrime = (2 * N).primeFactors := by
    ext p
    constructor
    · rintro hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact mem_rationalOmittedPlaces.mp hv
    · intro hp
      obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p (Nat.prime_of_mem_primeFactors hp)
      exact Finset.mem_image.mpr ⟨v, mem_rationalOmittedPlaces.mpr hp, rfl⟩
  rw [← himage, Finset.prod_image rationalPlacePrime_injective.injOn] at hh
  have hbase : C * (2 : ℝ) ^ (-δ) * (N : ℝ) ^ (-δ) ≤
      ∏ _ ∈ rationalOmittedPlaces (2 * N), (2 / 5 : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
      (Nat.cast_nonneg N), mul_assoc] using hh
  unfold rationalCanonicalOmittedEulerProduct
  refine hbase.trans (Finset.prod_le_prod₀ (fun _ _ => by norm_num) fun v _ => ?_)
  exact localEulerAtOne_lower_of_residueCard (v.adicCompletionIntegers ℚ)
    (E.val.baseChange (v.adicCompletion ℚ))
    ((rationalPlace_residue_card v).symm ▸ (rationalPlacePrime_prime v).two_le)

end

end AbcLFunctions
