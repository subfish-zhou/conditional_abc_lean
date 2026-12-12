import AbcLFunctions.Curves
import AbcLFunctions.EulerBounds
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic

/-! Local Euler factor inequalities in (3.12). -/

open scoped BigOperators

namespace AbcLFunctions

/-- Affine Weierstrass coordinates and the point at infinity give a bound on
the number of nonsingular points over a finite field. -/
theorem weierstrassPoint_card_bounds {F : Type*} [Field F] [Finite F]
    (W : WeierstrassCurve F) :
    1 ≤ Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ (Nat.card F)^2 + 1 := by
  let coords : W.toAffine.Point → Option (F × F)
    | .zero => none
    | .some x y _ => some (x, y)
  have hinj : Function.Injective coords := by
    intro P Q h
    cases P <;> cases Q <;> simp_all [coords]
  let : Finite W.toAffine.Point := Finite.of_injective coords hinj
  have hupper := Nat.card_le_card_of_injective coords hinj
  rw [Finite.card_option, Nat.card_prod] at hupper
  exact ⟨Finite.card_pos, by simpa [pow_two] using hupper⟩

section LocalField

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)

/-- The actual Mathlib minimal-model Euler polynomial, inverted after
evaluation at the reciprocal residue cardinality. -/
noncomputable def localEulerAtOne : ℝ :=
  ((W.localPolynomial R).eval₂ (Int.castRingHom ℝ)
    (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹)⁻¹

theorem localEulerAtOne_good
    (hgood : (W.minimal R).HasGoodReduction R)
    (hq : 0 < Nat.card (IsLocalRing.ResidueField R)) :
    localEulerAtOne R W =
      (Nat.card (IsLocalRing.ResidueField R) : ℝ) /
        (Nat.card (((W.minimal R).reduction R).toAffine.Point) : ℝ) := by
  have hq' : (0 : ℝ) < Nat.card (IsLocalRing.ResidueField R) := Nat.cast_pos.mpr hq
  unfold localEulerAtOne WeierstrassCurve.localPolynomial
  rw [ite_eq_left hgood]
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_X_pow, Int.coe_castRingHom]
  push_cast
  let q : ℝ := Nat.card (IsLocalRing.ResidueField R)
  let n : ℝ := Nat.card (((W.minimal R).reduction R).toAffine.Point)
  change (1 - (q + 1 - n) * q⁻¹ + q * (q⁻¹)^2)⁻¹ = q / n
  have heval : 1 - (q + 1 - n) * q⁻¹ + q * (q⁻¹)^2 = n / q := by
    field_simp [show q ≠ 0 from hq'.ne']; ring
  rw [heval, inv_div]

theorem localEulerAtOne_split
    (hgood : ¬(W.minimal R).HasGoodReduction R)
    (hsplit : (W.minimal R).HasSplitMultiplicativeReduction R) :
    localEulerAtOne R W = (1 - (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹)⁻¹ := by
  simp [localEulerAtOne, WeierstrassCurve.localPolynomial, hgood, hsplit]

theorem localEulerAtOne_nonsplit
    (hgood : ¬(W.minimal R).HasGoodReduction R)
    (hsplit : ¬(W.minimal R).HasSplitMultiplicativeReduction R)
    (hmult : (W.minimal R).HasMultiplicativeReduction R) :
    localEulerAtOne R W = (1 + (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹)⁻¹ := by
  simp [localEulerAtOne, WeierstrassCurve.localPolynomial, hgood, hsplit, hmult]

theorem localEulerAtOne_additive
    (hgood : ¬(W.minimal R).HasGoodReduction R)
    (hmult : ¬(W.minimal R).HasMultiplicativeReduction R) :
    localEulerAtOne R W = 1 := by
  have hsplit : ¬(W.minimal R).HasSplitMultiplicativeReduction R :=
    fun h => hmult h.toHasMultiplicativeReduction
  simp [localEulerAtOne, WeierstrassCurve.localPolynomial, hgood, hsplit, hmult]

/-- The local inequality for a prime of bad reduction. -/
theorem localEulerAtOne_bad_lower
    (hgood : ¬(W.minimal R).HasGoodReduction R)
    (hq : 2 ≤ Nat.card (IsLocalRing.ResidueField R)) :
    (1 + (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹)⁻¹ ≤ localEulerAtOne R W := by
  let q : ℝ := Nat.card (IsLocalRing.ResidueField R)
  have hq' : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq
  have hqInv : q⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hq'
  have hinv_nonneg : 0 ≤ q⁻¹ := inv_nonneg.mpr (zero_le_two.trans hq')
  by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
  · rw [localEulerAtOne_split R W hgood hs]
    exact inv_anti₀ (by linarith : 0 < 1 - q⁻¹) (by linarith : 1 - q⁻¹ ≤ 1 + q⁻¹)
  · by_cases hm : (W.minimal R).HasMultiplicativeReduction R
    · rw [localEulerAtOne_nonsplit R W hgood hs hm]
    · rw [localEulerAtOne_additive R W hgood hm]
      exact inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + q⁻¹)

/-- The local factor at 2 is between 2/5 and 2, including good reduction.
An elementary point-count bound suffices at 2. -/
theorem localEulerAtOne_two_bounds (hq : Nat.card (IsLocalRing.ResidueField R) = 2) :
    (2 / 5 : ℝ) ≤ localEulerAtOne R W ∧ localEulerAtOne R W ≤ 2 := by
  by_cases hg : (W.minimal R).HasGoodReduction R
  · have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero (by rw [hq]; decide)
    have hcount := weierstrassPoint_card_bounds ((W.minimal R).reduction R)
    rw [hq] at hcount
    let n : ℝ := Nat.card (((W.minimal R).reduction R).toAffine.Point)
    have hn1 : 1 ≤ n := by dsimp only [n]; exact_mod_cast hcount.1
    have hn5 : n ≤ 5 := by dsimp only [n]; exact_mod_cast hcount.2
    have hn : 0 < n := zero_lt_one.trans_le hn1
    rw [localEulerAtOne_good R W hg (by rw [hq]; decide), hq]
    change (2 / 5 : ℝ) ≤ 2 / n ∧ 2 / n ≤ 2
    exact ⟨(le_div_iff₀ hn).2 (by linarith), (div_le_iff₀ hn).2 (by linarith)⟩
  · by_cases hs : (W.minimal R).HasSplitMultiplicativeReduction R
    · rw [localEulerAtOne_split R W hg hs, hq]
      norm_num
    · by_cases hm : (W.minimal R).HasMultiplicativeReduction R
      · rw [localEulerAtOne_nonsplit R W hg hs hm, hq]
        norm_num
      · rw [localEulerAtOne_additive R W hg hm]
        norm_num

end LocalField

/-- Combine the separate estimate at 2 and the bounds at the other primes
of the conductor into the finite product comparison of (3.12). -/
theorem omittedEulerProduct_pointwise_lower {N : ℕ} (hN : 0 < N) (factor : ℕ → ℝ)
    (hTwo : (2 / 5 : ℝ) ≤ factor 2)
    (hOdd : ∀ p ∈ N.primeFactors.erase 2, (1 + (p : ℝ)⁻¹)⁻¹ ≤ factor p) :
    (2 / 5 : ℝ) * (∏ p ∈ N.primeFactors.erase 2, (1 + (p : ℝ)⁻¹)⁻¹) ≤
      ∏ p ∈ (2 * N).primeFactors, factor p := by
  classical
  have hS : (2 * N).primeFactors = insert 2 (N.primeFactors.erase 2) := by
    rw [Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hN.ne',
      Nat.prime_two.primeFactors]
    ext p
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_erase]
    grind
  rw [hS, Finset.prod_insert (Finset.notMem_erase 2 N.primeFactors)]
  refine mul_le_mul hTwo (Finset.prod_le_prod₀ (fun p _ => by positivity) hOdd)
    (Finset.prod_nonneg (fun p _ => by positivity)) ?_
  exact (by norm_num : (0 : ℝ) ≤ 2 / 5).trans hTwo

/-- Good reduction of an elliptic curve over the rationals at a finite prime. -/
noncomputable def rationalGoodAt (E : RationalCurve) (p : ℕ) : Prop :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    ((E.val.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p]
  else False

/-- The local factor evaluated at one via the model over the p-adics. -/
noncomputable def rationalEulerAtOne (E : RationalCurve) (p : ℕ) : ℝ :=
  if hp : p.Prime then
    letI : Fact p.Prime := ⟨hp⟩
    localEulerAtOne ℤ_[p] (E.val.baseChange ℚ_[p])
  else 1

theorem padicResidue_card (p : ℕ) [Fact p.Prime] :
    Nat.card (IsLocalRing.ResidueField ℤ_[p]) = p := by
  rw [Nat.card_congr PadicInt.residueField.toEquiv, Nat.card_eq_fintype_card, ZMod.card]

theorem rationalEulerAtOne_two_bounds (E : RationalCurve) :
    (2 / 5 : ℝ) ≤ rationalEulerAtOne E 2 ∧ rationalEulerAtOne E 2 ≤ 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa only [rationalEulerAtOne, dite_eq_left Nat.prime_two] using
    localEulerAtOne_two_bounds ℤ_[2] (E.val.baseChange ℚ_[2]) (padicResidue_card 2)

theorem rationalEulerAtOne_bad_lower (E : RationalCurve) {p : ℕ} (hp : p.Prime)
    (hbad : ¬rationalGoodAt E p) :
    (1 + (p : ℝ)⁻¹)⁻¹ ≤ rationalEulerAtOne E p := by
  let : Fact p.Prime := ⟨hp⟩
  have hbad' : ¬((E.val.baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] := by
    simpa only [rationalGoodAt, dite_eq_left hp] using hbad
  simpa only [rationalEulerAtOne, dite_eq_left hp, padicResidue_card] using
    localEulerAtOne_bad_lower ℤ_[p] (E.val.baseChange ℚ_[p]) hbad'
      ((padicResidue_card p).symm ▸ hp.two_le)

/-- The product of the central local factors at the primes omitted for N. -/
noncomputable def rationalOmittedEulerProduct (E : RationalCurve) (N : ℕ) : ℝ :=
  ∏ p ∈ (2 * N).primeFactors, rationalEulerAtOne E p

theorem rationalOmittedEulerProduct_lower (E : RationalCurve) {N : ℕ} (hN : 0 < N)
    (hbad : ∀ p ∈ N.primeFactors.erase 2, ¬rationalGoodAt E p) :
    (2 / 5 : ℝ) * (∏ p ∈ N.primeFactors.erase 2, (1 + (p : ℝ)⁻¹)⁻¹) ≤
      rationalOmittedEulerProduct E N := by
  apply omittedEulerProduct_pointwise_lower hN _ (rationalEulerAtOne_two_bounds E).1
  intro p hp
  exact rationalEulerAtOne_bad_lower E (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    (hbad p hp)

open WeierstrassCurve IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

/-- Complete the square and twist the resulting monic cubic. -/
def completedSquareTwist {K : Type*} [Field K] (W : WeierstrassCurve K) (d : K) :
    WeierstrassCurve K :=
  ⟨0, d * (W.b₂ / 4), 0, d ^ 2 * (W.b₄ / 2), d ^ 3 * (W.b₆ / 4)⟩

theorem completedSquareTwist_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (W : WeierstrassCurve K) (d : K) :
    (completedSquareTwist W d).map f = completedSquareTwist (W.map f) (f d) := by
  ext <;> simp [completedSquareTwist, map_b₂, map_b₄, map_b₆, map_ofNat]

private theorem four_ne_zero_of_two_ne_zero {K : Type*} [Field K] (h : (2 : K) ≠ 0) :
    (4 : K) ≠ 0 := by
  simpa only [show (4 : K) = 2 ^ (2 : ℕ) by ring] using pow_ne_zero 2 h

theorem completedSquareTwist_discriminant {K : Type*} [Field K]
    (W : WeierstrassCurve K) (d : K) (h : (2 : K) ≠ 0) :
    (completedSquareTwist W d).Δ = d ^ 6 * W.Δ := by
  simp only [completedSquareTwist, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]
  field_simp [h, four_ne_zero_of_two_ne_zero h]
  ring

theorem completedSquareTwist_change {K : Type*} [Field K] (W : WeierstrassCurve K)
    (d : K) (C : VariableChange K) (h : (2 : K) ≠ 0) :
    completedSquareTwist (C • W) d =
      (⟨C.u, d * C.r, 0, 0⟩ : VariableChange K) • completedSquareTwist W d := by
  ext <;> simp [completedSquareTwist, variableChange_a₁, variableChange_a₂,
    variableChange_a₃, variableChange_a₄, variableChange_a₆, variableChange_b₂,
    variableChange_b₄, variableChange_b₆] <;>
    field_simp [h, four_ne_zero_of_two_ne_zero h] <;> ring

theorem completedSquareTwist_one {K : Type*} [Field K] (W : WeierstrassCurve K)
    (h : (2 : K) ≠ 0) :
    completedSquareTwist W 1 = (⟨1, 0, -(W.a₁ / 2), -(W.a₃ / 2)⟩ : VariableChange K) • W := by
  ext <;> simp [completedSquareTwist, b₂, b₄, b₆, variableChange_a₁,
    variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆] <;>
    field_simp [h, four_ne_zero_of_two_ne_zero h] <;> ring

theorem completedSquareTwist_twice {K : Type*} [Field K] (W : WeierstrassCurve K)
    (d e : K) (h : (2 : K) ≠ 0) :
    completedSquareTwist (completedSquareTwist W d) e = completedSquareTwist W (e * d) := by
  ext <;> simp [completedSquareTwist, b₂, b₄, b₆] <;>
    field_simp [h, four_ne_zero_of_two_ne_zero h]

section LocalField
variable (R : Type*) [CommRing R] {K : Type*} [Field K] [Algebra R K]
  (W : WeierstrassCurve K)

private theorem map_two_inv (two : Rˣ) (htwo : (two : R) = 2) :
    algebraMap R K (↑two⁻¹ : R) = (2 : K)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← map_ofNat (algebraMap R K) (n := 2), ← htwo, ← map_mul, Units.inv_mul, map_one]

private theorem map_two_ne_zero (two : Rˣ) (htwo : (two : R) = 2) :
    (2 : K) ≠ 0 := by
  rw [← map_ofNat (algebraMap R K) (n := 2), ← htwo]
  exact (two.isUnit.map (algebraMap R K)).ne_zero

private theorem completedSquareTwist_integral (two : Rˣ) (htwo : (two : R) = 2)
    (d : R) (hW : W.IsIntegral R) :
    (completedSquareTwist W (algebraMap R K d)).IsIntegral R := by
  obtain ⟨W₀, rfl⟩ := hW.integral
  refine ⟨⟨0, d * (W₀.b₂ * (↑two⁻¹ : R)^2), 0, d ^ 2 * (W₀.b₄ * ↑two⁻¹),
    d ^ 3 * (W₀.b₆ * (↑two⁻¹ : R)^2)⟩, ?_⟩
  have hK := map_two_ne_zero R (K := K) two htwo
  ext <;> simp only [completedSquareTwist, baseChange, map_b₂, map_b₄, map_b₆,
    map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero, map_mul, map_pow,
    map_two_inv R (K := K) two htwo] <;>
    field_simp [hK, four_ne_zero_of_two_ne_zero hK] <;> ring

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

private theorem valuation_unit_map (d : Rˣ) :
    valuation K (maximalIdeal R) (algebraMap R K (d : R)) = 1 := by
  change _ ∈ MonoidHom.mker ((maximalIdeal R).valuation K)
  rw [mker_valuation_eq_isUnitSubmonoid]
  exact ⟨d, d.isUnit, rfl⟩

private theorem good_minimal_iff_exists_model :
    (W.minimal R).HasGoodReduction R ↔ ∃ C : VariableChange K, (C • W).IsIntegral R ∧
      valuation K (maximalIdeal R) (C • W).Δ = 1 := by
  constructor
  · intro h
    exact ⟨(W.exists_isMinimal R).choose, (inferInstance : (W.minimal R).IsIntegral R),
      h.goodReduction⟩
  · rintro ⟨C, hC, hv⟩
    let M := W.minimal R
    let C₀ := (W.exists_isMinimal R).choose
    let C' := C * C₀⁻¹
    have heq : C' • M = C • W := by
      change (C * C₀⁻¹) • (C₀ • W) = _
      rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    let hMin : M.IsMinimal R := inferInstance
    have hC' : (C' • M).IsIntegral R := heq.symm ▸ hC
    have hmax : valuation_Δ_aux R (C' • M) ≤ valuation_Δ_aux R M := by
      by_contra! h
      have hle := hMin.val_Δ_maximal.2 hC' (by simpa only [one_smul] using h.le)
      exact (not_le_of_gt h) (by simpa only [one_smul] using hle)
    have hminDisc : 1 ≤ valuation K (maximalIdeal R) M.Δ := by
      change (valuation_Δ_aux R (C' • M)).1 ≤ (valuation_Δ_aux R M).1 at hmax
      rw [valuation_Δ_aux_eq_of_isIntegral R (C' • M),
        valuation_Δ_aux_eq_of_isIntegral R M, heq, hv] at hmax
      exact hmax
    refine ⟨le_antisymm ?_ hminDisc⟩
    rw [← valuation_Δ_aux_eq_of_isIntegral R M]
    exact (valuation_Δ_aux R M).2

/-- A unit twist at odd residue characteristic preserves good reduction.
The proof uses the integral twisted equations and inverse unit twist. -/
theorem completedSquareTwist_good_iff (two : Rˣ) (htwo : (two : R) = 2) (d : Rˣ) :
    ((completedSquareTwist W (algebraMap R K (d : R))).minimal R).HasGoodReduction R ↔
      (W.minimal R).HasGoodReduction R := by
  let dK := algebraMap R K (d : R)
  let eK := algebraMap R K (↑d⁻¹ : R)
  have h2 := map_two_ne_zero R (K := K) two htwo
  change ((completedSquareTwist W dK).minimal R).HasGoodReduction R ↔ _
  rw [good_minimal_iff_exists_model R, good_minimal_iff_exists_model R]
  constructor
  · rintro ⟨C, hC, hv⟩
    have he : eK * dK = 1 := by
      dsimp only [eK, dK]
      rw [← map_mul, Units.inv_mul, map_one]
    let C' : VariableChange K := ⟨C.u, eK * C.r, 0, 0⟩
    let C₁ : VariableChange K := ⟨1, 0, -(W.a₁ / 2), -(W.a₃ / 2)⟩
    have heq : completedSquareTwist (C • completedSquareTwist W dK) eK = (C' * C₁) • W := by
      rw [completedSquareTwist_change _ _ _ h2, completedSquareTwist_twice _ _ _ h2,
        he, completedSquareTwist_one W h2, mul_smul]
    refine ⟨C' * C₁, heq ▸ completedSquareTwist_integral R _ two htwo _ hC, ?_⟩
    rw [← heq, completedSquareTwist_discriminant _ _ h2, map_mul, map_pow,
      valuation_unit_map R d⁻¹, hv, one_pow, one_mul]
  · rintro ⟨C, hC, hv⟩
    let C' : VariableChange K := ⟨C.u, dK * C.r, 0, 0⟩
    have heq : completedSquareTwist (C • W) dK = C' • completedSquareTwist W dK :=
      completedSquareTwist_change _ _ _ h2
    refine ⟨C', heq ▸ completedSquareTwist_integral R _ two htwo _ hC, ?_⟩
    rw [← heq, completedSquareTwist_discriminant _ _ h2, map_mul, map_pow,
      valuation_unit_map R d, hv, one_pow, one_mul]

end LocalField

private theorem padicInt_isUnit_of_not_dvd {p : ℕ} [Fact p.Prime] (d : ℤ)
    (hd : ¬(p : ℤ) ∣ d) : IsUnit (d : ℤ_[p]) := by
  by_contra hn
  exact hd ((PadicInt.norm_int_lt_one_iff_dvd d).mp (PadicInt.not_isUnit_iff.mp hn))

/-- An integer quadratic twist coprime to an odd prime preserves
good reduction of the rational curve at that prime. -/
theorem rationalGoodAt_quadraticTwist_iff (E : RationalCurve) {d : ℤ} (hd : d ≠ 0)
    {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) (hcop : d.natAbs.Coprime p) :
    rationalGoodAt (quadraticTwist E d hd) p ↔ rationalGoodAt E p := by
  let : Fact p.Prime := ⟨hp⟩
  have h₂ : ¬(p : ℤ) ∣ (2 : ℤ) := by
    intro h
    exact hodd (Nat.le_antisymm (Nat.le_of_dvd (by decide) (by exact_mod_cast h)) hp.two_le)
  have hd' : ¬(p : ℤ) ∣ d := fun h =>
    (hp.coprime_iff_not_dvd.mp hcop.symm) (Int.natCast_dvd.mp h)
  have htwo : IsUnit (2 : ℤ_[p]) := by simpa using padicInt_isUnit_of_not_dvd 2 h₂
  let dunit := (padicInt_isUnit_of_not_dvd d hd').unit
  have hdunit : (dunit : ℤ_[p]) = d := (padicInt_isUnit_of_not_dvd d hd').unit_spec
  have hcoeff : algebraMap ℤ_[p] ℚ_[p] (dunit : ℤ_[p]) = algebraMap ℚ ℚ_[p] (d : ℚ) := by
    rw [hdunit, PadicInt.algebraMap_apply, PadicInt.coe_intCast, map_intCast]
  unfold rationalGoodAt
  rw [dite_eq_left hp, dite_eq_left hp]
  change (((completedSquareTwist E.val (d : ℚ)).baseChange ℚ_[p]).minimal ℤ_[p]).HasGoodReduction ℤ_[p] ↔ _
  rw [WeierstrassCurve.baseChange, completedSquareTwist_map, ← hcoeff]
  exact completedSquareTwist_good_iff ℤ_[p] (E.val.baseChange ℚ_[p]) htwo.unit htwo.unit_spec dunit

/-- Local factor estimate (3.12) for the coprime quadratic twist over the rationals.
The hypotheses about bad reduction concern the original curve. -/
theorem rationalOmittedEulerProduct_quadraticTwist_lower (E : RationalCurve)
    {d : ℤ} (hd : d ≠ 0) {N : ℕ} (hN : 0 < N) (hcop : d.natAbs.Coprime (2 * N))
    (hbad : ∀ p ∈ N.primeFactors.erase 2, ¬rationalGoodAt E p) :
    (2 / 5 : ℝ) * (∏ p ∈ N.primeFactors.erase 2, (1 + (p : ℝ)⁻¹)⁻¹) ≤
      rationalOmittedEulerProduct (quadraticTwist E d hd) N := by
  apply rationalOmittedEulerProduct_lower _ hN
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  have hpdvd := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  intro hgood
  exact hbad p hp ((rationalGoodAt_quadraticTwist_iff E hd hp'
    (Finset.mem_erase.mp hp).1 (hcop.coprime_dvd_right (hpdvd.trans (dvd_mul_left _ _)))).mp hgood)

end AbcLFunctions
