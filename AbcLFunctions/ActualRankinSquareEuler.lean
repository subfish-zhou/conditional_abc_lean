import AbcLFunctions.ActualRankinSquareBound
import AbcLFunctions.ActualAdjointMeromorphic
import AbcLFunctions.ActualRankinSelberg

/-! The Rankin square series and its individual unramified factors. -/
namespace AbcLFunctions
open Complex ArithmeticFunction PowerSeries DirichletSide Filter Asymptotics
noncomputable section

def rankinSquareCoeff (E : RationalCurve) (M n : ℕ) : ℝ :=
  if n.Coprime M then ‖(E.val.LFunction n : ℂ)‖ ^ 2 else 0

theorem rankinSquareCoeff_nonneg (E : RationalCurve) (M n : ℕ) :
    0 ≤ rankinSquareCoeff E M n := by unfold rankinSquareCoeff; split <;> positivity

theorem TateLevelFrickeForms.rankinSquare_summable (F : TateLevelFrickeForms)
    (E : RationalCurve) (M : ℕ) {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (rankinSquareCoeff E M n : ℂ)) s := by
  obtain ⟨C, _, hC⟩ := F.rankin_square_partial_sums E M
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg _ (rankinSquareCoeff_nonneg E M) (by norm_num : (0:ℝ) ≤ 2) hs
  apply isBigO_of_le' (c := C)
  intro n
  simpa [Real.rpow_two, abs_of_nonneg (Finset.sum_nonneg (fun i (_ : i ∈ Finset.Icc 1 n) => rankinSquareCoeff_nonneg E M i))] using (show ∑ k ∈ Finset.Icc 1 n, rankinSquareCoeff E M k ≤ C * (n:ℝ)^2 from hC n)

private theorem elliptic_coeff_prime_pow_squared {I : CurveInvariants}
    (E : RationalCurve) (v : RationalEulerPlace) (hc : (rationalPlacePrime v).Coprime (2*I.conductor E))
    (hg : rationalPlaceGoodAt E v) (j : ℕ) :
    (‖(E.val.LFunction (rationalPlacePrime v ^ j) : ℂ)‖^2 : ℝ) =
      ((rationalPlacePrime v : ℂ)^j *
        satakeCoefficient (I.dirichletInputs.alpha E (rationalPlacePrime v)) (I.dirichletInputs.beta E (rationalPlacePrime v)) j ^ 2) := by
  let p := rationalPlacePrime v
  let α := I.dirichletInputs.alpha E p
  let β := I.dirichletInputs.beta E p
  let q : ℂ := Real.sqrt p
  have hq : q ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (rationalPlacePrime_prime v).pos)).ne'
  have hq2 : q^2 = (p:ℂ) := by simp [q, ← ofReal_pow, Real.sq_sqrt]
  have hcj := congrArg (coeff j) (rescale_primeExpansion_rationalLFunction I.dirichletInputs E v 1 hc hg)
  simp only [coeff_rescale, coeff_map, primeExpansion_coeff, Int.coe_castRingHom, one_mul,
    BivariateEulerMatch.coeff_columnXFactor] at hcj
  have hsum : (∑ i ∈ Finset.range (j+1), α^i * β^(j-i)) = satakeCoefficient α β j := by
    rw [← satakeCoefficient_swap α β j]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  change (1/q)^j * (E.val.LFunction (p^j) : ℂ) = _ at hcj
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => α^i * β^k) j, hsum] at hcj
  let a := E.val.LFunction (p^j)
  have ha : (a : ℂ) = q^j * satakeCoefficient α β j := by
    rw [← hcj, ← mul_assoc, ← mul_pow]; simp [hq, a]
  have hsq : ((‖(a : ℂ)‖^2 : ℝ) : ℂ) = (a : ℂ)^2 := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_cast
  change ((‖(a : ℂ)‖^2 : ℝ) : ℂ) = (p:ℂ)^j * satakeCoefficient α β j ^ 2
  rw [hsq, ha, mul_pow, ← pow_mul, mul_comm j 2, pow_mul, hq2]

/-- The squared Fourier coefficient series on prime powers has local value
`(1+p⁻ˢ)Lₚ(s,Sym² E)` at each retained prime. -/
theorem hasSum_rankinSquare_prime {I : CurveInvariants} (E : RationalCurve)
    (v : RationalEulerPlace) (hc : (rationalPlacePrime v).Coprime (2*I.conductor E))
    (hg : rationalPlaceGoodAt E v) {s : ℂ} (hs : 0 < s.re) :
    let p := rationalPlacePrime v
    HasSum (fun j : ℕ => (rankinSquareCoeff E (2*I.conductor E) (p^j) : ℂ) * ((p^j : ℕ) : ℂ)^(-(s+1)))
      ((1 + (p:ℂ)^(-s)) * symmetricSquareEulerFactor (actualAdjointRoots (I := I) E (fun _ => [])) p s) := by
  let p := rationalPlacePrime v
  let u := (p:ℂ)^(-s)
  have hp := rationalPlacePrime_prime v
  have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hu : ‖u‖ < 1 := by
    rw [show u = _ from rfl, Complex.norm_natCast_cpow_of_pos (n := p) hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)
  let α := I.dirichletInputs.alpha E p
  let β := I.dirichletInputs.beta E p
  obtain ⟨hα,hβ⟩ := I.dirichletInputs.satake_norm E p hp hc
  have H := hasSum_satakeCoefficient_sq α β u (I.dirichletInputs.satake_product E p hp hc) hα hβ hu
  dsimp only
  rw [symmetricSquareEulerFactor, actualAdjointRoots_at_unomitted E _ hc]
  apply H.congr_fun
  intro j
  change (rankinSquareCoeff E _ (p^j) : ℂ) * _ = _
  rw [rankinSquareCoeff, ite_eq_left (hc.pow_left j), elliptic_coeff_prime_pow_squared E v hc hg]
  have hx : ((p^j : ℕ):ℂ)^(-(s+1)) = ((p:ℂ)^(-(s+1)))^j := by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
  rw [hx, neg_add, Complex.cpow_add _ _ hp₀, Complex.cpow_neg_one, mul_pow]
  dsimp only [u, p, α, β]
  rw [inv_pow]
  have hprime : (rationalPlacePrime v : ℂ) ≠ 0 := hp₀
  field_simp

/-- The incomplete Rankin identity on the full half-plane of convergence. -/
theorem rankinSquare_global {I : CurveInvariants} (F : TateLevelFrickeForms) (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E) {s : ℂ} (hs : 1 < s.re) :
    let M := 2*I.conductor E
    let R := actualAdjointRoots (I := I) E (fun _ => [])
    RankinSelberg.incompleteZeta M (2*s) * LSeries (fun n => (rankinSquareCoeff E M n : ℂ)) (s+1) =
      RankinSelberg.incompleteZeta M s * ∏' p : Nat.Primes, symmetricSquareEulerFactor R p s := by
  let M := 2*I.conductor E
  let R := actualAdjointRoots (I := I) E (fun _ => [])
  let a (n : ℕ) := (rankinSquareCoeff E M n : ℂ)
  let f (n : ℕ) := a n * (n:ℂ)^(-(s+1))
  let : NeZero M := ⟨mul_ne_zero (by decide) (I.conductor_pos E).ne'⟩
  let χ : DirichletCharacter ℂ M := 1
  have ha₀ : a 0 = 0 := by simp [a, rankinSquareCoeff]
  have hf₀ : f 0 = 0 := by simp [f, ha₀]
  have hf₁ : f 1 = 1 := by simp [f, a, rankinSquareCoeff, (rationalLFunction_isMultiplicative E).map_one]
  have hmul {m n : ℕ} (h : m.Coprime n) : f (m*n) = f m * f n := by
    have he := (rationalLFunction_isMultiplicative E).2 h
    simp only [f, a, rankinSquareCoeff, Nat.coprime_mul_iff_left, he, Int.cast_mul, norm_mul, mul_pow,
      Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    split_ifs <;> push_cast <;> simp_all ; ring
  have hsum := F.rankinSquare_summable E M (s := s+1) (by simp; linarith)
  change LSeriesSummable a (s+1) at hsum
  have hsum' : Summable (‖f ·‖) := by
    simpa only [f, LSeries.term_def₀ ha₀] using (summable_norm_iff.mpr hsum)
  have hF := EulerProduct.eulerProduct_hasProd hf₁ hmul hsum' hf₀
  have hζ (t : ℂ) (ht : 1 < t.re) : HasProd (fun p : Nat.Primes => (1 - χ p * (p:ℂ)^(-t))⁻¹)
      (RankinSelberg.incompleteZeta M t) := by
    have he : LSeries (fun n : ℕ => χ (n : ZMod M)) t = RankinSelberg.incompleteZeta M t := by
      rw [← DirichletCharacter.LFunction_eq_LSeries χ ht]
      exact (DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := M) (fun h => by simp [h] at ht)).trans (by rfl)
    rw [← he]
    exact χ.LSeries_eulerProduct_hasProd ht
  have hprod := (hζ (2*s) (by simp [mul_re]; linarith)).mul hF
  have hdeg (p : ℕ) (_ : p.Prime) : (R p).length ≤ 3 := by
    dsimp only [R, actualAdjointRoots]; split <;> norm_num
  have hnorm (p : ℕ) (hp : p.Prime) (r : ℂ) (hr : r ∈ R p) : ‖r‖ ≤ 1 := by
    dsimp only [R, actualAdjointRoots] at hr
    split at hr
    next h =>
      obtain ⟨hα,hβ⟩ := I.dirichletInputs.satake_norm E p hp h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [norm_pow,hα,hβ]
    next => simp at hr
  have hR := (hζ s hs).mul (multipliable_symmetricSquareEulerFactor R hdeg hnorm hs).hasProd
  change RankinSelberg.incompleteZeta M (2*s) * LSeries a (s+1) = _
  rw [LSeries, show LSeries.term a (s+1) = f by funext n; exact LSeries.term_def₀ ha₀ _ _]
  apply hprod.unique
  apply hR.congr_fun
  intro p
  let u := (p:ℂ)^(-s)
  have hu : ‖u‖ < 1 := by
    rw [show u = (p:ℂ)^(-s) by rfl, Complex.norm_natCast_cpow_of_pos p.property.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
  have h2 : (p:ℂ)^(-(2*s)) = u^2 := by
    dsimp only [u]; rw [show -(2*s) = (-s)*(2:ℕ) by push_cast; ring, Complex.cpow_mul_nat]
  by_cases h : (p:ℕ).Coprime M
  · have hχ : χ p = 1 := MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h)
    obtain ⟨v,hv⟩ := rationalPlacePrime_cover p p.property
    have hc : (rationalPlacePrime v).Coprime (2*I.conductor E) := hv ▸ h
    have hloc := (hasSum_rankinSquare_prime E v hc (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN v hc)
      (zero_lt_one.trans hs)).tsum_eq
    rw [hv] at hloc
    change (∑' j : ℕ, f (p^j)) = (1+u)*symmetricSquareEulerFactor R p s at hloc
    change _ * (∑' j : ℕ, f (p^j)) = _ * symmetricSquareEulerFactor R p s
    rw [hloc, hχ, h2, one_mul, one_mul]
    change (1-u^2)⁻¹ * _ = (1-u)⁻¹ * _
    have h₁ : 1-u ≠ 0 := fun he => by rw [← sub_eq_zero.mp he, norm_one] at hu; exact lt_irrefl _ hu
    have h₂ : 1+u ≠ 0 := fun he => by rw [eq_neg_of_add_eq_zero_right he, norm_neg, norm_one] at hu; exact lt_irrefl _ hu
    rw [show 1-u^2 = (1+u)*(1-u) by ring]
    field_simp
  · have hχ : χ p = 0 := MulChar.map_nonunit _ (fun hh => h ((ZMod.isUnit_iff_coprime _ _).mp hh))
    have he : (∑' j : ℕ, f (p^j)) = 1 := by
      rw [tsum_eq_single 0, pow_zero, hf₁]
      intro j hj
      have hn : ¬((p:ℕ)^j).Coprime M := fun hh => h ((Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hj) _ _).mp hh)
      simp [f, a, rankinSquareCoeff, hn]
    simp [hχ, he, symmetricSquareEulerFactor, R, actualAdjointRoots, show ¬ (p:ℕ).Coprime (2*I.conductor E) from h]


open scoped Topology
open RankinSelberg

set_option maxHeartbeats 850000 in
/-- The Abel bound on the attached curve excludes the possible adjoint pole at one. -/
theorem rankinSquare_removes_residue {I : CurveInvariants} (F : TateLevelFrickeForms)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (G : ℂ → ℂ) (hG : AnalyticOnNhd ℂ G {s : ℂ | 0 < s.re}) {B : ℝ}
    (hmatch : ∀ s : ℂ, B < s.re → G s / (s-1) =
      ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E (fun _ => [])) p s) :
    G 1 = 0 := by
  let M := 2*I.conductor E
  let R := actualAdjointRoots (I := I) E (fun _ => [])
  let a := rankinSquareCoeff E M
  obtain ⟨C,hC,hA⟩ := F.rankin_square_partial_sums E M
  let U := {s : ℂ | 1 < s.re}
  have hdeg (p : ℕ) (_ : p.Prime) : (R p).length ≤ 3 := by
    dsimp only [R, actualAdjointRoots]; split <;> norm_num
  have hr (p : ℕ) (hp : p.Prime) (r : ℂ) (hr : r ∈ R p) : ‖r‖ ≤ 1 := by
    dsimp only [R, actualAdjointRoots] at hr
    split at hr
    next h =>
      obtain ⟨hα,hβ⟩ := I.dirichletInputs.satake_norm E p hp h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [norm_pow,hα,hβ]
    next => simp at hr
  let L (s : ℂ) := G s / (s-1)
  have hL : AnalyticOnNhd ℂ L U := fun z (hz : 1 < z.re) =>
    (hG z (zero_lt_one.trans hz)).div (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr (fun he => by simp [he] at hz))
  let b : ℝ := max 1 B + 1
  have hb : (b : ℂ) ∈ U := (le_max_left 1 B).trans_lt (lt_add_one _)
  have hnear : L =ᶠ[𝓝 (b:ℂ)] fun s => ∏' p : Nat.Primes, symmetricSquareEulerFactor R p s := by
    have hB : B < (b:ℂ).re := (le_max_right 1 B).trans_lt (lt_add_one _)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hB] with s hs
    exact hmatch s hs
  have hright := hL.eqOn_of_preconnected_of_eventuallyEq (analyticOnNhd_symmetricSquareEulerProduct R hdeg hr)
    (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected hb hnear
  let Z := regularizedZeta M
  have hZ : Continuous Z := (regularizedZeta_differentiable M).continuous
  have hineq (x : ℝ) (hx : 1 < x) :
      ‖(2*(x:ℂ)-1) * Z ((x:ℂ)/2) * G x‖ ≤ (x-1)*(x+1)*C * ‖Z x‖ := by
    have he := rankinSquare_global F E hN (s := (x:ℂ)) (show 1 < (x:ℂ).re from hx)
    have hsum := rankin_square_dirichlet_bound a (rankinSquareCoeff_nonneg E M) hC hA (show 2 < x+1 by linarith)
    have h₁ : (x:ℂ) ≠ 1 := fun h => hx.ne' (Complex.ofReal_eq_one.mp h)
    have h₂ : 2*(x:ℂ) ≠ 1 := fun h => by have := congrArg Complex.re h; simp [mul_re] at this; linarith
    have double_half : 2*((x:ℂ)/2) = (x:ℂ) := by ring
    have rz₁ : Z ((x:ℂ)/2) = ((x:ℂ)-1) * incompleteZeta M x := by
      simpa only [double_half] using
        regularizedZeta_eq M (w := (x:ℂ)/2) (by rw [double_half]; exact h₁)
    have rz₂ : Z (x:ℂ) = (2*(x:ℂ)-1) * incompleteZeta M (2*(x:ℂ)) := regularizedZeta_eq M h₂
    have hi : G x / ((x:ℂ)-1) = ∏' p : Nat.Primes, symmetricSquareEulerFactor R p (x:ℂ) :=
      hright (show (x:ℂ) ∈ U from hx)
    change incompleteZeta M (2*(x:ℂ)) * LSeries (fun n => (a n : ℂ)) ((x:ℂ)+1) =
      incompleteZeta M x * (∏' p : Nat.Primes, symmetricSquareEulerFactor R p (x:ℂ)) at he
    rw [← hi] at he
    have hid : (2*(x:ℂ)-1) * Z ((x:ℂ)/2) * G x =
      ((x:ℂ)-1)^2 * Z x * LSeries (fun n => (a n : ℂ)) ((x:ℂ)+1) := by
      rw [rz₁,rz₂]
      field_simp [sub_ne_zero.mpr h₁] at he
      linear_combination -(2*(x:ℂ)-1)*((x:ℂ)-1)*he
    rw [hid, norm_mul, norm_mul, norm_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ x-1)]
    rw [Complex.ofReal_add, Complex.ofReal_one] at hsum
    calc
      _ ≤ (x-1)^2 * ‖Z x‖ * ((x+1)*C/(x+1-2)) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg (sq_nonneg _) (norm_nonneg _))
      _ = _ := by field_simp [show x+1-2 ≠ 0 by linarith]; ring
  have hlim₁ : ContinuousAt (fun x : ℝ => ‖(2*(x:ℂ)-1) * Z ((x:ℂ)/2) * G x‖) 1 := by
    have hg : ContinuousAt G ((1:ℝ):ℂ) := (hG _ (by norm_num)).continuousAt
    exact ((by fun_prop : ContinuousAt (fun x : ℝ => (2*(x:ℂ)-1) * Z ((x:ℂ)/2)) 1).mul
      (hg.comp Complex.continuous_ofReal.continuousAt)).norm
  have hlim₂ : ContinuousAt (fun x : ℝ => (x-1)*(x+1)*C * ‖Z x‖) 1 := by fun_prop
  have hh := le_of_tendsto_of_tendsto (hlim₁.continuousWithinAt (s := Set.Ioi 1)) (hlim₂.continuousWithinAt (s := Set.Ioi 1))
    (eventually_mem_nhdsWithin.mono fun x hx => hineq x hx)
  norm_num at hh
  have hprod : Z (1/2) * G 1 = 0 := by apply norm_eq_zero.mp; exact le_antisymm (by simpa using hh) (norm_nonneg _)
  exact (mul_eq_zero.mp hprod).resolve_left (regularizedZeta_ne_zero M (by norm_num [Complex.div_ofNat_re]))


/-- The full normalized adjoint Euler product extends holomorphically to
`Re s > 0`. The squared Fourier coefficient estimate excludes the pole at one. -/
theorem exists_holomorphic_actualAdjointEulerProduct {I : CurveInvariants} (D : DoubleDirichlet I)
    (F : TateLevelFrickeForms) (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (bad : ℕ → List ℂ)
    (hbad : ∀ p, p.Prime → ¬p.Coprime (2*I.conductor E) → ∀ r ∈ bad p, ‖r‖ ≤ 1) :
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re} ∧ ∃ B : ℝ, ∀ s : ℂ, B < s.re →
      L s = ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p s := by
  obtain ⟨L,G,_,hL,hG,hres,B,hmatch⟩ := exists_cleared_actualAdjointEulerProduct_with_residue D E hN bad
  have hzero : G 1 = 0 := hres (fun H ha ⟨b,h⟩ => rankinSquare_removes_residue F E hN H ha h)
  refine ⟨dslope G 1, fun z hz => ((hG hbad) z hz).dslope 1, max 1 B, fun s hs => ?_⟩
  have h₁ : s ≠ 1 := fun he => by have := (le_max_left 1 B).trans_lt hs; simp [he] at this
  rw [dslope_of_ne G h₁, slope_def_field, hzero, sub_zero, ← hL s]
  exact hmatch s ((le_max_right 1 B).trans_lt hs)


/-- The holomorphic right-hand branch determined by the restored Euler factors. -/
noncomputable def actualAdjointRight {I : CurveInvariants} (D : DoubleDirichlet I)
    (F : TateLevelFrickeForms) (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (bad : ℕ → List ℂ)
    (hbad : ∀ p, p.Prime → ¬p.Coprime (2*I.conductor E) → ∀ r ∈ bad p, ‖r‖ ≤ 1) : ℂ → ℂ :=
  Classical.choose (exists_holomorphic_actualAdjointEulerProduct D F E hN bad hbad)

theorem actualAdjointRight_spec {I : CurveInvariants} (D : DoubleDirichlet I)
    (F : TateLevelFrickeForms) (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (bad : ℕ → List ℂ)
    (hbad : ∀ p, p.Prime → ¬p.Coprime (2*I.conductor E) → ∀ r ∈ bad p, ‖r‖ ≤ 1) :
    let L := actualAdjointRight D F E hN bad hbad
    AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re} ∧ ∃ B : ℝ, ∀ s : ℂ, B < s.re →
      L s = ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p s :=
  Classical.choose_spec (exists_holomorphic_actualAdjointEulerProduct D F E hN bad hbad)


/-- The right branch is uniquely determined by the Euler factors. -/
theorem actualAdjointRight_unique {I : CurveInvariants} (D : DoubleDirichlet I)
    (F : TateLevelFrickeForms) (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (bad : ℕ → List ℂ)
    (hbad : ∀ p, p.Prime → ¬p.Coprime (2*I.conductor E) → ∀ r ∈ bad p, ‖r‖ ≤ 1)
    {L : ℂ → ℂ} (hL : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re}) {A : ℝ}
    (hm : ∀ s : ℂ, A < s.re → L s =
      ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p s) :
    Set.EqOn L (actualAdjointRight D F E hN bad hbad) {s : ℂ | 0 < s.re} := by
  obtain ⟨ha,B,hB⟩ := actualAdjointRight_spec D F E hN bad hbad
  let t := max 0 (max A B) + 1
  have ht : max A B < (t:ℂ).re := (le_max_right 0 _).trans_lt (lt_add_one _)
  have eqnear : L =ᶠ[𝓝 (t:ℂ)] actualAdjointRight D F E hN bad hbad := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht] with x hx
    exact (hm x ((le_max_left A B).trans_lt hx)).trans (hB x ((le_max_right A B).trans_lt hx)).symm
  exact hL.eqOn_of_preconnected_of_eventuallyEq ha (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
    (show 0 < (t:ℂ).re from (le_max_left 0 _).trans_lt (lt_add_one _)) eqnear

/-- Entire continuations with the same actual Euler factors agree globally,
including any originally omitted or regularized points. -/
theorem actualAdjointEntire_unique {I : CurveInvariants} (E : RationalCurve) (bad : ℕ → List ℂ)
    {H K : ℂ → ℂ} (hH : Differentiable ℂ H) (hK : Differentiable ℂ K) {A B : ℝ}
    (h₁ : ∀ s : ℂ, A < s.re → H s =
      ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p s)
    (h₂ : ∀ s : ℂ, B < s.re → K s =
      ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p s) :
    H = K := by
  let b : ℝ := max A B + 1
  have ht : max A B < (b:ℂ).re := lt_add_one _
  have he : H =ᶠ[𝓝 (b:ℂ)] K := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht] with s hs
    exact (h₁ s ((le_max_left A B).trans_lt hs)).trans (h₂ s ((le_max_right A B).trans_lt hs)).symm
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hH.analyticAt z) (fun z _ => hK.analyticAt z) he

end
end AbcLFunctions
