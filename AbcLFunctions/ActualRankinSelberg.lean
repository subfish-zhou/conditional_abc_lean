import AbcLFunctions.MellinInversion
import AbcLFunctions.RankinSelberg
import AbcLFunctions.CentralSlice
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-! The actual last-square series and the zeta factor in (3.13)–(3.16). -/

namespace AbcLFunctions.RankinSelberg

open scoped LSeries.notation BigOperators
open Set Filter Classical

noncomputable section

private def hecke {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve) (p j : ℕ) : ℝ :=
  (satakeCoefficient (P.alpha E p) (P.beta E p) j).re

private def ratio (d : ℤ) (p : ℕ) : ℝ := (jacobiSym d p : ℝ) / Real.sqrt (p : ℝ)

/-- The actual last-square weight `Q_{d,m}`. -/
def lastSquareWeight {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (d : ℤ) (m : ℕ) : ℝ := correctionQ (hecke P E) (ratio d) m

set_option maxHeartbeats 800000 in
private theorem correction_eq_weight {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {d : ℤ} {m : ℕ} (hi : SeriesIndex (I.conductor E) (d, m)) :
    P.correction E d m (1 / 2) = (correctionP (hecke P E) (ratio d) m : ℂ) := by
  rw [correctionP, primePowerProduct_apply _ hi.2.1.ne']
  simp only [ratio]
  exact correction_eq_ofReal_prod (i := (d,m)) P E hi

theorem lastSquareWeight_bounds {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    {d : ℤ} {m : ℕ} (hi : SeriesIndex (I.conductor E) (d,m)) :
    0 ≤ lastSquareWeight P E d m ∧ lastSquareWeight P E d m ≤ (P.correction E d m (1 / 2)).re := by
  unfold lastSquareWeight correctionQ
  rw [correction_eq_weight P E hi, Complex.ofReal_re, correctionP,
    primePowerProduct_apply _ hi.2.1.ne', primePowerProduct_apply _ hi.2.1.ne']
  exact ⟨Finset.prod_nonneg (fun p _ => lastCorrection_nonneg _ _ _),
    Finset.prod_le_prod₀ (fun _ _ => lastCorrection_nonneg _ _ _)
      (fun _ _ => lastCorrection_le_centralCorrection _ _ _)⟩

/-- The summand of (3.13), extended by zero outside the twisting indices. -/
def actualRankinTerm {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (w : ℂ) (i : ℤ × ℕ) : ℂ :=
  if SeriesIndex (I.conductor E) i then
    P.incompleteL E i.1 (1 / 2) * (lastSquareWeight P E i.1 i.2 : ℂ) /
      ((i.1.natAbs * i.2 ^ 2 : ℕ) : ℂ) ^ w
  else 0

/-- The series of (3.13) on its half-plane of absolute convergence. -/
def actualRankinSeries {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve) (w : ℂ) : ℂ :=
  (∑' i, actualRankinTerm P E w i) / 2

theorem actualRankinTerm_norm_le {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (w : ℂ) (i : ℤ × ℕ) : ‖actualRankinTerm P E w i‖ ≤ ‖P.term E (1 / 2) w i‖ := by
  classical
  by_cases hi : SeriesIndex (I.conductor E) i
  · obtain ⟨hq, hp⟩ := lastSquareWeight_bounds P E hi
    simp only [actualRankinTerm, DirichletInputs.term, ite_eq_left hi, norm_div, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hp.trans (Complex.re_le_norm _))
      (norm_nonneg _)) (norm_nonneg _)
  · simp [actualRankinTerm, DirichletInputs.term, hi]

theorem actualRankinTermsSummable {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    {w : ℂ} (h : Summable (fun i => ‖P.term E (1 / 2) w i‖)) :
    Summable (fun i => ‖actualRankinTerm P E w i‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (actualRankinTerm_norm_le P E w) h

/-- The finite Euler deletion multiplying the Riemann zeta function. -/
def zetaDeletion (M : ℕ) (u : ℂ) : ℂ := ∏ p ∈ M.primeFactors, (1 - (p : ℂ) ^ (-u))

/-- The incomplete zeta factor in (3.15). -/
def incompleteZeta (M : ℕ) (u : ℂ) : ℂ := zetaDeletion M u * riemannZeta u

private theorem zetaDeletion_ne_zero (M : ℕ) {u : ℂ} (hu : 0 < u.re) : zetaDeletion M u ≠ 0 := by
  unfold zetaDeletion
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hlt : ‖(p : ℂ) ^ (-u)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hprime.one_lt) (neg_lt_zero.mpr hu)
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hlt
  exact (lt_irrefl (1 : ℝ)) hlt

theorem incompleteZeta_ne_zero (M : ℕ) {u : ℂ} (hu : 1 ≤ u.re) : incompleteZeta M u ≠ 0 :=
  mul_ne_zero (zetaDeletion_ne_zero M (zero_lt_one.trans_le hu)) (riemannZeta_ne_zero_of_one_le_re hu)

private def rankinCoefficients {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (d : ℤ) (Q : ℕ → ℝ) (m : ℕ) : ℂ :=
  if SeriesIndex (I.conductor E) (d,m) then P.incompleteL E d (1 / 2) * (Q m : ℂ) else 0

private theorem rankinCoefficients_convolution {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) :
    rankinCoefficients P E d (correctionP (hecke P E) (ratio d)) =
      (fun n : ℕ => (1 : DirichletCharacter ℂ (2 * I.conductor E)) (n : ZMod (2 * I.conductor E))) ⍟
        rankinCoefficients P E d (lastSquareWeight P E d) := by
  classical
  let B := 2 * I.conductor E
  let Q := lastSquareWeight P E d
  let value := P.incompleteL E d (1 / 2)
  funext m
  rw [LSeries.convolution_def]
  change rankinCoefficients P E d _ m = ∑ v ∈ m.divisorsAntidiagonal,
    (1 : DirichletCharacter ℂ B) (v.1 : ZMod B) * rankinCoefficients P E d Q v.2
  by_cases hm : SeriesIndex (I.conductor E) (d,m)
  · rw [rankinCoefficients, ite_eq_left hm, correctionP_eq_sum_divisors _ _ (fun p => by simp [hecke])]
    change value * ((∑ r ∈ m.divisors, Q r : ℝ) : ℂ) = _
    rw [show ((∑ r ∈ m.divisors, Q r : ℝ) : ℂ) = ∑ r ∈ m.divisors, (Q r : ℂ) from map_sum Complex.ofRealHom _ _,
      Finset.mul_sum, ← Nat.sum_divisorsAntidiagonal' (fun _ r => value * (Q r : ℂ))]
    apply Finset.sum_congr rfl
    intro v hv
    have he := (Nat.mem_divisorsAntidiagonal.mp hv).1
    have hc : (v.1 * v.2).Coprime B := he ▸ hm.2.2
    have hleft := (Nat.coprime_mul_iff_left.mp hc).1
    have hright := (Nat.coprime_mul_iff_left.mp hc).2
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hleft), one_mul,
      rankinCoefficients, ite_eq_left ⟨hm.1, Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_divisorsAntidiagonal hv).2, hright⟩]
  · rw [rankinCoefficients, ite_eq_right hm]
    symm
    apply Finset.sum_eq_zero
    intro v hv
    by_cases h : IsUnit (v.1 : ZMod B)
    · rw [MulChar.one_apply h, one_mul, rankinCoefficients, ite_eq_right]
      intro hv'
      obtain ⟨h₁, h₂⟩ := Nat.ne_zero_of_mem_divisorsAntidiagonal hv
      have hc := (ZMod.isUnit_iff_coprime _ _).mp h
      have he := (Nat.mem_divisorsAntidiagonal.mp hv).1
      exact hm ⟨hv'.1, Nat.pos_of_ne_zero (he ▸ mul_ne_zero h₁ h₂), he ▸ hc.mul_left hv'.2.2⟩
    · rw [MulChar.map_nonunit _ h, zero_mul]

private theorem rankinTerm_eq_row {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (w : ℂ) (d : ℤ) (m : ℕ) (Q : ℕ → ℝ) :
    (if SeriesIndex (I.conductor E) (d,m) then P.incompleteL E d (1 / 2) * (Q m : ℂ) /
        ((d.natAbs * m ^ 2 : ℕ) : ℂ) ^ w else 0) =
      ((d.natAbs : ℂ) ^ w)⁻¹ * LSeries.term (rankinCoefficients P E d Q) (2 * w) m := by
  classical
  by_cases hm : m = 0
  · subst m
    simp [SeriesIndex]
  rw [LSeries.term_of_ne_zero hm]
  by_cases hi : SeriesIndex (I.conductor E) (d,m)
  · rw [ite_eq_left hi, rankinCoefficients, ite_eq_left hi, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
      show ((m ^ 2 : ℕ) : ℂ) ^ w = (m : ℂ) ^ (2 * w) by
        rw [Nat.cast_pow]; exact (Complex.natCast_cpow_natCast_mul m 2 w).symm]
    ring
  · simp [hi, rankinCoefficients]

private theorem actualRankinTerm_eq_row {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (w : ℂ) (d : ℤ) (m : ℕ) : actualRankinTerm P E w (d,m) =
      ((d.natAbs : ℂ) ^ w)⁻¹ * LSeries.term (rankinCoefficients P E d (lastSquareWeight P E d)) (2 * w) m :=
  rankinTerm_eq_row P E w d m _

private theorem centralTerm_eq_row {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (w : ℂ) (d : ℤ) (m : ℕ) : P.term E (1 / 2) w (d,m) =
      ((d.natAbs : ℂ) ^ w)⁻¹ * LSeries.term (rankinCoefficients P E d (correctionP (hecke P E) (ratio d))) (2 * w) m := by
  rw [← rankinTerm_eq_row P E w d m]
  unfold DirichletInputs.term
  split_ifs with h
  · rw [correction_eq_weight P E h]
  · rfl

/-- The factorization (3.15) of the two actual absolutely convergent series. -/
theorem centralSeries_eq_zeta_mul_actualRankinSeries {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {w : ℂ} (hw : 1 / 2 < w.re)
    (hZ : Summable (fun i => ‖P.term E (1 / 2) w i‖)) :
    (∑' i, P.term E (1 / 2) w i) / 2 =
      incompleteZeta (2 * I.conductor E) (2 * w) * actualRankinSeries P E w := by
  classical
  let M := 2 * I.conductor E
  let _ : NeZero M := ⟨mul_ne_zero (by decide) (I.conductor_pos E).ne'⟩
  let χ : DirichletCharacter ℂ M := 1
  have hRe : 1 < (2 * w).re := by simp [Complex.mul_re]; linarith
  have hZeta : LSeries (fun n : ℕ => χ (n : ZMod M)) (2 * w) = incompleteZeta M (2 * w) := by
    have hne : 2 * w ≠ (1 : ℂ) := fun he => by simp [he] at hRe
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hRe]
    exact (DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := M) hne).trans (by rfl)
  have hR := actualRankinTermsSummable P E hZ
  have hrow (d : ℤ) : (∑' m, P.term E (1 / 2) w (d,m)) =
      incompleteZeta M (2 * w) * ∑' m, actualRankinTerm P E w (d,m) := by
    by_cases hd : d = 0
    · have hZ₀ (m : ℕ) : P.term E (1 / 2) w (d,m) = 0 := by
        simp [hd, DirichletInputs.term, SeriesIndex, TwistAdmissible]
      have hR₀ (m : ℕ) : actualRankinTerm P E w (d,m) = 0 := by
        simp [hd, actualRankinTerm, SeriesIndex, TwistAdmissible]
      simp only [hZ₀, hR₀, tsum_zero, mul_zero]
    let C := ((d.natAbs : ℂ) ^ w)⁻¹
    have hC : C ≠ 0 := inv_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd))))
    have hFiber : Summable (fun m => ‖actualRankinTerm P E w (d,m)‖) :=
      hR.comp_injective (fun a b h => congrArg Prod.snd h)
    have hRC : LSeriesSummable (rankinCoefficients P E d (lastSquareWeight P E d)) (2 * w) := by
      apply Summable.of_norm
      refine (hFiber.mul_left ‖C⁻¹‖).congr (fun m => ?_)
      rw [actualRankinTerm_eq_row P E w d m, norm_mul, ← mul_assoc]
      change ‖C⁻¹‖ * ‖C‖ * _ = _
      rw [← norm_mul, inv_mul_cancel₀ hC, norm_one, one_mul]
    simp_rw [centralTerm_eq_row P E w d, actualRankinTerm_eq_row P E w d, tsum_mul_left]
    change C * LSeries (rankinCoefficients P E d (correctionP (hecke P E) (ratio d))) (2 * w) =
      incompleteZeta M (2 * w) * (C * LSeries (rankinCoefficients P E d (lastSquareWeight P E d)) (2 * w))
    rw [rankinCoefficients_convolution, LSeries_convolution' (χ.LSeriesSummable_of_one_lt_re hRe) hRC, hZeta]
    ring
  rw [actualRankinSeries, hZ.of_norm.tsum_prod, hR.of_norm.tsum_prod, ← mul_div_assoc, ← tsum_mul_left]
  exact congrArg (fun x : ℂ => x / 2) (tsum_congr hrow)

/-- The actual factorization with the canonical central slice, in any right
half-plane covered by the central twist estimate. -/
theorem centralSlice_eq_zeta_mul_actualRankinSeries {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) {ρ C : ℝ} (hC : 0 ≤ C)
    (hconvexity : ∀ d, TwistAdmissible (I.conductor E) d →
      ‖D.inputs.incompleteL E d (1 / 2)‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (hfar : ∃ B : ℝ, ∀ w : ℂ, B < w.re →
      D.Z E (1 / 2) w = (∑' i, D.inputs.term E (1 / 2) w i) / 2)
    (w : ℂ) (hσ : 1 < w.re) (hρ : ρ + 1 < w.re) :
    D.Z E (1 / 2) w = incompleteZeta (2 * I.conductor E) (2 * w) * actualRankinSeries D.inputs E w := by
  rw [centralSeries_eq_of_eq_farRight D E hC hconvexity hfar w hσ hρ]
  exact centralSeries_eq_zeta_mul_actualRankinSeries D.inputs E (by linarith)
    (centralTermsSummable_of_convexity D.inputs E hC hconvexity w hσ.le hρ)

/-- The pole-cleared zeta factor in the central coordinate. -/
def regularizedZeta (M : ℕ) (w : ℂ) : ℂ := zetaDeletion M (2 * w) * riemannZeta₁ (2 * w)

theorem regularizedZeta_differentiable (M : ℕ) : Differentiable ℂ (regularizedZeta M) := by
  have hd : Differentiable ℂ (fun w => zetaDeletion M (2 * w)) := by
    unfold zetaDeletion
    apply Differentiable.fun_finsetProd
    intro p hp
    have hp₀ : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    have hpow := (show Differentiable ℂ (fun w : ℂ => -(2 * w)) by fun_prop).const_cpow (Or.inl hp₀)
    exact (differentiable_const (c := (1 : ℂ))).sub hpow
  exact hd.mul (differentiable_riemannZeta₁.comp (by fun_prop))

theorem regularizedZeta_eq (M : ℕ) {w : ℂ} (hw : 2 * w ≠ 1) :
    regularizedZeta M w = (2 * w - 1) * incompleteZeta M (2 * w) := by
  unfold regularizedZeta incompleteZeta
  rw [riemannZeta_eq_inv_sub_mul hw]
  field_simp [sub_ne_zero.mpr hw]

theorem regularizedZeta_center (M : ℕ) : regularizedZeta M (1 / 2) =
    ∏ p ∈ M.primeFactors, (1 - (p : ℂ)⁻¹) := by
  unfold regularizedZeta zetaDeletion
  rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, riemannZeta₁_one, mul_one]
  simp only [Complex.cpow_neg_one]

theorem regularizedZeta_ne_zero (M : ℕ) {w : ℂ} (hw : 1 / 2 ≤ w.re) : regularizedZeta M w ≠ 0 := by
  by_cases h : 2 * w = 1
  · unfold regularizedZeta
    rw [h, riemannZeta₁_one, mul_one]
    exact zetaDeletion_ne_zero M (by norm_num)
  · rw [regularizedZeta_eq M h]
    exact mul_ne_zero (sub_ne_zero.mpr h) (incompleteZeta_ne_zero M (by simp [Complex.mul_re]; linarith))

/-- The continuation of the actual last-square series, using the zeta factor
with its pole removed. Its value at the center is therefore the analytic one. -/
def actualRankinContinuation {I : CurveInvariants} (D : DoubleDirichlet I) (E : RationalCurve) (w : ℂ) : ℂ :=
  (2 * w - 1) * D.Z E (1 / 2) w / regularizedZeta (2 * I.conductor E) w

theorem actualRankinContinuation_center {I : CurveInvariants} (D : DoubleDirichlet I) (E : RationalCurve) :
    actualRankinContinuation D E (1 / 2) = 0 := by
  unfold actualRankinContinuation
  norm_num

theorem centralSlice_eq_zeta_mul_actualRankinContinuation {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve) {w : ℂ} (hw : 2 * w ≠ 1) (hre : 1 / 2 ≤ w.re) :
    D.Z E (1 / 2) w = incompleteZeta (2 * I.conductor E) (2 * w) * actualRankinContinuation D E w := by
  have hζ := incompleteZeta_ne_zero (2 * I.conductor E) (u := 2 * w) (by simp [Complex.mul_re]; linarith)
  rw [actualRankinContinuation, regularizedZeta_eq _ hw]
  field_simp [sub_ne_zero.mpr hw, hζ]

theorem actualRankinContinuation_eq_series {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) {ρ C : ℝ} (hC : 0 ≤ C)
    (hconvexity : ∀ d, TwistAdmissible (I.conductor E) d →
      ‖D.inputs.incompleteL E d (1 / 2)‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (hfar : ∃ B : ℝ, ∀ w : ℂ, B < w.re →
      D.Z E (1 / 2) w = (∑' i, D.inputs.term E (1 / 2) w i) / 2)
    (w : ℂ) (hσ : 1 < w.re) (hρ : ρ + 1 < w.re) :
    actualRankinContinuation D E w = actualRankinSeries D.inputs E w := by
  have hRe : 1 < (2 * w).re := by simp [Complex.mul_re]; linarith
  have hne : 2 * w ≠ (1 : ℂ) := fun he => by simp [he] at hRe
  apply mul_left_cancel₀ (incompleteZeta_ne_zero (2 * I.conductor E) hRe.le)
  exact (centralSlice_eq_zeta_mul_actualRankinContinuation D E hne (by linarith)).symm.trans
    (centralSlice_eq_zeta_mul_actualRankinSeries D E hC hconvexity hfar w hσ hρ)

private theorem centralSlice_analyticAt {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) {w : ℂ} (hw₀ : w ≠ 0) (hw₁ : w ≠ 1) :
    AnalyticAt ℂ (D.Z E (1 / 2)) w := by
  obtain ⟨G, hG, h⟩ := D.central_regularization E
  have h₀ := isOpen_ne.mem_nhds hw₀
  have h₁ := isOpen_ne.mem_nhds hw₁
  have heq : (fun z => G z / (z - 1) ^ 2) =ᶠ[nhds w] D.Z E (1 / 2) := by
    filter_upwards [h₀, h₁] with z hz₀ hz₁
    rw [h z hz₀ hz₁]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hz₁))
  exact ((hG w hw₀).div ((analyticAt_id.sub analyticAt_const).pow 2)
    (pow_ne_zero _ (sub_ne_zero.mpr hw₁))).congr heq

/-- The continued last-square series is holomorphic at every point of the
line `Re w = 1/2`, including the removable central point. -/
theorem actualRankinContinuation_analyticAt {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) {w : ℂ} (hw : w.re = 1 / 2) : AnalyticAt ℂ (actualRankinContinuation D E) w := by
  have hw₀ : w ≠ 0 := fun h => by norm_num [h] at hw
  have hw₁ : w ≠ 1 := fun h => by norm_num [h] at hw
  unfold actualRankinContinuation
  exact (((analyticAt_const.mul analyticAt_id).sub analyticAt_const).mul
    (centralSlice_analyticAt D E hw₀ hw₁)).div ((regularizedZeta_differentiable _).analyticAt _)
      (regularizedZeta_ne_zero _ hw.ge)

/-- The Laurent comparison (3.16) for the actual continued series. -/
theorem centralSlice_eq_deriv_actualRankinContinuation {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) :
    D.Z E (1 / 2) (1 / 2) =
      (1 / 2 : ℂ) * (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        deriv (actualRankinContinuation D E) (1 / 2) := by
  let M := 2 * I.conductor E
  let x : ℂ := 1 / 2
  have hxRe : x.re = 1 / 2 := by norm_num [x]
  have h0 : x ≠ 0 := by norm_num [x]
  have h1 : x ≠ 1 := by norm_num [x]
  have hZ := (centralSlice_analyticAt D E h0 h1).differentiableAt
  have hne : regularizedZeta M x ≠ 0 := regularizedZeta_ne_zero M hxRe.ge
  have hL : HasDerivAt (fun w : ℂ => 2 * w - 1) 2 x := by
    simpa only [id_eq, mul_one] using (((hasDerivAt_id x).const_mul (2 : ℂ)).sub_const 1)
  have hQ : DifferentiableAt ℂ (fun w => D.Z E x w / regularizedZeta M w) x :=
    hZ.div (regularizedZeta_differentiable M).differentiableAt hne
  have hd := hL.fun_mul hQ.hasDerivAt
  have hf : (fun w : ℂ => (2 * w - 1) * (D.Z E x w / regularizedZeta M w)) = actualRankinContinuation D E := by
    funext w
    unfold actualRankinContinuation
    exact (mul_div_assoc (2 * w - 1) (D.Z E x w) (regularizedZeta M w)).symm
  rw [hf] at hd
  have he := hd.deriv
  change deriv (actualRankinContinuation D E) x =
    2 * (D.Z E x x / regularizedZeta M x) + (2 * x - 1) * _ at he
  have hx : 2 * x - 1 = 0 := by norm_num [x]
  rw [hx, zero_mul, add_zero] at he
  change D.Z E x x = (1 / 2 : ℂ) * _ * deriv (actualRankinContinuation D E) x
  rw [he, ← regularizedZeta_center M]
  change D.Z E x x = (1 / 2 : ℂ) * regularizedZeta M x * (2 * (D.Z E x x / regularizedZeta M x))
  field_simp [hne]

end

end AbcLFunctions.RankinSelberg
