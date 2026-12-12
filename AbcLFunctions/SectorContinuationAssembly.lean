import AbcLFunctions.ActualResidueAssembly
import AbcLFunctions.CentralContinuationGrowth

/-! The class continuations yield the series and its growth in the first moment. -/

namespace AbcLFunctions

open Set Continuation
open scoped BigOperators

noncomputable section

open Classical in
/-- The continuations of the actual columns indexed by sign and unit square class. -/
structure ActualSectorContinuations (I : CurveInvariants) where
  sector : ∀ E : RationalCurve, CurveResidueSector I E → ℂ → ℂ → ℂ
  right : ∀ E, ∃ B : ℝ, ∀ C (s w : ℂ), B < s.re → B < w.re →
    sector E C s w = ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s,w)
  cleared : ∀ E : RationalCurve, CurveResidueSector I E → ℂ × ℂ → ℂ
  entire : ∀ E C, Differentiable ℂ (cleared E C)
  cleared_eq : ∀ E C z, LocalFactors.polarFactor z ≠ 0 →
    cleared E C z = LocalFactors.polarFactor z * sector E C z.1 z.2
  growth : ∀ E C, TubePolynomialGrowth (cleared E C) univ

namespace ActualSectorContinuations

variable {I : CurveInvariants} (S : ActualSectorContinuations I)

def clearedAverage (E : RationalCurve) (z : ℂ × ℂ) : ℂ :=
  (∑ C, S.cleared E C z) / 2

theorem clearedAverage_entire (E : RationalCurve) : Differentiable ℂ (S.clearedAverage E) := by
  change Differentiable ℂ (fun z : ℂ × ℂ => (∑ C, S.cleared E C z) / 2)
  have h : Differentiable ℂ (fun z : ℂ × ℂ => ∑ C, S.cleared E C z) :=
    Differentiable.fun_sum (u := Finset.univ) (fun C _ => S.entire E C)
  simpa only [div_eq_mul_inv] using h.mul_const (2 : ℂ)⁻¹

theorem clearedAverage_eq (E : RationalCurve) (z : ℂ × ℂ)
    (hz : LocalFactors.polarFactor z ≠ 0) :
    S.clearedAverage E z = LocalFactors.polarFactor z * ((∑ C, S.sector E C z.1 z.2) / 2) := by
  simp only [clearedAverage, fun C => S.cleared_eq E C z hz, ← Finset.mul_sum, mul_div_assoc]

/-- The mean of the two signs, with each sign summed over all its square classes. -/
def doubleDirichlet (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E) : DoubleDirichlet I where
  inputs := I.dirichletInputs
  Z E s w := (∑ C, S.sector E C s w) / 2
  eq_series E := by
    obtain ⟨B, hB⟩ := S.right E
    obtain ⟨M, hM, hbound⟩ := initialSeries_normalConvergence_rightTube I.dirichletInputs E
    refine ⟨max B 5, fun s w hs hw => ?_⟩
    have hs5 := (le_max_right B 5).trans_lt hs
    have hw5 := (le_max_right B 5).trans_lt hw
    refine ⟨Summable.of_norm_bounded hM (fun i => hbound i s w hs5.le hw5.le), ?_⟩
    simp only [fun C => hB C s w ((le_max_left B 5).trans_lt hs) ((le_max_left B 5).trans_lt hw),
      ellipticSectorSum_eq_initial E (hN E) (by linarith : 2 < s.re) (by linarith : 2 ≤ w.re)]
  regularized_entire E := ⟨S.clearedAverage E, S.clearedAverage_entire E, S.clearedAverage_eq E⟩

@[simp] theorem doubleDirichlet_Z (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (E : RationalCurve) (s w : ℂ) : (S.doubleDirichlet hN).Z E s w = (∑ C, S.sector E C s w) / 2 :=
  rfl

theorem clearedAverage_growth (E : RationalCurve) :
    TubePolynomialGrowth (S.clearedAverage E) univ := by
  classical
  intro K hK hKU
  choose M hM k h using fun C : CurveResidueSector I E => S.growth E C K hK hKU
  let n := (Finset.univ : Finset (CurveResidueSector I E)).sup k
  refine ⟨(∑ C, M C) / 2, div_nonneg (Finset.sum_nonneg (fun C _ => hM C)) (by norm_num),
    n, fun z hz => ?_⟩
  have hbound (C : CurveResidueSector I E) : ‖S.cleared E C z‖ ≤ M C * (1 + ‖z‖) ^ n :=
    (h C z hz).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simp) (Finset.le_sup (Finset.mem_univ C))) (hM C))
  rw [clearedAverage, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num, div_mul_eq_mul_div,
    Finset.sum_mul]
  exact div_le_div_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ => hbound C))
    (by norm_num)

/-- The averaged family has the center-line finite order used in Theorem 3.1. -/
theorem centralFiniteOrder (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E) :
    CentralFiniteOrder (S.doubleDirichlet hN) :=
  (S.doubleDirichlet hN).centralFiniteOrder_of_regularized_growth
    S.clearedAverage_growth S.clearedAverage_eq

end ActualSectorContinuations

end
end AbcLFunctions
