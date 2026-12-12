import AbcLFunctions.ActualRankinSelberg
import AbcLFunctions.GeneralReflectionConductor
import AbcLFunctions.FreyCharacterRightMoment
import AbcLFunctions.UniformCentralConvexity
import Mathlib.Analysis.Meromorphic.Basic

/-! The global meromorphic continuation following (3.15). -/

namespace AbcLFunctions.RankinSelberg

open Filter
open scoped Topology

/-- Restrict the entire two-variable regularization to the central slice.
The meromorphic germ is independent of the assigned values at the two poles. -/
theorem centralSlice_meromorphic {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) : Meromorphic (D.Z E (1 / 2)) := by
  obtain ⟨F, hF, hZ⟩ := D.regularized_entire E
  have hnum : Differentiable ℂ (fun w : ℂ => F ((1 / 2 : ℂ), w)) :=
    hF.comp (Differentiable.prodMk (differentiable_const _) differentiable_id)
  intro w
  have hden : AnalyticAt ℂ (fun z : ℂ => z ^ 2 * (z - 1) ^ 2) w :=
    (analyticAt_id.pow 2).mul ((analyticAt_id.sub analyticAt_const).pow 2)
  apply (((hnum.analyticAt w).meromorphicAt).div hden.meromorphicAt).congr
  have avoid (a : ℂ) : ∀ᶠ z in 𝓝[≠] w, z ≠ a := by
    rcases eq_or_ne w a with rfl | h
    · exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin h
  filter_upwards [avoid 0, avoid 1] with z hz₀ hz₁
  have hp : LocalFactors.polarFactor ((1 / 2 : ℂ), z) ≠ 0 := by
    rw [central_polarFactor]
    exact mul_ne_zero (pow_ne_zero _ hz₀) (pow_ne_zero _ (sub_ne_zero.mpr hz₁))
  change F ((1 / 2 : ℂ), z) / (z ^ 2 * (z - 1) ^ 2) = _
  rw [← central_polarFactor, hZ _ hp, mul_div_cancel_left₀ _ hp]

/-- The continuation of the actual last-square series is meromorphic on the entire plane. -/
theorem actualRankinContinuation_meromorphic {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) : Meromorphic (actualRankinContinuation D E) := by
  intro w
  have hlin : AnalyticAt ℂ (fun z : ℂ => 2 * z - 1) w :=
    (analyticAt_const.mul analyticAt_id).sub analyticAt_const
  exact (hlin.meromorphicAt.mul (centralSlice_meromorphic D E w)).div
    ((regularizedZeta_differentiable _).analyticAt w).meromorphicAt

end AbcLFunctions.RankinSelberg

namespace AbcLFunctions

open RankinSelberg

/-- For a fixed curve the two possible signed auxiliary conductors give a
constant in the usual central convexity estimate for all admissible twists. -/
theorem TateLevelFrickeForms.fixedCurve_twist_convexity (F : TateLevelFrickeForms)
    (E : RationalCurve) (P : DirichletInputs F.bsdInvariants) {e : ℝ} (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d, TwistAdmissible (curveAlgorithmicConductor E) d →
      ‖P.incompleteL E d (1/2)‖ ≤ C * (d.natAbs : ℝ) ^ (1/2 + 2*e) := by
  let N := curveAlgorithmicConductor E
  let Q := max (curveAlgorithmicConductor (twistAt E 1)) (curveAlgorithmicConductor (twistAt E (-1)))
  let a := 1/4 + e
  obtain ⟨L,hL,hfull⟩ := F.bsdFrickeForms.uniform_central_convexity he
  obtain ⟨U,hU,hinc⟩ := norm_rationalIncompleteL_central_le F (δ := 1) zero_lt_one
  refine ⟨U*(N:ℝ)^((1:ℝ))*L*(Q:ℝ)^a, by positivity, fun d hd => ?_⟩
  let i : {j : ℤ × ℕ // SeriesIndex N j} := ⟨(d,1),hd, Nat.one_pos, Nat.coprime_one_left _⟩
  obtain ⟨u,hu⟩ := auxiliary_twist_conductor_eq_signed F E (κ := 1)
    (by constructor <;> simp) (by simp) i
  change curveAlgorithmicConductor (twistAt E (1*d)) =
    curveAlgorithmicConductor (twistAt E (1*(u:ℤ))) * d.natAbs^2 at hu
  simp only [one_mul] at hu
  have hq : curveAlgorithmicConductor (twistAt E (u:ℤ)) ≤ Q := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hqR : (curveAlgorithmicConductor (twistAt E d):ℝ) ≤ (Q:ℝ)*(d.natAbs:ℝ)^2 := by
    exact_mod_cast (hu.le.trans (Nat.mul_le_mul_right _ hq))
  have hpow : ((d.natAbs:ℝ)^2)^a = (d.natAbs:ℝ)^(1/2 + 2*e) := by
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    congr 1
    dsimp only [a]
    norm_num
    ring
  have hLval : ‖F.bsdInvariants.lFunction (twistAt E d) 1‖ ≤ L*((Q:ℝ)*(d.natAbs:ℝ)^2)^a :=
    (hfull _).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqR
      (by positivity)) hL.le)
  rw [P.incompleteL_eq_rational E hd]
  calc
    _ ≤ (U*(N:ℝ)^(1:ℝ))*(L*((Q:ℝ)*(d.natAbs:ℝ)^2)^a) :=
      (hinc E d).trans (mul_le_mul_of_nonneg_left hLval (by positivity))
    _ = _ := by rw [Real.mul_rpow (Nat.cast_nonneg _) (sq_nonneg _),hpow]; ring

/-- Formula (3.15) on the precise half-plane in the paper, for every rational
elliptic curve in the modular attachment. Both series are absolutely convergent. -/
theorem TateLevelFrickeForms.paper_rankin_factorization (F : TateLevelFrickeForms)
    (E : RationalCurve) {w : ℂ} (hw : 3/2 < w.re) :
    let D := F.paperDoubleDirichlet
    Summable (fun i => ‖D.inputs.term E (1/2) w i‖) ∧
    Summable (fun i => ‖actualRankinTerm D.inputs E w i‖) ∧
    actualRankinContinuation D E w = actualRankinSeries D.inputs E w ∧
    D.Z E (1/2) w = incompleteZeta (2*curveAlgorithmicConductor E) (2*w) *
      actualRankinSeries D.inputs E w := by
  let D := F.paperDoubleDirichlet
  let e := (w.re-3/2)/4
  obtain ⟨C,hC,h⟩ := F.fixedCurve_twist_convexity E D.inputs (e := e) (by dsimp [e]; linarith)
  have hρ : (1/2+2*e)+1 < w.re := by dsimp [e]; linarith
  have hσ : 1 < w.re := by linarith
  have hz := centralTermsSummable_of_convexity D.inputs E hC h w hσ.le hρ
  have hfar := central_far_right_of_uniform_twist_bounds D E (F.bsdFrickeForms.incomplete_compact_growth
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant D.inputs E)
  exact ⟨hz, actualRankinTermsSummable _ _ hz, actualRankinContinuation_eq_series D E hC h hfar w hσ hρ,
    centralSlice_eq_zeta_mul_actualRankinSeries D E hC h hfar w hσ hρ⟩

end AbcLFunctions
