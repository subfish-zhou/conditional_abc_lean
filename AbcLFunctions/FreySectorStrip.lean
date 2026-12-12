import AbcLFunctions.FreyBoundaryInterpolation
import AbcLFunctions.SectorContinuationAssembly

/-! The regularized Frey strip has finite order by the sector's tube growth. -/

namespace AbcLFunctions

open Set Continuation

noncomputable section

/-- The regularized growth of the two-variable continuation controls the central
Frey strip used in §4.2. The fixed-curve polynomial bound gives exponential type. -/
theorem DoubleDirichlet.freyClearedStripFiniteOrder_of_regularized_growth
    {I : CurveInvariants} (D : DoubleDirichlet I) {F : RationalCurve → ℂ × ℂ → ℂ}
    (hF : ∀ E, TubePolynomialGrowth (F E) univ)
    (hreg : ∀ E z, LocalFactors.polarFactor z ≠ 0 →
      F E z = LocalFactors.polarFactor z * D.Z E z.1 z.2) :
    FreyClearedStripFiniteOrder D := by
  intro t ρ _ hρ
  let E := freyCurve t
  let K : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc (-1) 1
  obtain ⟨C, hC, k, hbound⟩ := hF E K (isCompact_singleton.prod isCompact_Icc) (subset_univ _)
  refine ⟨C * 3 ^ k, k, 1, by positivity, Nat.cast_nonneg _, fun w hw ht => ?_⟩
  let z : ℂ × ℂ := (1 / 2, w)
  have hz : z ∈ tube K := by
    change ((1 / 2 : ℂ).re - 1 / 2, w.re - 1 / 2) ∈ K
    refine ⟨by norm_num, ?_, ?_⟩
    · linarith [hw.1]
    · linarith [hw.2]
  have h₀ : w ≠ 0 := fun h => by norm_num [h] at ht
  have h₁ : w ≠ 1 := fun h => by norm_num [h] at ht
  have hp : LocalFactors.polarFactor z ≠ 0 := by
    change LocalFactors.polarFactor ((1 / 2 : ℂ), w) ≠ 0
    rw [central_polarFactor]
    exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
  have he : F E z = w ^ 2 * (1 - w) ^ 2 * D.Z E (1 / 2) w := by
    have h := hreg E z hp
    change F E z = LocalFactors.polarFactor ((1 / 2 : ℂ), w) * D.Z E (1 / 2) w at h
    rw [central_polarFactor] at h
    exact h.trans (by ring)
  have hnorm : ‖z‖ ≤ 2 + |w.im| := by
    apply max_le
    · change ‖(1 / 2 : ℂ)‖ ≤ _
      norm_num [norm_div]
      linarith [abs_nonneg w.im]
    · have h := Complex.norm_le_abs_re_add_abs_im w
      have hreal : |w.re| ≤ 2 := abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
      exact h.trans (add_le_add_left hreal _)
  have hscale : 1 + ‖z‖ ≤ 3 * Real.exp |w.im| := by
    have h := Real.add_one_le_exp |w.im|
    linarith [abs_nonneg w.im]
  change ‖w ^ 2 * (1 - w) ^ 2 * D.Z E (1 / 2) w‖ ≤ _
  rw [← he]
  calc
    _ ≤ C * (1 + ‖z‖) ^ k := hbound z hz
    _ ≤ C * (3 * Real.exp |w.im|) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale _) hC
    _ = _ := by rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, pow_one]

/-- The actual sector continuation supplies the Frey strip's finite order. -/
theorem ActualSectorContinuations.freyClearedStripFiniteOrder
    {I : CurveInvariants} (S : ActualSectorContinuations I)
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E) :
    FreyClearedStripFiniteOrder (S.doubleDirichlet hN) :=
  (S.doubleDirichlet hN).freyClearedStripFiniteOrder_of_regularized_growth
    S.clearedAverage_growth S.clearedAverage_eq

end

end AbcLFunctions
