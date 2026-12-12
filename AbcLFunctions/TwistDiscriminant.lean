import AbcLFunctions.FreyGeometry
import AbcLFunctions.LocalEuler

/-! A fixed integral equation controls the discriminants of all its twists. -/

namespace AbcLFunctions

open WeierstrassCurve

private def integralCompletedSquareTwist (V : WeierstrassCurve ℤ) (d : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, d * V.b₂, 0, 8 * d ^ 2 * V.b₄, 16 * d ^ 3 * V.b₆⟩

private def twiceIntegralScale : VariableChange ℚ :=
  ⟨⟨(1 / 2 : ℚ), 2, by norm_num, by norm_num⟩, 0, 0, 0⟩

private theorem integralCompletedSquareTwist_baseChange (V : WeierstrassCurve ℤ) (d : ℤ) :
    (integralCompletedSquareTwist V d).baseChange ℚ =
      twiceIntegralScale • completedSquareTwist (V.baseChange ℚ) (d : ℚ) := by
  ext <;> simp [integralCompletedSquareTwist, twiceIntegralScale, completedSquareTwist,
    baseChange, variableChange_def, map_b₂, map_b₄, map_b₆] <;> ring

private theorem integralCompletedSquareTwist_Δ (V : WeierstrassCurve ℤ) (d : ℤ) :
    (integralCompletedSquareTwist V d).Δ = 2 ^ 12 * d ^ 6 * V.Δ := by
  apply Int.cast_injective (α := ℚ)
  have h := congrArg WeierstrassCurve.Δ (integralCompletedSquareTwist_baseChange V d)
  rw [baseChange, map_Δ, variableChange_Δ, completedSquareTwist_discriminant _ _ (by norm_num),
    baseChange, map_Δ] at h
  change ((integralCompletedSquareTwist V d).Δ : ℚ) =
    (↑twiceIntegralScale.u⁻¹ : ℚ) ^ 12 * ((d : ℚ) ^ 6 * (V.Δ : ℚ)) at h
  push_cast
  rw [h]
  norm_num [twiceIntegralScale]
  ring

/-- The least absolute discriminant of an integer twist is at most
`2^12 |d|^6` times that of the base curve. The additional power of two
clears the denominators introduced by completing the square. -/
theorem leastIntegralDiscriminant_quadraticTwist_le (E : RationalCurve) {d : ℤ} (hd : d ≠ 0) :
    leastIntegralDiscriminant (twistAt E d) ≤
      2 ^ 12 * d.natAbs ^ 6 * leastIntegralDiscriminant E := by
  obtain ⟨V, C, hC, hΔ⟩ := leastIntegralDiscriminant_mem E
  let C' : VariableChange ℚ := ⟨C.u, (d : ℚ) * C.r, 0, 0⟩
  have hChange : C' • (twistAt E d).val = completedSquareTwist (V.baseChange ℚ) (d : ℚ) := by
    rw [twistAt_of_ne_zero E hd]
    change C' • completedSquareTwist E.val (d : ℚ) = _
    rw [← completedSquareTwist_change E.val (d : ℚ) C (by norm_num), hC]
  have hle := leastIntegralDiscriminant_le (twistAt E d) (integralCompletedSquareTwist V d)
    (twiceIntegralScale * C') (by
      rw [mul_smul, hChange, integralCompletedSquareTwist_baseChange])
  simpa only [integralCompletedSquareTwist_Δ, Int.natAbs_mul, Int.natAbs_pow,
    show (2 : ℤ).natAbs = 2 by decide, hΔ] using hle

/-- Divisibility by the least discriminant supplies the growth input required
for the compact twist estimate for every fixed base curve. -/
theorem twist_conductor_le_sixth_power {I : CurveInvariants}
    (hdiv : ∀ E : RationalCurve, I.conductor E ∣ leastIntegralDiscriminant E)
    (E : RationalCurve) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : ℤ, TwistAdmissible (I.conductor E) d →
      (I.conductor (twistAt E d) : ℝ) ≤ B * (d.natAbs : ℝ) ^ 6 := by
  have hΔ : (0 : ℝ) < leastIntegralDiscriminant E := by
    exact_mod_cast leastIntegralDiscriminant_pos E
  refine ⟨2 ^ 12 * (leastIntegralDiscriminant E : ℝ), by positivity, fun d hd => ?_⟩
  have h₁ := Nat.le_of_dvd (leastIntegralDiscriminant_pos (twistAt E d)) (hdiv (twistAt E d))
  have h₂ := h₁.trans (leastIntegralDiscriminant_quadraticTwist_le E hd.1)
  have h₂' : (I.conductor (twistAt E d) : ℝ) ≤
      2 ^ 12 * (d.natAbs : ℝ) ^ 6 * (leastIntegralDiscriminant E : ℝ) := by exact_mod_cast h₂
  simpa only [mul_right_comm] using h₂'

end AbcLFunctions
