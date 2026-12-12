import AbcLFunctions.CuspDecay
import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrating a weight-two Fourier expansion on the scaled imaginary axis. -/

open Complex UpperHalfPlane CongruenceSubgroup MeasureTheory Set

namespace AbcLFunctions

private theorem integrate_exponential_tail {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha₀ : a 0 = 0) (ha : ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ (n : ℝ) ^ 3)
    (f : ℝ → ℂ) (hf : ∀ t ∈ Ioi (1 : ℝ),
      HasSum (fun n : ℕ => a n * (Real.exp ((-r * n) * t) : ℝ)) (f t)) :
    HasSum (fun n : ℕ => a n / (r * n) * (Real.exp (-r * n) : ℝ))
      (∫ t in Ioi (1 : ℝ), f t) := by
  let g (n : ℕ) (t : ℝ) : ℂ := a n * (Real.exp ((-r * n) * t) : ℝ)
  have hneg (n : ℕ) (hn : n ≠ 0) : -r * n < 0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
  have hInt (n : ℕ) : IntegrableOn (g n) (Ioi 1) := by
    by_cases hn : n = 0
    · simp [g, hn, ha₀]
    · exact ((integrableOn_exp_mul_Ioi (hneg n hn) 1).ofReal).const_mul _
  have hNorm (n : ℕ) :
      (∫ t in Ioi (1 : ℝ), ‖g n t‖) = ‖a n‖ / (r * n) * Real.exp (-r * n) := by
    by_cases hn : n = 0
    · simp [g, hn, ha₀]
    · simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.abs_exp]
      rw [integral_const_mul, integral_exp_mul_Ioi (hneg n hn), mul_one]
      ring
  have hSum : Summable fun n : ℕ => ∫ t in Ioi (1 : ℝ), ‖g n t‖ := by
    refine ((Real.summable_pow_mul_exp_neg_nat_mul 2 hr).mul_left r⁻¹).of_nonneg_of_le
      (fun n => integral_nonneg (fun _ => norm_nonneg _)) (fun n => ?_)
    rw [hNorm]
    by_cases hn : n = 0
    · simp [hn]
    · have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      calc
        _ ≤ (n : ℝ) ^ 3 / (r * n) * Real.exp (-r * n) := by
          gcongr
          exact ha n hn
        _ = _ := by field_simp
  have h := hasSum_integral_of_summable_integral_norm hInt hSum
  have ht : (∫ t in Ioi (1 : ℝ), ∑' n, g n t) = ∫ t in Ioi (1 : ℝ), f t :=
    setIntegral_congr_fun measurableSet_Ioi (fun t ht => (hf t ht).tsum_eq)
  rw [ht] at h
  refine h.congr_fun (fun n => ?_)
  by_cases hn : n = 0
  · simp [g, hn, ha₀]
  · simp only [g, integral_const_mul, integral_complex_ofReal,
      integral_exp_mul_Ioi (hneg n hn), mul_one]
    push_cast
    ring

/-- The imaginary-axis period above height `1/Q`, with the integration variable
scaled by `Q`. The zero coefficient vanishes since the form is cuspidal. -/
theorem hasSum_scaled_cusp_period_of_period_one {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (hw : (1 : ℝ) ∈ Γ.strictPeriods)
    (ha : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3)
    {Q : ℝ} (hQ : 0 < Q) :
    HasSum (fun n : ℕ => (qExpansion 1 f).coeff n / (↑(2 * Real.pi / Q) * n) *
      (Real.exp (-(2 * Real.pi / Q) * n) : ℝ))
      (∫ t in Ioi (1 : ℝ), resToImagAxis (f : ℍ → ℂ) (t / Q)) := by
  let _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hw⟩
  apply integrate_exponential_tail (by positivity : 0 < 2 * Real.pi / Q)
    (CuspFormClass.qExpansion_coeff_zero f one_pos hw) ha
  intro t ht
  have hy : 0 < t / Q := div_pos (zero_lt_one.trans ht) hQ
  rw [resToImagAxis_of_pos _ hy]
  apply (ModularForm.hasSum_qExpansion f one_pos hw _).congr_fun
  intro n
  congr 1
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  simp only [div_eq_mul_inv, inv_one, mul_comm, mul_left_comm, mul_assoc]
  rw [← mul_assoc Complex.I, Complex.I_mul_I, neg_one_mul]
  ring

theorem hasSum_scaled_cusp_period {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (ha : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3)
    {Q : ℝ} (hQ : 0 < Q) :
    HasSum (fun n : ℕ => (qExpansion 1 f).coeff n / (↑(2 * Real.pi / Q) * n) *
      (Real.exp (-(2 * Real.pi / Q) * n) : ℝ))
      (∫ t in Ioi (1 : ℝ), resToImagAxis (f : ℍ → ℂ) (t / Q)) :=
  hasSum_scaled_cusp_period_of_period_one f
    (strictWidthInfty_Gamma0 N ▸ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictWidthInfty_mem_strictPeriods)
    ha hQ

end AbcLFunctions
