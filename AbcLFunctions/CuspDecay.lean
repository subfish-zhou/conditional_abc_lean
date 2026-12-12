import AbcLFunctions.EulerRestoration
import Mathlib.NumberTheory.ModularForms.LFunction
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! Uniform cusp decay derived from the polynomial Fourier-coefficient bound. -/

open Complex UpperHalfPlane CongruenceSubgroup
open Filter Asymptotics

namespace AbcLFunctions

noncomputable section

def cuspDecayConstant : ℝ := 120 * ∑' n : ℕ, ((n : ℝ) ^ 2)⁻¹

theorem cuspDecayConstant_nonneg : 0 ≤ cuspDecayConstant := by
  exact mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)

private theorem cubic_times_exp_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x ^ 3 * Real.exp (-(x * y)) ≤ (120 * (y ^ 5)⁻¹) * (x ^ 2)⁻¹ := by
  have hxy : 0 < x * y := mul_pos hx hy
  have he := Real.pow_div_factorial_le_exp (x * y) hxy.le 5
  norm_num at he
  have hden : 0 < (x * y) ^ 5 := by positivity
  have hexp : Real.exp (-(x * y)) ≤ 120 / (x * y) ^ 5 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hden, one_mul]
    have h := (div_le_iff₀ (by norm_num : (0 : ℝ) < 120)).mp he
    simpa only [mul_comm (Real.exp (x * y)) (120 : ℝ)] using h
  calc
    _ ≤ x ^ 3 * (120 / (x * y) ^ 5) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by field_simp

/-- For a cusp form of width one, a cubic bound on the Fourier coefficients yields
an explicit uniform bound at every point of the upper half-plane. -/
theorem norm_cuspForm_le_cubic_qExpansion_decay
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : CuspForm Γ k) (hwidth : (1 : ℝ) ∈ Γ.strictPeriods)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3)
    (τ : ℍ) : ‖f τ‖ ≤ cuspDecayConstant * (τ.im ^ 5)⁻¹ * Real.exp (-τ.im) := by
  let _ : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos hwidth⟩
  let a : ℕ → ℂ := fun n => (qExpansion 1 f).coeff n * Function.Periodic.qParam 1 τ ^ n
  let d : ℝ := 120 * (τ.im ^ 5)⁻¹ * Real.exp (-τ.im)
  have hs : HasSum a (f τ) := ModularForm.hasSum_qExpansion f one_pos hwidth τ
  have hmajor (n : ℕ) : ‖a n‖ ≤ d * ((n : ℝ) ^ 2)⁻¹ := by
    by_cases hn : n = 0
    · subst n
      simp [a, CuspFormClass.qExpansion_coeff_zero f one_pos hwidth]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hscale : (n : ℝ) + 1 ≤ 2 * Real.pi * n := by nlinarith
    have hpow : ‖Function.Periodic.qParam 1 τ‖ ^ n ≤
        Real.exp (-(τ.im)) * Real.exp (-((n : ℝ) * τ.im)) := by
      rw [Function.Periodic.norm_qParam, div_one, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      change (n : ℝ) * (-2 * Real.pi * τ.im) ≤ -τ.im + -((n : ℝ) * τ.im)
      nlinarith [mul_le_mul_of_nonneg_right hscale τ.im_pos.le]
    calc
      _ = ‖(qExpansion 1 f).coeff n‖ * ‖Function.Periodic.qParam 1 τ‖ ^ n := by
        dsimp [a]
        rw [norm_mul, norm_pow]
      _ ≤ (n : ℝ) ^ 3 * (Real.exp (-τ.im) * Real.exp (-((n : ℝ) * τ.im))) :=
        mul_le_mul (hcoeff n hn) hpow (by positivity) (by positivity)
      _ = ((n : ℝ) ^ 3 * Real.exp (-((n : ℝ) * τ.im))) * Real.exp (-τ.im) := by ring
      _ ≤ ((120 * (τ.im ^ 5)⁻¹) * ((n : ℝ) ^ 2)⁻¹) * Real.exp (-τ.im) :=
        mul_le_mul_of_nonneg_right (cubic_times_exp_le hnpos τ.im_pos) (by positivity)
      _ = _ := by dsimp [d]; ring
  have hP : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := Real.summable_nat_pow_inv.mpr (by decide)
  have hS := hP.mul_left d
  have hNorm : Summable (fun n : ℕ => ‖a n‖) := hS.of_nonneg_of_le (fun _ => norm_nonneg _) hmajor
  rw [← hs.tsum_eq]
  calc
    _ ≤ ∑' n, ‖a n‖ := norm_tsum_le_tsum_norm hNorm
    _ ≤ ∑' n : ℕ, d * ((n : ℝ) ^ 2)⁻¹ := hNorm.tsum_le_tsum hmajor hS
    _ = _ := by rw [tsum_mul_left]; dsimp [d, cuspDecayConstant]; ring

/-- At a positive scale `Q` the cusp bound becomes `C Q^5 exp(-t/Q)` for `t ≥ 1`. -/
theorem norm_gamma0_cuspForm_scaled_decay {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3)
    {Q t : ℝ} (hQ : 0 < Q) (ht : 1 ≤ t) :
    ‖f (ofComplex (Complex.I * (↑(Q⁻¹ * t) : ℂ)))‖ ≤
      cuspDecayConstant * Q ^ (5 : ℝ) * Real.exp (-(Q⁻¹ * t)) := by
  let Γ : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  have hwidth : (1 : ℝ) ∈ Γ.strictPeriods := by
    simpa only [show Γ.strictWidthInfty = 1 from strictWidthInfty_Gamma0 N] using
      Γ.strictWidthInfty_mem_strictPeriods
  let y := Q⁻¹ * t
  have hy : 0 < y := mul_pos (inv_pos.mpr hQ) (zero_lt_one.trans_le ht)
  have him : (Complex.I * (y : ℂ)).im = y := by simp [Complex.mul_im]
  have hτ : (ofComplex (Complex.I * (y : ℂ))).im = y := by
    rw [ofComplex_apply_of_im_pos (him.symm ▸ hy)]
    exact him
  have hd := norm_cuspForm_le_cubic_qExpansion_decay f hwidth hcoeff
    (ofComplex (Complex.I * (y : ℂ)))
  rw [hτ] at hd
  refine hd.trans ?_
  have hyinv : y⁻¹ ≤ Q := by
    rw [inv_le_comm₀ hy hQ, show y = Q⁻¹ * t from rfl]
    exact le_mul_of_one_le_right (inv_nonneg.mpr hQ.le) ht
  have hPow : (y ^ 5)⁻¹ ≤ Q ^ (5 : ℝ) := by
    rw [← inv_pow, show Q ^ (5 : ℝ) = Q ^ (5 : ℕ) from Real.rpow_natCast Q 5]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hy.le) hyinv _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hPow cuspDecayConstant_nonneg) (by positivity)

/-- A level-scaled cusp form with cubic coefficients decays faster than any power. -/
theorem isBigO_gamma0_cuspForm_scaled {N : ℕ} [NeZero N] {k : ℤ}
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (hcoeff : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3)
    {Q : ℝ} (hQ : 0 < Q) (r : ℝ) :
    (fun t : ℝ => f (ofComplex (Complex.I * (↑(Q⁻¹ * t) : ℂ)))) =O[atTop]
      (fun t : ℝ => t ^ r) := by
  have hO : (fun t : ℝ => f (ofComplex (Complex.I * (↑(Q⁻¹ * t) : ℂ)))) =O[atTop]
      (fun t : ℝ => Real.exp (-(Q⁻¹ * t))) := by
    apply isBigO_iff.mpr
    refine ⟨cuspDecayConstant * Q ^ (5 : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact norm_gamma0_cuspForm_scaled_decay f hcoeff hQ ht
  apply hO.trans
  simpa only [neg_mul] using (isLittleO_exp_neg_mul_rpow_atTop (inv_pos.mpr hQ) r).isBigO

/-- Quantitative decay for a weight-two cusp form matching the Hasse–Weil
coefficients of an elliptic curve. The scale used in the Fricke transform is
the square root of its level. -/
theorem norm_elliptic_modularForm_scaled_decay (E : RationalCurve) {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (hmatch : ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.val.LFunction n : ℂ))
    {t : ℝ} (ht : 1 ≤ t) :
    ‖f (ofComplex (Complex.I * (↑(t / Real.sqrt N) : ℂ)))‖ ≤
      cuspDecayConstant * (Real.sqrt N) ^ (5 : ℝ) * Real.exp (-(t / Real.sqrt N)) := by
  have hQ : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos N)
  have hcoeff (n : ℕ) (hn : n ≠ 0) : ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3 := by
    rw [hmatch]
    exact norm_rationalLFunction_le_cube E hn
  simpa only [div_eq_mul_inv, mul_comm t] using norm_gamma0_cuspForm_scaled_decay f hcoeff hQ ht

end

end AbcLFunctions
