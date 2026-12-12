import AbcLFunctions.ResidueEstimate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic

/-! The explicit smoothing parameters in Watkins, Lemma 3.4. -/

open MeasureTheory
open scoped BigOperators ComplexConjugate Interval

namespace AbcLFunctions

/-- The real point in the zero-free interval used in the smoothing argument. -/
noncomputable def watkinsPoint (Q : ℝ) : ℝ :=
  1 - 1 / (25 * Real.log Q)

/-- The scale used in Watkins's exponential smoothing argument. -/
noncomputable def watkinsScale (Q : ℝ) : ℝ :=
  (4000000 * Q) ^ (50 / 49 : ℝ)

private theorem log_watkins_conductor_lower {Q : ℝ} (hQ : 142 ≤ Q) :
    (483 / 100 : ℝ) ≤ Real.log Q := by
  have hpow : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    change Real.log (128 : ℝ) = ((7 : ℕ) : ℝ) * Real.log 2
    rw [← Real.log_pow]
    norm_num
  have hlog : Real.log (128 : ℝ) ≤ Real.log Q :=
    Real.log_le_log (by norm_num) (by linarith)
  linarith [Real.log_two_gt_d9]

private theorem log_watkins_base_upper : Real.log (4000000 : ℝ) ≤ 7634 / 500 := by
  have hpow : Real.log (4194304 : ℝ) = 22 * Real.log 2 := by
    change Real.log (4194304 : ℝ) = ((22 : ℕ) : ℝ) * Real.log 2
    rw [← Real.log_pow]
    norm_num
  have hlog : Real.log (4000000 : ℝ) ≤ Real.log 4194304 :=
    Real.log_le_log (by norm_num) (by norm_num)
  linarith [Real.log_two_lt_d9]

theorem watkinsPoint_lower {Q : ℝ} (hQ : 142 ≤ Q) :
    (99 / 100 : ℝ) ≤ watkinsPoint Q := by
  have hlog := log_watkins_conductor_lower hQ
  have hden : 0 < 25 * Real.log Q := by linarith
  unfold watkinsPoint
  have h : (1 : ℝ) / (25 * Real.log Q) ≤ 1 / 100 :=
    (div_le_iff₀ hden).2 (by linarith)
  linarith

theorem watkinsPoint_lt_one {Q : ℝ} (hQ : 142 ≤ Q) :
    watkinsPoint Q < 1 := by
  have hlog : 0 < Real.log Q := lt_of_lt_of_le (by norm_num) (log_watkins_conductor_lower hQ)
  have hδ : 0 < (1 : ℝ) / (25 * Real.log Q) := by positivity
  unfold watkinsPoint
  linarith

theorem watkinsScale_lower {Q : ℝ} (hQ : 142 ≤ Q) :
    (4000000 : ℝ) ≤ watkinsScale Q := by
  have hbase : (1 : ℝ) ≤ 4000000 * Q := by linarith
  unfold watkinsScale
  calc
    (4000000 : ℝ) ≤ 4000000 * Q := by linarith
    _ = (4000000 * Q) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hbase (by norm_num)

theorem watkinsScale_smoothing_error {Q : ℝ} (hQ : 142 ≤ Q) :
    20 * Real.sqrt Q * watkinsScale Q ^ (1 / 2 - watkinsPoint Q) ≤ 1 / 100 := by
  have hQ0 : 0 ≤ Q := by linarith
  have hX := watkinsScale_lower hQ
  have hX1 : 1 ≤ watkinsScale Q := by linarith
  have hX0 : 0 ≤ watkinsScale Q := by linarith
  have hbase : (0 : ℝ) ≤ 4000000 * Q := by positivity
  have hpower : watkinsScale Q ^ (49 / 100 : ℝ) = 2000 * Real.sqrt Q := by
    unfold watkinsScale
    rw [← Real.rpow_mul hbase, show (50 / 49 : ℝ) * (49 / 100) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4000000)]
    have hs : Real.sqrt (4000000 : ℝ) = 2000 := by
      rw [show (4000000 : ℝ) = 2000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs]
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.2 (by linarith)
  have hb := watkinsPoint_lower hQ
  calc
    20 * Real.sqrt Q * watkinsScale Q ^ (1 / 2 - watkinsPoint Q)
        ≤ 20 * Real.sqrt Q * watkinsScale Q ^ (-(49 / 100) : ℝ) := by
          gcongr
          linarith
    _ = 1 / 100 := by
      rw [Real.rpow_neg hX0, hpower]
      field_simp
      norm_num

theorem watkinsScale_residue_factor {Q : ℝ} (hQ : 142 ≤ Q) :
    watkinsScale Q ^ (1 - watkinsPoint Q) ≤ 119 / 100 := by
  have hlog := log_watkins_conductor_lower hQ
  have hbase : (0 : ℝ) < 4000000 * Q := by linarith
  have hX0 : 0 < watkinsScale Q := lt_of_lt_of_le (by norm_num) (watkinsScale_lower hQ)
  have hQ0 : 0 < Q := by linarith
  have hlogX : Real.log (watkinsScale Q) ≤ (43 / 10 : ℝ) * Real.log Q := by
    unfold watkinsScale
    rw [Real.log_rpow hbase, Real.log_mul (by norm_num) hQ0.ne']
    linarith [log_watkins_base_upper]
  have hden : 0 < 25 * Real.log Q := by linarith
  have hexponent : Real.log (watkinsScale Q) * (1 - watkinsPoint Q) ≤ 43 / 250 := by
    unfold watkinsPoint
    rw [show (1 : ℝ) - (1 - 1 / (25 * Real.log Q)) = 1 / (25 * Real.log Q) by ring,
      mul_one_div]
    exact (div_le_iff₀ hden).2 (by linarith)
  have hexp : Real.exp (43 / 250 : ℝ) ≤ 119 / 100 := by
    refine (Real.exp_bound' (by norm_num) (by norm_num) (n := 3) (by decide)).trans ?_
    norm_num [Finset.sum_range_succ]
  rw [Real.rpow_def_of_pos hX0]
  exact (Real.exp_le_exp.mpr hexponent).trans hexp

theorem watkinsPoint_gamma_bound {Q : ℝ} (hQ : 142 ≤ Q) :
    Real.Gamma (1 - watkinsPoint Q) ≤ 25 * Real.log Q := by
  let δ := 1 - watkinsPoint Q
  have hδ : 0 < δ := sub_pos.2 (watkinsPoint_lt_one hQ)
  have hδ1 : δ ≤ 1 := by
    have hb := watkinsPoint_lower hQ
    dsimp [δ]
    linarith
  have hΓtwo : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one]
    norm_num
  have hΓ := Real.convexOn_Gamma.2
    (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (sub_nonneg.2 hδ1) hδ.le (show (1 - δ) + δ = 1 by ring)
  simp only [smul_eq_mul] at hΓ
  rw [show (1 - δ) * (1 : ℝ) + δ * 2 = δ + 1 by ring, Real.Gamma_one, hΓtwo,
    Real.Gamma_add_one hδ.ne'] at hΓ
  have hv : Real.Gamma δ ≤ 1 / δ := (le_div_iff₀ hδ).2 (by linarith)
  have heq : (1 : ℝ) / δ = 25 * Real.log Q := by
    dsimp [δ, watkinsPoint]
    rw [show (1 : ℝ) - (1 - 1 / (25 * Real.log Q)) = 1 / (25 * Real.log Q) by ring,
      one_div_one_div]
  exact hv.trans_eq heq

/-- On the zero-free real interval, removing the simple pole at one recovers
the sign of the unregularized value at the smoothing point. -/
theorem watkinsPoint_value_neg_of_zero_free {Q : ℝ} (hQ : 142 ≤ Q)
    {L regular : ℝ → ℝ}
    (hcont : ContinuousOn regular (Set.Icc (watkinsPoint Q) 1))
    (hregular : ∀ x ∈ Set.Ico (watkinsPoint Q) 1, regular x = (x - 1) * L x)
    (hzeroFree : ∀ x ∈ Set.Ico (watkinsPoint Q) 1, L x ≠ 0)
    (hresidue : 0 < regular 1) :
    L (watkinsPoint Q) < 0 := by
  have hb := watkinsPoint_lt_one hQ
  by_contra! hsign
  have hleft : regular (watkinsPoint Q) ≤ 0 := by
    rw [hregular _ ⟨le_rfl, hb⟩]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hb.le) hsign
  rcases intermediate_value_Icc hb.le hcont ⟨hleft, hresidue.le⟩ with ⟨x, hx, hval⟩
  have hx' : x < 1 := (lt_or_eq_of_le hx.2).resolve_right (fun h => hresidue.ne' (h ▸ hval))
  rw [hregular _ ⟨hx.1, hx'⟩] at hval
  exact (mul_ne_zero (sub_ne_zero.2 hx'.ne) (hzeroFree _ ⟨hx.1, hx'⟩)) hval

/-- Euler's reflection formula on the line of real part one half. -/
theorem norm_Gamma_half_add_mul_I_sq (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 =
      Real.pi / Real.cosh (Real.pi * t) := by
  let z : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  have hconj : 1 - z = conj z := by
    norm_num [z, Complex.conj_I, show conj (2 : ℂ) = 2 from map_ofNat _ _]
    ring
  have hsin : Complex.sin ((Real.pi : ℂ) * z) = (Real.cosh (Real.pi * t) : ℂ) := by
    rw [show (Real.pi : ℂ) * z = (Real.pi : ℂ) / 2 + (Real.pi * t : ℝ) * Complex.I by
      push_cast
      dsimp [z]
      ring]
    rw [Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two, one_mul, zero_mul,
      add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  have h := congrArg norm (Complex.Gamma_mul_Gamma_one_sub z)
  rw [hconj, Complex.Gamma_conj, norm_mul, Complex.norm_conj, ← pow_two, hsin, norm_div,
    Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.norm_of_nonneg (Real.cosh_pos _).le] at h
  exact h

/-- The reflection formula gives a uniform exponential decay bound on the
line of real part one half. -/
theorem norm_Gamma_half_add_mul_I_le (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2) := by
  have hcosh : Real.exp (Real.pi * |t|) ≤ 2 * Real.cosh (Real.pi * t) := by
    have heq : Real.cosh (Real.pi * |t|) = Real.cosh (Real.pi * t) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_neg ht, mul_neg, Real.cosh_neg]
    rw [← heq, Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi * |t|))]
  have he : 0 < Real.exp (Real.pi * |t|) := Real.exp_pos _
  have hΓ := norm_Gamma_half_add_mul_I_sq t
  have hΓsq : ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ^ 2 ≤
      2 * Real.pi / Real.exp (Real.pi * |t|) := by
    rw [hΓ]
    apply (div_le_div_iff₀ (Real.cosh_pos _) he).2
    nlinarith [mul_le_mul_of_nonneg_left hcosh Real.pi_pos.le]
  have hsq : (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2)) ^ 2 =
      2 * Real.pi / Real.exp (Real.pi * |t|) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), pow_two, ← Real.exp_add,
      show -(Real.pi * |t|) / 2 + -(Real.pi * |t|) / 2 = -(Real.pi * |t|) by ring,
      Real.exp_neg, div_eq_mul_inv]
  rw [← hsq] at hΓsq
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hΓsq

/-- Taking absolute values in the beta integral replaces both complex
parameters by their real parts. -/
theorem norm_betaIntegral_le_re (u v : ℂ) :
    ‖Complex.betaIntegral u v‖ ≤
      (Complex.betaIntegral (u.re : ℂ) (v.re : ℂ)).re := by
  let f (x : ℝ) : ℝ := x ^ (u.re - 1) * (1 - x) ^ (v.re - 1)
  have hnorm (x : ℝ) (hx : x ∈ Set.Ioo 0 1) :
      ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)‖ = f x := by
    rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.2 hx.2)]
    simp [f]
  have hreal (x : ℝ) (hx : x ∈ Set.Ioo 0 1) :
      (x : ℂ) ^ ((u.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v.re : ℂ) - 1) = (f x : ℂ) := by
    simp only [← Complex.ofReal_one, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.2 hx.2.le),
      ← Complex.ofReal_mul, f]
  calc
    ‖Complex.betaIntegral u v‖
        ≤ ∫ x : ℝ in 0..1, ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ = ∫ x : ℝ in 0..1, f x :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hnorm
    _ = (Complex.betaIntegral (u.re : ℂ) (v.re : ℂ)).re := by
      unfold Complex.betaIntegral
      rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) hreal,
        intervalIntegral.integral_ofReal, Complex.ofReal_re]

/-- A real increment in the right half-plane controls the Gamma function's
norm by the corresponding ratio of real Gamma values. -/
theorem norm_Gamma_le_of_add_real {u : ℂ} {v : ℝ} (hu : 0 < u.re) (hv : 0 < v) :
    ‖Complex.Gamma u‖ ≤
      (Real.Gamma u.re / Real.Gamma (u.re + v)) * ‖Complex.Gamma (u + (v : ℂ))‖ := by
  have hΓv := Real.Gamma_pos_of_pos hv
  have hΓz : 0 < ‖Complex.Gamma (u + (v : ℂ))‖ := by
    refine norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos ?_)
    simpa using add_pos hu hv
  have hb := norm_betaIntegral_le_re u (v : ℂ)
  simp only [Complex.ofReal_re] at hb
  rw [Complex.betaIntegral_eq_Gamma_mul_div u (v : ℂ) hu (by simpa),
    Complex.betaIntegral_eq_Gamma_mul_div (u.re : ℂ) (v : ℂ) (by simpa) (by simpa),
    norm_div, norm_mul, ← Complex.ofReal_add, Complex.Gamma_ofReal,
    Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_div, Complex.ofReal_re, Complex.norm_of_nonneg hΓv.le] at hb
  have hm := (div_le_iff₀ hΓz).1 hb
  have hm' : ‖Complex.Gamma u‖ * Real.Gamma v ≤
      ((Real.Gamma u.re / Real.Gamma (u.re + v)) * ‖Complex.Gamma (u + (v : ℂ))‖) *
        Real.Gamma v := hm.trans_eq (by ring)
  exact (mul_le_mul_iff_of_pos_right hΓv).1 hm'

private theorem Gamma_le_Gamma_half {a : ℝ} (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) :
    Real.Gamma a ≤ Real.Gamma (1 / 2) := by
  have hΓhalf : 1 ≤ Real.Gamma (1 / 2) := by
    rw [Real.Gamma_one_half_eq, Real.one_le_sqrt]
    linarith [Real.pi_gt_three]
  have hav : (2 - 2 * a) + (2 * a - 1) = 1 := by ring
  have h := Real.convexOn_Gamma.2
    (show (1 / 2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show 0 ≤ 2 - 2 * a by linarith) (show 0 ≤ 2 * a - 1 by linarith) hav
  simp only [smul_eq_mul] at h
  rw [show (2 - 2 * a) * (1 / 2) + (2 * a - 1) * 1 = a by ring, Real.Gamma_one] at h
  have hmul := mul_le_mul_of_nonneg_left hΓhalf (show 0 ≤ 2 * a - 1 by linarith)
  nlinarith only [h, hmul]

/-- The Gamma factor on the shifted line is controlled by the Gamma factor on
the line of real part one half, uniformly in the smoothing point. -/
theorem norm_Gamma_shifted_le {b : ℝ} (hb : 99 / 100 ≤ b) (hb' : b ≤ 1) (t : ℝ) :
    ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (100 / 49 : ℝ) * ‖Complex.Gamma ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let z : ℂ := 1 / 2 + (t : ℂ) * Complex.I
  let s : ℂ := ((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I
  have hzre : z.re = 1 / 2 := by norm_num [z, Complex.div_re]
  have hzim : z.im = t := by norm_num [z, Complex.div_im]
  have hsre : s.re = 1 / 2 - b := by simp [s]
  have hsim : s.im = t := by simp [s]
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hzre
    norm_num at hzre
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hsre
    linarith
  have hsu : (s + 1).re = 3 / 2 - b := by simp [hsre]; ring
  have hsz : (s + 1) + (b : ℂ) = z + 1 := by
    dsimp [s, z]
    push_cast
    ring
  have hg := norm_Gamma_le_of_add_real (u := s + 1) (v := b)
    (show 0 < (s + 1).re by rw [hsu]; linarith) (show 0 < b by linarith)
  rw [hsz, hsu, show (3 / 2 - b + b : ℝ) = 3 / 2 by ring,
    Complex.Gamma_add_one s hs0, Complex.Gamma_add_one z hz0, norm_mul, norm_mul] at hg
  have hΓ : Real.Gamma (3 / 2 - b) / Real.Gamma (3 / 2) ≤ 2 := by
    have ht := Gamma_le_Gamma_half (a := 3 / 2 - b) (by linarith) (by linarith)
    apply (div_le_iff₀ (Real.Gamma_pos_of_pos (by norm_num))).2
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
    linarith
  have hz_le : ‖z‖ ≤ (50 / 49 : ℝ) * ‖s‖ := by
    apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
    rw [mul_pow]
    have hzsq := Complex.sq_norm_sub_sq_re z
    have hssq := Complex.sq_norm_sub_sq_re s
    rw [hzre, hzim] at hzsq
    rw [hsre, hsim] at hssq
    have hhalf : (1 / 2 : ℝ) ^ 2 ≤ ((50 / 49) * (b - 1 / 2)) ^ 2 :=
      (sq_le_sq₀ (by norm_num) (by linarith)).2 (by linarith)
    nlinarith only [hzsq, hssq, hhalf, sq_nonneg t]
  have hnorms : 0 < ‖s‖ := norm_pos_iff.2 hs0
  change ‖Complex.Gamma s‖ ≤ (100 / 49 : ℝ) * ‖Complex.Gamma z‖
  apply (mul_le_mul_iff_of_pos_left hnorms).1
  calc
    ‖s‖ * ‖Complex.Gamma s‖ ≤
        (Real.Gamma (3 / 2 - b) / Real.Gamma (3 / 2)) * (‖z‖ * ‖Complex.Gamma z‖) := hg
    _ ≤ 2 * (((50 / 49 : ℝ) * ‖s‖) * ‖Complex.Gamma z‖) := by gcongr
    _ = _ := by ring

/-- Explicit exponential decay of the Gamma factor used in Watkins's contour. -/
theorem norm_Gamma_shifted_exp_le {b : ℝ} (hb : 99 / 100 ≤ b) (hb' : b ≤ 1) (t : ℝ) :
    ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (100 / 49 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2)) :=
  (norm_Gamma_shifted_le hb hb' t).trans
    (mul_le_mul_of_nonneg_left (norm_Gamma_half_add_mul_I_le t) (by norm_num))

/-- Watkins's explicit lower bound follows from the smoothed Dirichlet series identity,
the sign of the real-axis term, and the stated bound for the shifted integral. -/
theorem watkins_residue_lower_of_smoothed_identity {Q residue value error : ℝ} (hQ : 142 ≤ Q)
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) (ha1 : a 1 = 1)
    (hsum : Summable fun n : ℕ =>
      a n * (n : ℝ) ^ (-watkinsPoint Q) * Real.exp (-(n : ℝ) / watkinsScale Q))
    (hidentity : (∑' n : ℕ,
      a n * (n : ℝ) ^ (-watkinsPoint Q) * Real.exp (-(n : ℝ) / watkinsScale Q)) =
      residue * watkinsScale Q ^ (1 - watkinsPoint Q) * Real.Gamma (1 - watkinsPoint Q) +
        value + error)
    (hsign : value ≤ 0)
    (herror : |error| ≤ 20 * Real.sqrt Q * watkinsScale Q ^ (1 / 2 - watkinsPoint Q)) :
    (33 / 1000 : ℝ) / Real.log Q ≤ residue := by
  have hX := watkinsScale_lower hQ
  have hX0 : 0 < watkinsScale Q := by linarith
  have hδ : 0 < 1 - watkinsPoint Q := sub_pos.2 (watkinsPoint_lt_one hQ)
  have hΓ0 : 0 < Real.Gamma (1 - watkinsPoint Q) := Real.Gamma_pos_of_pos hδ
  have hlog : 0 < Real.log Q := lt_of_lt_of_le (by norm_num) (log_watkins_conductor_lower hQ)
  have hrecip : (1 : ℝ) / watkinsScale Q ≤ 1 / 1000000 :=
    (div_le_iff₀ hX0).2 (by linarith)
  have hexp : (999999 / 1000000 : ℝ) ≤ Real.exp (-1 / watkinsScale Q) := by
    have h := Real.add_one_le_exp (-1 / watkinsScale Q)
    rw [neg_div] at h
    rw [neg_div]
    linarith
  have hone := hsum.le_tsum 1 (fun n _ => by positivity [ha n, hX0])
  simp only [ha1, Nat.cast_one, Real.one_rpow, mul_one, one_mul, hidentity] at hone
  have herror' : error ≤ 1 / 100 :=
    (le_abs_self _).trans (herror.trans (watkinsScale_smoothing_error hQ))
  have hmass : (989999 / 1000000 : ℝ) ≤
      residue * watkinsScale Q ^ (1 - watkinsPoint Q) * Real.Gamma (1 - watkinsPoint Q) := by
    linarith
  have hpow0 : 0 < watkinsScale Q ^ (1 - watkinsPoint Q) :=
    Real.rpow_pos_of_pos hX0 _
  have hres0 : 0 ≤ residue := by
    by_contra! h
    have hp := mul_nonpos_of_nonpos_of_nonneg h.le hpow0.le
    have hprod := mul_nonpos_of_nonpos_of_nonneg hp hΓ0.le
    linarith
  have hR := watkinsScale_residue_factor hQ
  have hG := watkinsPoint_gamma_bound hQ
  have hmass' := hmass.trans (show
      residue * watkinsScale Q ^ (1 - watkinsPoint Q) * Real.Gamma (1 - watkinsPoint Q) ≤
        residue * (119 / 100) * (25 * Real.log Q) by gcongr)
  apply (div_le_iff₀ hlog).2
  nlinarith only [hmass']

/-- A polynomial majorant for the shape of the Watkins critical-line bound. -/
noncomputable def watkinsCriticalMajorant (t : ℝ) : ℝ :=
  6 + (21 / 10) * t ^ 2 + (1 / 6) * t ^ 4

theorem watkins_critical_shape_le_majorant (t : ℝ) :
    (25 / 4 + t ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt (9 / 4 + t ^ 2) ≤
      watkinsCriticalMajorant t := by
  have hfour : (25 / 4 : ℝ) ^ (3 / 4 : ℝ) ≤ 4 := by
    apply (sq_le_sq₀ (by positivity) (by norm_num)).1
    rw [← Real.rpow_two, ← Real.rpow_mul (by norm_num),
      show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num,
      show (25 / 4 : ℝ) = (5 / 2 : ℝ) ^ (2 : ℝ) by rw [Real.rpow_two]; norm_num,
      ← Real.rpow_mul (by norm_num), show (2 : ℝ) * (3 / 2) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hshape : (25 / 4 + t ^ 2) ^ (3 / 4 : ℝ) ≤ 4 + (12 / 25) * t ^ 2 := by
    rw [show (25 / 4 + t ^ 2) = (25 / 4) * (1 + (4 / 25) * t ^ 2) by ring,
      Real.mul_rpow (by norm_num) (by positivity)]
    calc
      _ ≤ 4 * (1 + (3 / 4 : ℝ) * ((4 / 25) * t ^ 2)) := by
        gcongr
        exact rpow_one_add_le_one_add_mul_self (by nlinarith only [sq_nonneg t])
          (by norm_num) (by norm_num)
      _ = _ := by ring
  have hsqrt : Real.sqrt (9 / 4 + t ^ 2) ≤ 3 / 2 + (1 / 3) * t ^ 2 := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith only [sq_nonneg (t ^ 2)]
  calc
    _ ≤ (4 + (12 / 25) * t ^ 2) * (3 / 2 + (1 / 3) * t ^ 2) := by gcongr
    _ ≤ _ := by unfold watkinsCriticalMajorant; nlinarith only [sq_nonneg t, sq_nonneg (t ^ 2)]

private theorem watkins_pow_exp_integrable (n : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-((3 / 2 : ℝ) * t))) (Set.Ioi 0) := by
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (n : ℝ)) (b := 3 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : -1 < (n : ℝ)) (by norm_num) (by norm_num))

private theorem watkins_pow_exp_integral (n : ℕ) :
    (∫ t : ℝ in Set.Ioi 0, t ^ n * Real.exp (-((3 / 2 : ℝ) * t))) =
      (2 / 3 : ℝ) ^ (n + 1) * n.factorial := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := (n : ℝ) + 1) (r := 3 / 2) (by positivity) (by norm_num)
  rw [add_sub_cancel_right, show (1 / (3 / 2 : ℝ)) = 2 / 3 by norm_num, ← Nat.cast_succ,
    Real.rpow_natCast] at h
  simpa only [Real.rpow_natCast, Nat.cast_succ, Real.Gamma_nat_eq_factorial] using h

private theorem watkins_poly_exp_integral_and_integrable :
    let f := fun t : ℝ => watkinsCriticalMajorant t * Real.exp (-((3 / 2 : ℝ) * t))
    IntegrableOn f (Set.Ioi 0) ∧ (∫ t in Set.Ioi 0, f t) ≤ 31 / (26 / 5 : ℝ) := by
  dsimp
  let f (n : ℕ) (t : ℝ) := t ^ n * Real.exp (-((3 / 2 : ℝ) * t))
  have h₀ : IntegrableOn (f 0) (Set.Ioi 0) := watkins_pow_exp_integrable 0
  have h₂ : IntegrableOn (f 2) (Set.Ioi 0) := watkins_pow_exp_integrable 2
  have h₄ : IntegrableOn (f 4) (Set.Ioi 0) := watkins_pow_exp_integrable 4
  have hpoly : (fun t : ℝ => watkinsCriticalMajorant t * Real.exp (-((3 / 2 : ℝ) * t))) =
      (fun t : ℝ => 6 * f 0 t + (21 / 10) * f 2 t + (1 / 6) * f 4 t) := by
    funext t
    unfold watkinsCriticalMajorant f
    ring
  rw [hpoly]
  refine ⟨((h₀.const_mul 6).add (h₂.const_mul (21 / 10))).add (h₄.const_mul (1 / 6)), ?_⟩
  have ha := integral_add ((h₀.const_mul 6).add (h₂.const_mul (21 / 10))) (h₄.const_mul (1 / 6))
  have hb := integral_add (h₀.const_mul 6) (h₂.const_mul (21 / 10))
  simp only [Pi.add_apply] at ha
  rw [ha, hb]
  simp only [integral_const_mul, f, watkins_pow_exp_integral]
  norm_num [Nat.factorial]

private theorem watkins_shifted_Gamma_elementary_bound {b t : ℝ}
    (hb : 99 / 100 ≤ b) (hb' : b ≤ 1) (ht : 0 ≤ t) :
    ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (26 / 5 : ℝ) * Real.exp (-((3 / 2 : ℝ) * t)) := by
  have hs : Real.sqrt (2 * Real.pi) ≤ 637 / 250 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    nlinarith only [Real.pi_lt_d2]
  have hexp : Real.exp (-(Real.pi * |t|) / 2) ≤ Real.exp (-((3 / 2 : ℝ) * t)) := by
    rw [abs_of_nonneg ht, Real.exp_le_exp]
    nlinarith only [mul_nonneg (sub_nonneg.2 Real.pi_gt_three.le) ht]
  calc
    ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        (100 / 49 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2)) :=
      norm_Gamma_shifted_exp_le hb hb' t
    _ ≤ (100 / 49 : ℝ) * ((637 / 250 : ℝ) * Real.exp (-((3 / 2 : ℝ) * t))) := by gcongr
    _ = _ := by ring

/-- The shifted integral in Watkins's smoothing argument is bounded by the
original constant 20 using a polynomial majorant on the central line. -/
theorem watkins_contour_error_of_critical_majorant {Q X b error : ℝ}
    (hX : 0 < X) (hb : 99 / 100 ≤ b) (hb' : b ≤ 1)
    {F : ℝ → ℂ} (hFContinuous : Continuous F)
    (hF : ∀ t ≥ 0, ‖F t‖ ≤ (19 / 10 : ℝ) * Real.sqrt Q * watkinsCriticalMajorant t)
    (herror : |error| ≤ (1 / Real.pi) *
      ∫ t : ℝ in Set.Ioi 0, ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        X ^ (1 / 2 - b) * ‖F t‖) :
    |error| ≤ 20 * Real.sqrt Q * X ^ (1 / 2 - b) := by
  let c := (26 / 5 : ℝ) * (19 / 10) * Real.sqrt Q * X ^ (1 / 2 - b)
  have hc : 0 ≤ c := by positivity
  let G (t : ℝ) : ℂ := Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  have hG : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro t
    refine (Complex.differentiableAt_Gamma _ ?_).continuousAt.comp ?_
    · intro m hm
      have hre := congrArg Complex.re hm
      simp at hre
      cases m with
      | zero => simp at hre; linarith
      | succ m =>
        simp only [Nat.cast_succ] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    · fun_prop
  have hm (t : ℝ) (ht : t ∈ Set.Ioi 0) :
      ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        X ^ (1 / 2 - b) * ‖F t‖ ≤
          c * (watkinsCriticalMajorant t * Real.exp (-((3 / 2 : ℝ) * t))) := by
    have ht' : 0 ≤ t := ht.le
    calc
      _ ≤ ((26 / 5 : ℝ) * Real.exp (-((3 / 2 : ℝ) * t))) * X ^ (1 / 2 - b) *
          ((19 / 10 : ℝ) * Real.sqrt Q * watkinsCriticalMajorant t) := by
        gcongr
        · exact watkins_shifted_Gamma_elementary_bound hb hb' ht'
        · exact hF t ht'
      _ = _ := by dsimp [c]; ring
  have hmajorant := watkins_poly_exp_integral_and_integrable.1.const_mul c
  have hkernel : Continuous fun t : ℝ => ‖G t‖ * X ^ (1 / 2 - b) * ‖F t‖ :=
    (hG.norm.mul continuous_const).mul hFContinuous.norm
  have hint : IntegrableOn (fun t : ℝ => ‖G t‖ * X ^ (1 / 2 - b) * ‖F t‖) (Set.Ioi 0) := by
    refine hmajorant.mono' hkernel.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    exact hm t ht
  have hi := setIntegral_mono_on hint hmajorant measurableSet_Ioi hm
  rw [integral_const_mul] at hi
  calc
    |error| ≤ (1 / Real.pi) *
        (c * ∫ t : ℝ in Set.Ioi 0, watkinsCriticalMajorant t * Real.exp (-((3 / 2 : ℝ) * t))) :=
      herror.trans (mul_le_mul_of_nonneg_left hi (by positivity))
    _ ≤ (1 / Real.pi) * (c * (31 / (26 / 5 : ℝ))) := by
      gcongr
      exact watkins_poly_exp_integral_and_integrable.2
    _ ≤ (1 / 3 : ℝ) * (c * (31 / (26 / 5 : ℝ))) := by
      gcongr
      exact Real.pi_gt_three.le
    _ ≤ 20 * Real.sqrt Q * X ^ (1 / 2 - b) := by
      dsimp [c]
      have hnonneg : 0 ≤ Real.sqrt Q * X ^ (1 / 2 - b) := by positivity
      linarith only [hnonneg]

/-- The integral test, keeping the terms at 1 and 2, gives a sufficient
explicit bound for the zeta value in the contour estimate. -/
theorem watkins_norm_zeta_three_halves : ‖riemannZeta (3 / 2 : ℂ)‖ ≤ 14 / 5 := by
  let f (t : ℝ) := t ^ (-(3 / 2) : ℝ)
  have hζ :
      riemannZeta (3 / 2 : ℂ) = ((∑' n : ℕ, f n : ℝ) : ℂ) := by
    have hre : 1 < (3 / 2 : ℂ).re := by norm_num [Complex.div_re]
    rw [zeta_eq_tsum_one_div_nat_cpow hre, Complex.ofReal_tsum]
    congr 1
    funext n
    simp only [f, Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast,
      Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cpow_neg, one_div]
  have hf : Summable fun n : ℕ => f n := Real.summable_nat_rpow.2 (by norm_num)
  have ha : AntitoneOn f (Set.Ici (2 : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_two.trans_le hx) hxy (by norm_num)
  have hi : IntegrableOn f (Set.Ioi (2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  have htail := AntitoneOn.tsum_comp_add_le_integral 2 (by exact_mod_cast ha)
    (by exact_mod_cast hi) (fun t ht =>
      Real.rpow_nonneg (lt_trans (by norm_num : (0 : ℝ) < (2 : ℕ)) ht).le _)
  have hroot : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hroot0 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have htwo : f 2 = Real.sqrt 2 / 4 := by
    unfold f
    rw [Real.rpow_neg (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
      Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
    field_simp
    nlinarith only [hroot]
  have hintegral : (∫ t : ℝ in Set.Ioi (2 : ℝ), f t) = Real.sqrt 2 := by
    unfold f
    rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num),
      show (-(3 / 2) + 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    field_simp
    nlinarith only [hroot]
  have hle : Real.sqrt 2 ≤ 36 / 25 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  have hsum0 : 0 ≤ ∑' n : ℕ, f n := tsum_nonneg (fun _ => by positivity)
  rw [hζ, Complex.norm_of_nonneg hsum0, ← hf.sum_add_tsum_nat_add 3]
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, zero_add]
  rw [htwo]
  norm_num only [Nat.cast_ofNat] at htail
  rw [hintegral] at htail
  change (∑' n : ℕ, f (n + 3 : ℕ)) ≤ _ at htail
  linarith only [htail, hle]

/-- The critical-line bound used by Watkins yields the contour-error estimate
with an elementary analytic majorant for the half-line integral. -/
theorem watkins_contour_error_of_critical_line {Q X b error : ℝ}
    (hX : 0 < X) (hb : 99 / 100 ≤ b) (hb' : b ≤ 1)
    {F : ℝ → ℂ} (hFContinuous : Continuous F)
    (hF : ∀ t ≥ 0, ‖F t‖ ≤ ‖riemannZeta (3 / 2 : ℂ)‖ ^ 4 / (4 * Real.pi ^ 2) *
      Real.sqrt Q * ((25 / 4 + t ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt (9 / 4 + t ^ 2)))
    (herror : |error| ≤ (1 / Real.pi) *
      ∫ t : ℝ in Set.Ioi 0, ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        X ^ (1 / 2 - b) * ‖F t‖) :
    |error| ≤ 20 * Real.sqrt Q * X ^ (1 / 2 - b) := by
  refine watkins_contour_error_of_critical_majorant hX hb hb' hFContinuous
    (fun t ht => (hF t ht).trans ?_) herror
  have hζ : ‖riemannZeta (3 / 2 : ℂ)‖ ^ 4 / (4 * Real.pi ^ 2) ≤ 19 / 10 := by
    calc
      _ ≤ (14 / 5 : ℝ) ^ 4 / (4 * (3 : ℝ) ^ 2) := by
        gcongr
        · exact watkins_norm_zeta_three_halves
        · exact Real.pi_gt_three.le
      _ ≤ _ := by norm_num
  gcongr
  exact watkins_critical_shape_le_majorant t

/-- Analytic inputs for Watkins's contour argument at a specified conductor
and residue. The regularized function supplies the real-axis information. -/
structure WatkinsSmoothingData (Q residue : ℝ) where
  coefficient : ℕ → ℝ
  coefficient_nonneg : ∀ n, 0 ≤ coefficient n
  coefficient_one : coefficient 1 = 1
  value : ℂ → ℂ
  regularized : ℝ → ℝ
  regularized_continuous : ContinuousOn regularized (Set.Icc (watkinsPoint Q) 1)
  regularization_eq : ∀ x ∈ Set.Ico (watkinsPoint Q) 1,
    regularized x = (x - 1) * (value (x : ℂ)).re
  real_axis_real : ∀ x ∈ Set.Ico (watkinsPoint Q) 1, (value (x : ℂ)).im = 0
  real_zero_free : ∀ x ∈ Set.Ico (watkinsPoint Q) 1, value (x : ℂ) ≠ 0
  regularized_one : regularized 1 = residue
  contourError : ℝ
  smoothed_summable : Summable fun n : ℕ =>
    coefficient n * (n : ℝ) ^ (-watkinsPoint Q) * Real.exp (-(n : ℝ) / watkinsScale Q)
  smoothed_contour_identity :
    (∑' n : ℕ, coefficient n * (n : ℝ) ^ (-watkinsPoint Q) *
      Real.exp (-(n : ℝ) / watkinsScale Q)) =
      residue * watkinsScale Q ^ (1 - watkinsPoint Q) * Real.Gamma (1 - watkinsPoint Q) +
        (value (watkinsPoint Q : ℂ)).re + contourError
  critical_line_continuous : Continuous fun t : ℝ => value (1 / 2 + (t : ℂ) * Complex.I)
  critical_line_bound : ∀ (t : ℝ), 0 ≤ t →
    ‖value (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ ‖riemannZeta (3 / 2 : ℂ)‖ ^ 4 / (4 * Real.pi ^ 2) *
      Real.sqrt Q * ((25 / 4 + t ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt (9 / 4 + t ^ 2))
  contour_error_le_integral : |contourError| ≤ (1 / Real.pi) *
    ∫ t : ℝ in Set.Ioi 0,
      ‖Complex.Gamma (((1 / 2 - watkinsPoint Q : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
        watkinsScale Q ^ (1 / 2 - watkinsPoint Q) * ‖value (1 / 2 + (t : ℂ) * Complex.I)‖

/-- The explicit residue bound for each curve whose smoothing data are supplied. -/
theorem watkinsBound_of_smoothingData {ι : Type*} {adjConductor : ι → ℕ} {adjValue : ι → ℝ}
    (hpos : ∀ E, 0 < adjValue E)
    (D : ∀ E, 142 ≤ adjConductor E → WatkinsSmoothingData (adjConductor E : ℝ) (adjValue E)) :
    ∀ E, 142 ≤ adjConductor E →
      (33 / 1000 : ℝ) / Real.log (adjConductor E : ℝ) ≤ adjValue E := by
  intro E hE
  have hQ : (142 : ℝ) ≤ (adjConductor E : ℝ) := by exact_mod_cast hE
  let d := D E hE
  have hend : 0 < d.regularized 1 := d.regularized_one.symm ▸ hpos E
  have hreal_zero : ∀ x ∈ Set.Ico (watkinsPoint (adjConductor E : ℝ)) 1,
      (d.value (x : ℂ)).re ≠ 0 := by
    intro x hx hzero
    exact d.real_zero_free x hx (Complex.ext hzero (d.real_axis_real x hx))
  have hsign := watkinsPoint_value_neg_of_zero_free hQ d.regularized_continuous
    d.regularization_eq hreal_zero hend
  have hX : 0 < watkinsScale (adjConductor E : ℝ) :=
    lt_of_lt_of_le (by norm_num) (watkinsScale_lower hQ)
  have herror := watkins_contour_error_of_critical_line hX (watkinsPoint_lower hQ)
    (watkinsPoint_lt_one hQ).le d.critical_line_continuous d.critical_line_bound
    d.contour_error_le_integral
  exact watkins_residue_lower_of_smoothed_identity hQ d.coefficient_nonneg d.coefficient_one
    d.smoothed_summable d.smoothed_contour_identity hsign.le herror

/-- Construct the residue-estimate data using the smoothed contour argument. -/
def SymmetricSquareLocalData.ofWatkinsSmoothingData {ι : Type*} {N : ι → ℕ} {κ : ι → ℝ}
    (adjConductor : ι → ℕ) (adjValue : ι → ℝ) (inverseRoots : ι → ℕ → List ℂ)
    (hConductor : ∀ E, adjConductor E ≤ N E ^ (2 : ℕ))
    (hValue : ∀ E, 0 < adjValue E)
    (hWatkins : ∀ E, 142 ≤ adjConductor E →
      WatkinsSmoothingData (adjConductor E : ℝ) (adjValue E))
    (hDegree : ∀ E p, p ∈ (2 * N E).primeFactors → (inverseRoots E p).length ≤ 3)
    (hUnit : ∀ E p, p ∈ (2 * N E).primeFactors → ∀ z ∈ inverseRoots E p, ‖z‖ ≤ 1)
    (hResidue : ∀ E, κ E = adjValue E *
      ∏ p ∈ (2 * N E).primeFactors, (1 - (p : ℝ)⁻¹) * adjointInverseFactor p (inverseRoots E p)) :
    SymmetricSquareLocalData N κ where
  adjConductor := adjConductor
  adjValue := adjValue
  inverseRoots := inverseRoots
  adjConductor_le := hConductor
  adjValue_pos := hValue
  watkinsBound := ⟨33 / 1000, by norm_num, watkinsBound_of_smoothingData hValue hWatkins⟩
  local_degree := hDegree
  local_unit := hUnit
  residue_eq := hResidue

end AbcLFunctions
