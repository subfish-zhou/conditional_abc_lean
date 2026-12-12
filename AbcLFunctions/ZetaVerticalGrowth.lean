import AbcLFunctions.GammaRatio
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

open Complex Filter MeasureTheory Set
open scoped Topology BigOperators Interval

namespace AbcLFunctions

noncomputable section

/-- The error between the left endpoint and integral on a unit interval,
already multiplied by the factor clearing the zeta pole. -/
private def zetaIntervalError (n : ℕ) (s : ℂ) : ℂ :=
  let x : ℝ := (n : ℝ) + 1
  (s - 1) * (x : ℂ) ^ (-s) + ((x + 1 : ℝ) : ℂ) ^ (1 - s) - (x : ℂ) ^ (1 - s)

private theorem zetaIntervalError_entire (n : ℕ) : Differentiable ℂ (zetaIntervalError n) := by
  have hx : 0 < (n : ℝ) + 1 := by positivity
  have hX : 0 < (n : ℝ) + 1 + 1 := by positivity
  have hd : Differentiable ℂ (fun s : ℂ => 1 - s) :=
    (differentiable_const (1 : ℂ)).sub differentiable_id
  exact (((differentiable_id.sub_const _).mul
    (differentiable_neg.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))).add
    (hd.const_cpow (Or.inl (ofReal_ne_zero.mpr hX.ne')))).sub
    (hd.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne')))

private theorem zetaIntervalError_norm_le (n : ℕ) {s : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hs : δ ≤ s.re) :
    ‖zetaIntervalError n s‖ ≤ ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-(1 + δ)) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 1 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs0 : s ≠ 0 := fun h => by subst s; simp at hs; linarith
  by_cases hs1 : s = 1
  · simp [zetaIntervalError, hs1]
  have hU : (0 : ℝ) ∉ [[x, x + 1]] := by
    rw [uIcc_of_le (show x ≤ x + 1 by linarith)]
    exact fun h => hx0.not_ge h.1
  let f : ℝ → ℂ := fun y => (y : ℂ) ^ (-s)
  have hInt : IntervalIntegrable f volume x (x + 1) := intervalIntegral.intervalIntegrable_cpow (Or.inr hU)
  have hExpr : zetaIntervalError n s = (s - 1) * (∫ y in x..(x + 1), f x - f y) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hInt, intervalIntegral.integral_const]
    simp only [f]
    rw [integral_cpow (Or.inr ⟨by intro h; apply hs1; linear_combination -h, hU⟩)]
    rw [show -s + 1 = 1 - s by ring, show x + 1 - x = 1 by ring, one_smul]
    unfold zetaIntervalError
    change (s - 1) * (x : ℂ) ^ (-s) + _ - _ = _
    have hz : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1)
    field_simp
    ring
  have hd (y : ℝ) (hy : y ∈ Icc x (x + 1)) :
      HasDerivWithinAt f ((-s) * (y : ℂ) ^ (-s - 1)) (Icc x (x + 1)) y :=
    (hasDerivAt_ofReal_cpow_const (ne_of_gt (hx0.trans_le hy.1)) (neg_ne_zero.mpr hs0)).hasDerivWithinAt
  have hnorm (y : ℝ) (hy : y ∈ Ico x (x + 1)) :
      ‖(-s) * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-(1 + δ)) := by
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos (hx0.trans_le hy.1), sub_re, neg_re, one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Real.rpow_le_rpow_of_exponent_le (hx.trans hy.1) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hx0 hy.1 (by linarith))
  have hIntBound : ‖∫ y in x..(x + 1), f x - f y‖ ≤ ‖s‖ * x ^ (-(1 + δ)) := by
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := x) (b := x + 1) (f := fun y => f x - f y)
      (C := ‖s‖ * x ^ (-(1 + δ))) (by
        intro y hy
        have hy' : y ∈ Icc x (x + 1) := by
          rw [uIoc_of_le (show x ≤ x + 1 by linarith)] at hy
          exact Ioc_subset_Icc_self hy
        rw [norm_sub_rev]
        exact (norm_image_sub_le_of_norm_deriv_le_segment' hd hnorm y hy').trans
          (mul_le_of_le_one_right (by positivity) (by linarith [hy'.2])))
    rwa [show x + 1 - x = 1 by ring, abs_one, mul_one] at hbound
  rw [hExpr, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hIntBound (norm_nonneg _)

private theorem zetaError_majorant_summable (C δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => C * ((n : ℝ) + 1) ^ (-(1 + δ))) := by
  have h := ((Real.summable_one_div_nat_rpow (p := 1 + δ)).mpr (by linarith)).mul_left C
  refine ((summable_nat_add_iff 1).2 h).congr (fun n => ?_)
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]

private theorem zetaError_tsum_differentiableOn :
    DifferentiableOn ℂ (fun s => ∑' n, zetaIntervalError n s) {z | 0 < z.re} := by
  intro s hs
  let δ := s.re / 2
  let T := ‖s‖ + 1
  let U : Set ℂ := {z | δ < z.re ∧ ‖z‖ < T}
  have hδ : 0 < δ := half_pos hs
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨half_lt_self hs, by dsimp [T]; linarith⟩
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableOn.differentiableAt _ (hU.mem_nhds hsU)
  refine Complex.differentiableOn_tsum_of_summable_norm (zetaError_majorant_summable ((T + 1) * T) δ hδ)
    (fun n => (zetaIntervalError_entire n).differentiableOn) hU ?_
  intro n z hz
  have hnorm : ‖z - 1‖ ≤ T + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add_left hz.2.le _)
  exact (zetaIntervalError_norm_le n hδ hz.1.le).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hnorm hz.2.le (norm_nonneg _) (by dsimp [T]; positivity)) (by positivity))

private theorem zetaError_hasSum_right {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n => zetaIntervalError n s) ((s - 1) * riemannZeta s - 1) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hsum : Summable (fun n => zetaIntervalError n s) := Summable.of_norm_bounded
    (zetaError_majorant_summable (‖s - 1‖ * ‖s‖) s.re hs0)
    (fun n => zetaIntervalError_norm_le n hs0 le_rfl)
  have hdir : HasSum (fun n : ℕ => (s - 1) * ((n : ℂ) + 1) ^ (-s)) ((s - 1) * riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsummable := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hs)
    have h := hsummable.hasSum.mul_left (s - 1)
    simpa [cpow_neg, one_div, Nat.cast_add] using h
  let g : ℕ → ℂ := fun n => ((((n : ℝ) + 1 : ℝ)) : ℂ) ^ (1 - s)
  have hg : Tendsto g atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
    have hpow := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp htop
    refine hpow.congr' (Eventually.of_forall fun n => ?_)
    change ((n : ℝ) + 1) ^ (-(s.re - 1)) = ‖(((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)‖
    rw [norm_cpow_eq_rpow_re_of_pos (show 0 < (n : ℝ) + 1 by positivity), sub_re, one_re, neg_sub]
  have htel (N : ℕ) : ∑ n ∈ Finset.range N, zetaIntervalError n s =
      (∑ n ∈ Finset.range N, (s - 1) * ((n : ℂ) + 1) ^ (-s)) + g N - 1 := by
    induction N with
    | zero => simp [g]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      simp only [zetaIntervalError, g, Nat.cast_succ, ofReal_add, ofReal_natCast, ofReal_one]
      ring
  have hlim := (hdir.tendsto_sum_nat.add hg).sub (tendsto_const_nhds (x := (1 : ℂ)))
  have hlim' : Tendsto (fun N => ∑ n ∈ Finset.range N, zetaIntervalError n s) atTop
      (𝓝 ((s - 1) * riemannZeta s - 1)) := by
    simpa only [← htel, add_zero] using hlim
  exact tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat hlim' ▸ hsum.hasSum

private theorem zeta_regularized_eq_interval_errors {s : ℂ} (hs : 0 < s.re) :
    riemannZeta₁ s = 1 + ∑' n, zetaIntervalError n s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUC : Convex ℝ U := (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have h₁ := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hU
  have h₂ := ((differentiableOn_const (c := (1 : ℂ))).add zetaError_tsum_differentiableOn).analyticOnNhd hU
  have h₂in : (2 : ℂ) ∈ U := by norm_num [U]
  refine h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hUC.isPreconnected h₂in ?_ hs
  have hnear : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  filter_upwards [hnear] with z hz
  have hz1 : z ≠ 1 := fun h => by subst z; norm_num at hz
  have heq := riemannZeta_eq_inv_sub_mul hz1
  have hz10 := sub_ne_zero.mpr hz1
  change riemannZeta₁ z = 1 + ∑' n, zetaIntervalError n z
  rw [(zetaError_hasSum_right hz).tsum_eq, heq]
  field_simp
  ring

/-- Distance to the residue at one, with the factor vanishing at the pole retained. -/
theorem norm_riemannZeta₁_sub_one_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) :
    ‖riemannZeta₁ s - 1‖ ≤ ‖s - 1‖ * ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + δ)) := by
  let M (n : ℕ) := ‖s - 1‖ * ‖s‖ * ((n : ℝ) + 1) ^ (-(1 + δ))
  have hM : Summable M := zetaError_majorant_summable _ _ hδ
  have hwise (n : ℕ) : ‖zetaIntervalError n s‖ ≤ M n := zetaIntervalError_norm_le n hδ hs
  have hsum := Summable.of_norm_bounded hM hwise
  rw [zeta_regularized_eq_interval_errors (hδ.trans_le hs), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm hsum.norm).trans ((hsum.norm.tsum_le_tsum hwise hM).trans_eq
    (by simp only [M, tsum_mul_left]))

/-- The pole-cleared zeta function is polynomial throughout each right
half-plane strictly inside `Re s > 0`, by unit-interval quadrature. -/
theorem norm_riemannZeta₁_le_right_halfplane {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, δ ≤ s.re → ‖riemannZeta₁ s‖ ≤ C * (1 + ‖s‖) ^ (2 : ℕ) := by
  let P := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + δ))
  have hP : 0 ≤ P := by positivity
  refine ⟨1 + P, by positivity, fun s hs => ?_⟩
  rw [zeta_regularized_eq_interval_errors (hδ.trans_le hs)]
  have hnorm : ‖s - 1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s (1 : ℂ)
  have h : ‖s - 1‖ * ‖s‖ ≤ (1 + ‖s‖) ^ (2 : ℕ) := by
    rw [pow_two]
    exact mul_le_mul hnorm (le_add_of_nonneg_left zero_le_one) (norm_nonneg _) (by positivity)
  let M : ℕ → ℝ := fun n => (1 + ‖s‖) ^ (2 : ℕ) * ((n : ℝ) + 1) ^ (-(1 + δ))
  have hM : Summable M := zetaError_majorant_summable _ _ hδ
  have hwise (n : ℕ) : ‖zetaIntervalError n s‖ ≤ M n := (zetaIntervalError_norm_le n hδ hs).trans
    (mul_le_mul_of_nonneg_right h (by positivity))
  have hsum := Summable.of_norm_bounded hM hwise
  calc
    _ ≤ 1 + ∑' n, ‖zetaIntervalError n s‖ := by
      simpa only [norm_one] using (norm_add_le (1 : ℂ) _).trans
        (add_le_add_right (norm_tsum_le_tsum_norm hsum.norm) ‖(1 : ℂ)‖)
    _ ≤ 1 + ∑' n, M n := add_le_add_right (hsum.norm.tsum_le_tsum hwise hM) _
    _ = 1 + (1 + ‖s‖) ^ (2 : ℕ) * P := by simp only [M, tsum_mul_left, P]
    _ ≤ _ := by nlinarith [norm_nonneg s]

/-- The actual pole-cleared Riemann zeta function has polynomial growth on
each bounded vertical strip. The left half uses the completed functional
equation and the opposite-height Gamma ratio. -/
theorem norm_riemannZeta₁_le_verticalStrip (A : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, |s.re| ≤ A →
      ‖riemannZeta₁ s‖ ≤ C * (1 + ‖s‖) ^ k := by
  obtain ⟨C, hC, hRight⟩ := norm_riemannZeta₁_le_right_halfplane (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨G, hG, k, hGamma⟩ := gammaReal_ratio_bound_on_opposite_height
    (A := 1 + A) (B := A) (show (0 : ℝ) < 1 / 2 by norm_num)
  let K := Metric.closedBall (0 : ℂ) (A + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨J, hJ⟩ := hK.bddAbove_image differentiable_riemannZeta₁.continuous.norm.continuousOn
  let D := C + max 0 J + 4 * C * G
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbase (s : ℂ) : 1 ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨D, hD, k + 3, fun s hs => ?_⟩
  by_cases hright : (1 / 2 : ℝ) ≤ s.re
  · have hCD : C ≤ D :=
      (le_add_of_nonneg_right (le_max_left (0 : ℝ) J)).trans (le_add_of_nonneg_right (by positivity))
    exact (hRight _ hright).trans (mul_le_mul hCD
      (pow_le_pow_right₀ (hbase s) (by omega)) (by positivity) hD)
  by_cases hheight : (1 : ℝ) ≤ |s.im|
  · let w := 1 - s
    have hw : 1 / 2 ≤ w.re := by dsimp [w]; linarith
    have hwA : w.re ≤ 1 + A := by dsimp [w]; linarith [(abs_le.mp hs).1]
    have hOpp : w.im = -s.im := by simp [w]
    have hsNorm : 1 ≤ ‖s‖ := hheight.trans (abs_im_le_norm _)
    have hs0 := norm_pos_iff.mp (zero_lt_one.trans_le hsNorm)
    have hs1 : s ≠ 1 := fun h => by rw [h, one_re] at hright; norm_num at hright
    have hw0 : w ≠ 0 := fun h => by rw [h, zero_re] at hw; norm_num at hw
    have hw1 : w ≠ 1 := fun h => by have h' : 1 - s = 1 := h; apply hs0; linear_combination -h'
    have hg₀ : Gammaℝ w ≠ 0 := Gammaℝ_ne_zero_of_re_pos (lt_of_lt_of_le (by norm_num) hw)
    have hZ : riemannZeta s = Gammaℝ w / Gammaℝ s * riemannZeta w := by
      have hc : completedRiemannZeta w = riemannZeta w * Gammaℝ w := by
        rw [riemannZeta_def_of_ne_zero hw0, div_mul_cancel₀ _ hg₀]
      rw [riemannZeta_def_of_ne_zero hs0, ← completedRiemannZeta_one_sub s]
      change completedRiemannZeta w / Gammaℝ s = _
      rw [hc]
      simp only [div_eq_mul_inv]
      ring
    have hNormZ : ‖riemannZeta w‖ ≤ 4 * C * (1 + ‖s‖) ^ (2 : ℕ) := by
      rw [riemannZeta_eq_inv_sub_mul hw1, norm_mul, norm_inv]
      have hwNorm₁ : 1 ≤ ‖w - 1‖ := by
        have hw' : w - 1 = -s := by dsimp [w]; ring
        simpa only [hw', norm_neg] using hsNorm
      have hsize : 1 + ‖w‖ ≤ 2 * (1 + ‖s‖) := by
        have hn : ‖w‖ ≤ 1 + ‖s‖ := by simpa [w] using norm_sub_le (1 : ℂ) s
        linarith [norm_nonneg s]
      calc
        _ ≤ ‖riemannZeta₁ w‖ := mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hwNorm₁)
        _ ≤ C * (1 + ‖w‖) ^ (2 : ℕ) := hRight _ hw
        _ ≤ C * (2 * (1 + ‖s‖)) ^ (2 : ℕ) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize _) hC
        _ = _ := by ring
    have hcleared : riemannZeta₁ s = (s - 1) * riemannZeta s := by
      rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
    have hfactor : ‖s - 1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s (1 : ℂ)
    rw [hcleared, hZ, norm_mul, norm_mul]
    calc
      _ ≤ (1 + ‖s‖) * (G * (1 + ‖s‖) ^ k * (4 * C * (1 + ‖s‖) ^ (2 : ℕ))) :=
        mul_le_mul hfactor (mul_le_mul (hGamma w s hw hwA hs hOpp) hNormZ (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = 4 * C * G * (1 + ‖s‖) ^ (k + 3) := by
        rw [show k + 3 = k + 2 + 1 by omega, pow_add, pow_succ]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (add_nonneg hC (le_max_left (0 : ℝ) J))) (by positivity)
  have hsK : s ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_abs_re_add_abs_im s).trans (by linarith)
  have hsmall : ‖riemannZeta₁ s‖ ≤ D := (hJ ⟨s, hsK, rfl⟩).trans (by
    dsimp [D]
    linarith [le_max_right (0 : ℝ) J, mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC) hG])
  exact hsmall.trans (le_mul_of_one_le_right hD (one_le_pow₀ (hbase s)))

end

end AbcLFunctions
