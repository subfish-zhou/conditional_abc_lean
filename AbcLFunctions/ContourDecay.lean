import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-! Entirety and rapid decay in a closed vertical strip for a compactly supported Mellin kernel. -/

open Asymptotics Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace AbcLFunctions

private theorem mellin_eq_interval_of_supported {f : ℝ → ℂ}
    (hf : Function.support f ⊆ Icc (1 : ℝ) 2) (w : ℂ) :
    mellin f w = ∫ x in (1 / 2 : ℝ)..3, (x : ℂ) ^ (w - 1) * f x := by
  unfold mellin
  rw [intervalIntegral.integral_of_le (by norm_num)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  · intro x hx
    change 0 < x
    have hx' : (1 / 2 : ℝ) < x := hx.1
    linarith
  · intro x hx
    have hx' : x ∉ Icc (1 : ℝ) 2 := fun h => hx.2 ⟨by have := h.1; linarith, by have := h.2; linarith⟩
    have hzero : f x = 0 := Function.notMem_support.mp (fun hm => hx' (hf hm))
    simp [hzero]

/-- The Mellin transform of a continuous function supported in the closed interval [1,2] is entire. -/
theorem mellin_differentiable_of_supported {f : ℝ → ℂ} (hc : Continuous f)
    (hf : Function.support f ⊆ Icc (1 : ℝ) 2) : Differentiable ℂ (mellin f) := by
  intro w
  apply mellin_differentiableAt_of_isBigO_rpow (a := w.re + 1) (b := w.re - 1)
      (hc.locallyIntegrable.locallyIntegrableOn (Ioi 0))
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [eventually_ge_atTop (3 : ℝ)] with x hx
    have hz : f x = 0 := Function.notMem_support.mp fun hx' => by
      have := (hf hx').2
      linarith
    simp [hz]
  · linarith
  · refine IsBigO.of_bound 0 ?_
    have h : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < 1 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h] with x hx
    have hz : f x = 0 := Function.notMem_support.mp fun hx' => by
      have := (hf hx').1
      linarith
    simp [hz]
  · linarith

/-- The Mellin normalization at the real point 1. -/
theorem mellin_ofReal_one (h : ℝ → ℝ) :
    mellin (fun x => (h x : ℂ)) 1 = ((∫ x in Ioi (0 : ℝ), h x) : ℂ) := by
  simp only [mellin, sub_self, Complex.cpow_zero, one_smul, integral_complex_ofReal]

private noncomputable def mellinEuler (f : ℝ → ℂ) (x : ℝ) : ℂ := (x : ℂ) * deriv f x

private theorem mellinEuler_support {f : ℝ → ℂ} (h : Function.support f ⊆ Icc (1 : ℝ) 2) :
    Function.support (mellinEuler f) ⊆ Icc (1 : ℝ) 2 := by
  intro x hx
  have hderiv : x ∈ Function.support (deriv f) := by
    intro hd
    exact hx (by simp [mellinEuler, hd])
  exact closure_minimal h isClosed_Icc (support_deriv_subset hderiv)

private theorem mellinEuler_smooth {f : ℝ → ℂ} (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mellinEuler f) := by
  have hd := (contDiff_infty_iff_deriv.mp h).2
  change ContDiff ℝ ∞ (fun x : ℝ => Complex.ofRealCLM x * deriv f x)
  exact Complex.ofRealCLM.contDiff.mul hd

private theorem mellin_mellinEuler {f : ℝ → ℂ} (hc : ContDiff ℝ ∞ f)
    (hf : Function.support f ⊆ Icc (1 : ℝ) 2) {w : ℂ} (hw : w ≠ 0) :
    mellin (mellinEuler f) w = -w * mellin f w := by
  rw [mellin_eq_interval_of_supported (mellinEuler_support hf), mellin_eq_interval_of_supported hf]
  let u : ℝ → ℂ := fun x => (x : ℂ) ^ w
  let du : ℝ → ℂ := fun x => w * (x : ℂ) ^ (w - 1)
  have hpos : ∀ x ∈ uIcc (1 / 2 : ℝ) 3, 0 < x := by
    intro x hx
    rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3)] at hx
    have := hx.1
    linarith
  have hu x (hx : x ∈ uIcc (1 / 2 : ℝ) 3) : HasDerivAt u (du x) x :=
    hasDerivAt_ofReal_cpow_const (hpos x hx).ne' hw
  have hd (x : ℝ) : HasDerivAt f (deriv f x) x := (hc.differentiable (by simp) x).hasDerivAt
  have hdu : IntervalIntegrable du volume (1 / 2) 3 := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    by_cases hz : w - 1 = 0
    · simp only [du, hz, Complex.cpow_zero, mul_one]
      exact continuousWithinAt_const
    · exact ((hasDerivAt_ofReal_cpow_const (hpos x hx).ne' hz).continuousAt.const_mul
        w).continuousWithinAt
  have hderiv : IntervalIntegrable (deriv f) volume (1 / 2) 3 :=
    (contDiff_infty_iff_deriv.mp hc).2.continuous.intervalIntegrable _ _
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ => hd x) hdu hderiv
  have hfl : f (1 / 2) = 0 := Function.notMem_support.mp fun hx => by
    have := (hf hx).1
    norm_num at this
  have hfr : f 3 = 0 := Function.notMem_support.mp fun hx => by
    have := (hf hx).2
    norm_num at this
  have hu' (x : ℝ) (hx : x ∈ uIcc (1 / 2 : ℝ) 3) :
      (x : ℂ) ^ (w - 1) * mellinEuler f x = u x * deriv f x := by
    have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos x hx).ne'
    unfold mellinEuler u
    rw [← mul_assoc]
    have hh : (x : ℂ) ^ (w - 1) * (x : ℂ) = (x : ℂ) ^ w := calc
      _ = (x : ℂ) ^ (w - 1) * (x : ℂ) ^ (1 : ℂ) := by rw [Complex.cpow_one]
      _ = (x : ℂ) ^ w := by rw [← Complex.cpow_add _ _ hx', sub_add_cancel]
    rw [hh]
  rw [intervalIntegral.integral_congr hu', hi, hfl, hfr, mul_zero, mul_zero, sub_self, zero_sub,
    show (fun x : ℝ => du x * f x) = (fun x : ℝ => w * ((x : ℂ) ^ (w - 1) * f x)) by
      funext x
      simp [du, mul_assoc],
    intervalIntegral.integral_const_mul, neg_mul]

private noncomputable def mellinEulerIter : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, f => f
  | n + 1, f => mellinEuler (mellinEulerIter n f)

private theorem mellinEulerIter_smooth {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) :
    ContDiff ℝ ∞ (mellinEulerIter n f) := by
  induction n with
  | zero => exact hf
  | succ n hn => exact mellinEuler_smooth hn

private theorem mellinEulerIter_support {f : ℝ → ℂ}
    (hf : Function.support f ⊆ Icc (1 : ℝ) 2) (n : ℕ) :
    Function.support (mellinEulerIter n f) ⊆ Icc (1 : ℝ) 2 := by
  induction n with
  | zero => exact hf
  | succ n hn => exact mellinEuler_support hn

private theorem mellin_mellinEulerIter {f : ℝ → ℂ} (hc : ContDiff ℝ ∞ f)
    (hf : Function.support f ⊆ Icc (1 : ℝ) 2) {w : ℂ} (hw : w ≠ 0) (n : ℕ) :
    mellin (mellinEulerIter n f) w = (-w) ^ n * mellin f w := by
  induction n with
  | zero => simp [mellinEulerIter]
  | succ n hn =>
    change mellin (mellinEuler (mellinEulerIter n f)) w = _
    rw [mellin_mellinEuler (mellinEulerIter_smooth hc n) (mellinEulerIter_support hf n) hw,
      hn, pow_succ']
    ring

private theorem mellin_uniform_bound {f : ℝ → ℂ} (hc : Continuous f)
    (hf : Function.support f ⊆ Icc (1 : ℝ) 2) (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ∈ Icc a b → ‖mellin f w‖ ≤ C := by
  let S := Icc (1 / 2 : ℝ) 3
  let p : ℝ × ℝ → ℝ := fun k => Real.exp (Real.log k.1 * (k.2 - 1))
  have hS : IsCompact S := isCompact_Icc
  have hp : ContinuousOn p (S ×ˢ Icc a b) := by
    apply Real.continuous_exp.comp_continuousOn
    refine (continuous_fst.continuousOn.log fun x hx => ?_).mul
      (continuous_snd.continuousOn.sub continuousOn_const)
    have hx' : (1 / 2 : ℝ) ≤ x.1 := hx.1.1
    linarith
  obtain ⟨B, hB⟩ := (hS.prod isCompact_Icc).bddAbove_image hp
  obtain ⟨A, hA⟩ := hS.bddAbove_image hc.norm.continuousOn
  refine ⟨max A 0 * max B 0 * |(3 : ℝ) - 1 / 2|, by positivity, fun w hw => ?_⟩
  rw [mellin_eq_interval_of_supported hf]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro x hx
  rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3)] at hx
  have hx' : x ∈ S := Ioc_subset_Icc_self hx
  have hxpos : 0 < x := by have := hx'.1; linarith
  have hpow : ‖(x : ℂ) ^ (w - 1)‖ = p (x, w.re) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos, Real.rpow_def_of_pos hxpos]
    simp [p]
  rw [norm_mul, hpow, mul_comm (p (x, w.re))]
  exact mul_le_mul ((hA ⟨x, hx', rfl⟩).trans (le_max_left _ _))
    ((hB ⟨(x, w.re), ⟨hx', hw⟩, rfl⟩).trans (le_max_left _ _))
    (Real.exp_nonneg _) (le_max_right _ _)

/-- Uniform power decay of the Mellin transform throughout any fixed closed vertical strip. -/
theorem mellin_rapid_decay_in_strip {f : ℝ → ℂ} (hc : ContDiff ℝ ∞ f)
    (hf : Function.support f ⊆ Icc (1 : ℝ) 2) (a b : ℝ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re ∈ Icc a b → w ≠ 0 →
      ‖w‖ ^ n * ‖mellin f w‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := mellin_uniform_bound (mellinEulerIter_smooth hc n).continuous
    (mellinEulerIter_support hf n) a b
  refine ⟨C, hC, fun w hw hw0 => ?_⟩
  simpa only [mellin_mellinEulerIter hc hf hw0, norm_mul, norm_pow, norm_neg] using hbound w hw

/-- Multiplication by a smooth Mellin transform turns uniform polynomial strip growth into an
inverse-square tail. The factor raised to the complex Mellin variable is positive real. -/
theorem mellin_weighted_tail_bound {Z : ℂ → ℂ} {f : ℝ → ℂ} {a b X : ℝ}
    (hX : 0 < X) (hf : ContDiff ℝ ∞ f)
    (hs : Function.support f ⊆ Icc (1 : ℝ) 2)
    (hZ : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w : ℂ, w.re ∈ Icc a b → 1 ≤ |w.im| →
      ‖Z w‖ ≤ C * (1 + |w.im|) ^ A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, w.re ∈ Icc a b → 1 ≤ |w.im| →
      ‖Z w * mellin f w * (X : ℂ) ^ w‖ ≤ K / |w.im| ^ (2 : ℕ) := by
  obtain ⟨C, A, hC, _, hZ⟩ := hZ
  obtain ⟨n, hn⟩ := exists_nat_ge A
  obtain ⟨B, hB, hM⟩ := mellin_rapid_decay_in_strip hf hs a b (n + 2)
  let p : ℝ → ℝ := fun u => Real.exp (Real.log X * u)
  have hp : Continuous p := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  obtain ⟨D, hD⟩ := isCompact_Icc.bddAbove_image (K := Icc a b) hp.continuousOn
  refine ⟨C * (2 : ℝ) ^ n * B * max D 0, by positivity, fun w hw hy => ?_⟩
  let y := |w.im|
  change 1 ≤ y at hy
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  have hw0 : w ≠ 0 := by
    intro hz
    simp only [y, hz, Complex.zero_im, abs_zero] at hy
    norm_num at hy
  have hZM : ‖Z w‖ ≤ C * ((2 : ℝ) ^ n * y ^ n) := calc
    _ ≤ C * (1 + y) ^ A := hZ w hw hy
    _ ≤ C * (1 + y) ^ n := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hn) hC
    _ ≤ C * (2 * y) ^ n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith) n) hC
    _ = _ := by rw [mul_pow]
  have hMf : ‖mellin f w‖ ≤ B / y ^ (n + 2) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ ‖mellin f w‖ * ‖w‖ ^ (n + 2) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0.le (Complex.abs_im_le_norm w) _)
          (norm_nonneg _)
      _ ≤ B := by rw [mul_comm]; exact hM w hw hw0
  have hpow : ‖(X : ℂ) ^ w‖ ≤ max D 0 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, Real.rpow_def_of_pos hX]
    exact (hD ⟨w.re, hw, rfl⟩).trans (le_max_left _ _)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (C * ((2 : ℝ) ^ n * y ^ n)) * (B / y ^ (n + 2)) * max D 0 := by
      apply mul_le_mul _ hpow (norm_nonneg _) (by positivity)
      exact mul_le_mul hZM hMf (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [pow_add]
      change _ = _ / y ^ (2 : ℕ)
      field_simp

/-- An inverse-square tail and continuity imply integrability on the real line. -/
theorem integrable_of_continuous_inv_sq_tail {g : ℝ → ℂ} (hc : Continuous g)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ t : ℝ, 1 ≤ |t| → ‖g t‖ ≤ K / |t| ^ (2 : ℕ)) :
    Integrable g := by
  obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (K := Icc (-1 : ℝ) 1) hc.norm.continuousOn
  let A : ℝ := max K (max B 0)
  have hA : 0 ≤ A := hK.trans (le_max_left _ _)
  apply (integrable_inv_one_add_sq.const_mul (2 * A)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases ht : 1 ≤ |t|
  · have ht0 : 0 < |t| := zero_lt_one.trans_le ht
    have htq : 1 ≤ |t| ^ 2 := one_le_pow₀ ht
    calc
      _ ≤ (K / |t| ^ (2 : ℕ)) * (2 * |t| ^ (2 : ℕ)) := by
        apply mul_le_mul (hbound t ht) _ (by positivity) (by positivity)
        rw [sq_abs] at htq ⊢
        linarith
      _ = 2 * K := by field_simp
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · have ht' : |t| ≤ 1 := le_of_not_ge ht
    have htset : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht'
    have htq := pow_le_pow_left₀ (abs_nonneg t) ht' 2
    have hgt : ‖g t‖ ≤ A := (hB ⟨t, htset, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    calc
      _ ≤ A * 2 := by
        apply mul_le_mul hgt _ (by positivity) hA
        rw [sq_abs, one_pow] at htq
        linarith
      _ = _ := mul_comm _ _

/-- Inverse-square control above and below the real axis implies the needed horizontal decay
condition for the strip contour theorem. -/
theorem strip_decay_of_inv_sq_tail {F : ℂ → ℂ} {a b K : ℝ}
    (hF : ∀ w : ℂ, w.re ∈ Icc a b → 1 ≤ |w.im| → ‖F w‖ ≤ K / |w.im| ^ (2 : ℕ)) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc a b → T ≤ |y| →
      ‖F ⟨x, y⟩‖ ≤ ε := by
  intro ε hε
  refine ⟨max 1 (K / ε), fun x y hx hy => ?_⟩
  have hy1 := (le_max_left _ _).trans hy
  have hy0 := zero_lt_one.trans_le hy1
  have hlarge := (le_max_right _ _).trans hy
  refine (hF ⟨x, y⟩ hx hy1).trans ?_
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    K ≤ |y| * ε := (div_le_iff₀ hε).mp hlarge
    _ ≤ |y| ^ (2 : ℕ) * ε := mul_le_mul_of_nonneg_right (by nlinarith) hε.le
    _ = _ := mul_comm _ _

end AbcLFunctions
