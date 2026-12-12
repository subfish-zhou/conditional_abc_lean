import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Basic.Real.Sign
import Mathlib.Tactic

namespace AbcLFunctions.HeathBrown
open MeasureTheory Filter Set Complex
open scoped Topology SchwartzMap FourierTransform
noncomputable section

/-- Restriction of a Schwartz function to a real parabola is integrable. -/
theorem integrable_schwartz_parabola (W : 𝓢(ℝ,ℂ)) {α : ℝ} (hα : α ≠ 0) :
    Integrable (fun x : ℝ => W (α*x^2)) := by
  let K := SchwartzMap.seminorm ℝ 0 0 W + SchwartzMap.seminorm ℝ 1 0 W / |α|
  apply (integrable_inv_one_add_sq.const_mul K).mono' (W.continuous.comp (by fun_prop)).aestronglyMeasurable
  apply ae_of_all
  intro x
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have h := W.norm_pow_mul_le_seminorm ℝ 1 (α*x^2)
  simp only [Real.norm_eq_abs,pow_one,abs_mul,abs_pow, sq_abs] at h
  have h' : x^2*‖W (α*x^2)‖ ≤ SchwartzMap.seminorm ℝ 1 0 W / |α| := by
    apply (le_div_iff₀ (abs_pos.mpr hα)).mpr
    linarith only [h]
  dsimp only [K,Function.comp_apply]
  linarith only [h',W.norm_le_seminorm ℝ (α*x^2)]

private def gaussianParameter (r α t : ℝ) : ℂ := r + ((2*Real.pi*α*t:ℝ):ℂ)*I

private def gaussianKernel (r α t : ℝ) : ℂ :=
  ((Real.pi:ℂ) / gaussianParameter r α t)^(1/2:ℂ)

private theorem parameter_re (r α t : ℝ) : (gaussianParameter r α t).re = r := by
  simp [gaussianParameter]

private theorem parameter_im (r α t : ℝ) : (gaussianParameter r α t).im = 2*Real.pi*α*t := by
  simp [gaussianParameter]

private theorem damped_fourier_integral (W : 𝓢(ℝ,ℂ)) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ x : ℝ,(Real.exp (-r*x^2):ℂ)*(𝓕 W) (α*x^2)) =
      ∫ t : ℝ, gaussianKernel r α t * W t := by
  let f (x t : ℝ) := Complex.exp (-gaussianParameter r α t * (x:ℂ)^2) * W t
  have hnorm (x t : ℝ) : ‖f x t‖ = Real.exp (-r*x^2)*‖W t‖ := by
    dsimp only [f]
    rw [norm_mul,Complex.norm_exp]
    congr 2
    rw [←Complex.ofReal_pow, Complex.mul_re,Complex.neg_re,parameter_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hf : Integrable (Function.uncurry f) (volume.prod volume) := by
    refine ((integrable_exp_neg_mul_sq hr).mul_prod W.integrable.norm).mono' ?_ ?_
    · dsimp [Function.uncurry,f,gaussianParameter]
      fun_prop
    · exact ae_of_all _ fun p => (hnorm p.1 p.2).le
  calc
    _ = ∫ x : ℝ,∫ t : ℝ,f x t := by
      apply integral_congr_ae (ae_of_all _ fun x => ?_)
      rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,←integral_const_mul]
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      dsimp [f,gaussianParameter]
      rw [←mul_assoc,Complex.ofReal_exp,←Complex.exp_add]
      push_cast
      ring_nf
    _ = ∫ t : ℝ,∫ x : ℝ,f x t := integral_integral_swap hf
    _ = _ := by
      apply integral_congr_ae (ae_of_all _ fun t => ?_)
      rw [gaussianKernel,←integral_gaussian_complex (show 0 < (gaussianParameter r α t).re by rwa [parameter_re])]
      exact integral_mul_const _ _




private theorem kernel_continuous_at_zero {α t : ℝ} (hα : α ≠ 0) (ht : t ≠ 0) :
    ContinuousAt (fun r => gaussianKernel r α t) 0 := by
  have hy : 2*Real.pi*α*t ≠ 0 := by positivity
  have hz : gaussianParameter 0 α t ≠ 0 := by
    intro h
    exact hy ((parameter_im 0 α t).symm.trans (congrArg Complex.im h))
  unfold gaussianKernel
  apply (continuousAt_cpow_const (Or.inr ?_)).comp
  · apply ContinuousAt.div (g := fun r : ℝ => gaussianParameter r α t) continuousAt_const _ hz
    unfold gaussianParameter
    fun_prop
  · simp only [Complex.div_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,zero_sub,parameter_im]
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hy) (Complex.normSq_pos.mpr hz).ne')

private theorem fourier_parabola_kernel (W : 𝓢(ℝ,ℂ)) {α a : ℝ}
    (hα : α ≠ 0) (ha : 0 < a) (hw : ∀ t, t<a → W t=0) :
    (∫ x : ℝ, (𝓕 W) (α*x^2)) = ∫ t : ℝ, gaussianKernel 0 α t*W t := by
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0<r := self_mem_nhdsWithin
  have hleft : Tendsto (fun r : ℝ => ∫ x : ℝ,(Real.exp (-r*x^2):ℂ)*(𝓕 W) (α*x^2))
      (𝓝[>] 0) (𝓝 (∫ x : ℝ,(𝓕 W) (α*x^2))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x : ℝ => ‖(𝓕 W) (α*x^2)‖)
    · exact .of_forall fun r => (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [hpos] with r hr
      apply ae_of_all
      intro x
      rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hr.le (sq_nonneg x)])
    · exact (integrable_schwartz_parabola (𝓕 W) hα).norm
    · apply ae_of_all
      intro x
      simpa only [neg_zero,zero_mul,Real.exp_zero,Complex.ofReal_one,one_mul] using
        ((by fun_prop : ContinuousAt (fun r : ℝ => (Real.exp (-r*x^2):ℂ)*(𝓕 W) (α*x^2)) 0).continuousWithinAt.tendsto (s:=Ioi 0))
  let K := Real.sqrt (Real.pi / (2*Real.pi*|α| * a))
  have hright : Tendsto (fun r : ℝ => ∫ t : ℝ,gaussianKernel r α t*W t)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ,gaussianKernel 0 α t*W t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => K*‖W t‖)
    · filter_upwards [hpos] with r hr
      apply Continuous.aestronglyMeasurable
      apply Continuous.mul _ W.continuous
      apply continuous_iff_continuousAt.mpr
      intro t
      have hz : gaussianParameter r α t ≠ 0 := fun h => hr.ne' ((parameter_re r α t).symm.trans (congrArg Complex.re h))
      unfold gaussianKernel
      apply (continuousAt_cpow_const (Or.inl ?_)).comp
      · exact ContinuousAt.div (g:=gaussianParameter r α) continuousAt_const (by unfold gaussianParameter; fun_prop) hz
      · simp only [Complex.div_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero,parameter_re]
        exact div_pos (mul_pos Real.pi_pos hr) (Complex.normSq_pos.mpr hz)
    · filter_upwards [hpos] with r _
      apply ae_of_all
      intro t
      by_cases h : t<a
      · simp [hw t h]
      have ht := ha.trans_le (le_of_not_gt h)
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hden : 2*Real.pi*|α| * a ≤ ‖gaussianParameter r α t‖ := by
        apply le_trans _ (Complex.abs_im_le_norm _)
        rw [parameter_im,abs_mul,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi),abs_of_pos ht]
        gcongr
        exact le_of_not_gt h
      dsimp only [gaussianKernel,K]
      rw [show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl, Complex.norm_cpow_real,
        ←Real.sqrt_eq_rpow,norm_div,Complex.norm_of_nonneg Real.pi_pos.le]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden)
    · exact W.integrable.norm.const_mul _
    · apply ae_of_all
      intro t
      by_cases h : t<a
      · simp [hw t h]
      exact ((kernel_continuous_at_zero hα (ha.trans_le (le_of_not_gt h)).ne').mul continuousAt_const).continuousWithinAt.tendsto
  exact tendsto_nhds_unique (hleft.congr' (hpos.mono fun r hr => damped_fourier_integral W α hr)) hright




private theorem kernel_at_square {α x : ℝ} (hα : α ≠ 0) (hx : 0 < x) :
    ((2*x:ℝ):ℂ)*gaussianKernel 0 α (x^2) =
      (1-(Real.sign α:ℂ)*I)/(Real.sqrt |α|:ℂ) := by
  let y := -(2*α*x^2)⁻¹
  have harg : (Real.pi:ℂ) / gaussianParameter 0 α (x^2) = (y:ℂ)*I := by
    dsimp [gaussianParameter,y]
    push_cast
    field_simp [hα,hx.ne',Real.pi_ne_zero,Complex.I_ne_zero]
    ring_nf
    simp
  have hab : |y| / 2 = ((2*x*Real.sqrt |α|)⁻¹)^2 := by
    simp only [y,abs_neg,abs_inv,abs_mul,abs_two,abs_pow,sq_abs,inv_pow,mul_pow,
      Real.sq_sqrt (abs_nonneg α)]
    field_simp [hα,hx.ne']
  have hs : Real.sqrt (|y|/2) = (2*x*Real.sqrt |α|)⁻¹ := by
    rw [hab,Real.sqrt_sq (by positivity)]
  rw [gaussianKernel,harg,one_div]
  rcases lt_or_gt_of_ne hα with hn|hp
  · have hy : 0 < y := neg_pos.mpr (inv_lt_zero'.mpr (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hn) (sq_pos_of_pos hx)))
    rw [Real.sign_of_neg hn]
    apply Complex.ext
    · simp [Complex.mul_re,Complex.div_re,Complex.cpow_inv_two_re,hs,Complex.normSq_ofReal]
      field_simp
      simp [Real.sq_sqrt (abs_nonneg α)]
    · simp [Complex.mul_im,Complex.div_im,Complex.cpow_inv_two_im_eq_sqrt (by simpa using hy.le : 0≤((y:ℂ)*I).im),hs,Complex.normSq_ofReal]
      field_simp
      simp [Real.sq_sqrt (abs_nonneg α)]
  · have hy : y < 0 := neg_neg_of_pos (inv_pos.mpr (by positivity : 0 < 2*α*x^2))
    rw [Real.sign_of_pos hp]
    apply Complex.ext
    · simp [Complex.mul_re,Complex.div_re,Complex.cpow_inv_two_re,hs,Complex.normSq_ofReal]
      field_simp
      simp [Real.sq_sqrt (abs_nonneg α)]
    · simp [Complex.mul_im,Complex.div_im,Complex.cpow_inv_two_im_eq_neg_sqrt (by simpa using hy : ((y:ℂ)*I).im<0),hs,Complex.normSq_ofReal]
      field_simp
      simp [Real.sq_sqrt (abs_nonneg α)]

/-- Heath–Brown (1995), Lemma 14. Fourier transform uses the kernel exp(-2πitξ).
The support condition is the positive lower edge of the compact support in the paper. -/
theorem heathBrown_lemma_fourteen (W : 𝓢(ℝ,ℂ)) {α a : ℝ} (hα : α ≠ 0) (ha : 0<a)
    (hw : ∀ t, t<a → W t=0) :
    (∫ x : ℝ,(𝓕 W) (α*x^2)) =
      ((1-(Real.sign α:ℂ)*I)/(Real.sqrt |α|:ℂ)) * ∫ x in Ioi (0:ℝ),W (x^2) := by
  rw [fourier_parabola_kernel W hα ha hw]
  let g (t : ℝ) := gaussianKernel 0 α t * W t
  have hdom : (∫ t in Ioi 0, g t) = ∫ t : ℝ,g t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht => by
      simp only [g,hw t ((le_of_not_gt ht).trans_lt ha),mul_zero])
  change (∫ t : ℝ,g t) = _
  rw [←hdom,←integral_comp_rpow_Ioi_of_pos (g:=g) (by norm_num : (0:ℝ)<2),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only [g]
  norm_num only [show (2:ℝ)-1=1 by norm_num,Real.rpow_one,Real.rpow_two]
  rw [Complex.real_smul,←mul_assoc,kernel_at_square hα hx]

end
end AbcLFunctions.HeathBrown
