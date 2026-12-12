import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic

/-! Shifting an integrable vertical contour across a single simple real pole. -/

open Complex Filter MeasureTheory Set
open scoped Topology Complex

namespace AbcLFunctions

private theorem continuous_mk_vertical (x : ℝ) : Continuous fun t : ℝ => (⟨x, t⟩ : ℂ) := by
  simp only [mk_eq_add_mul_I]
  fun_prop

private theorem continuous_inv_vertical (d : ℝ) (hd : d ≠ 0) :
    Continuous fun t : ℝ => (⟨d, t⟩ : ℂ)⁻¹ :=
  (continuous_mk_vertical d).inv₀ fun _ h => hd (congrArg Complex.re h)

private theorem integral_inv_vertical (d T : ℝ) (hd : d ≠ 0) :
    (∫ t in -T..T, (⟨d, t⟩ : ℂ)⁻¹) = ((2 * Real.arctan (T / d) : ℝ) : ℂ) := by
  have hcont : IntervalIntegrable (fun t : ℝ => (⟨d, t⟩ : ℂ)⁻¹) volume (-T) T :=
    (continuous_inv_vertical d hd).intervalIntegrable (-T) T
  apply Complex.ext
  · have hre := intervalIntegral.intervalIntegral_re hcont
    simp only [RCLike.re_eq_complex_re] at hre
    rw [← hre]
    simp only [Complex.inv_re, Complex.normSq_mk, ofReal_re, ← sq]
    rw [integral_div_sq_add_sq, neg_div, Real.arctan_neg]
    ring
  · have him := intervalIntegral.intervalIntegral_im hcont
    simp only [RCLike.im_eq_complex_im] at him
    rw [← him]
    simp only [Complex.inv_im, Complex.normSq_mk, ofReal_im, neg_div, ← sq]
    rw [intervalIntegral.integral_neg, integral_id_div_sq_add_sq hd]
    simp

private theorem vertical_pole_limit_pos {d : ℝ} (hd : 0 < d) :
    Tendsto (fun T : ℝ => ∫ t in -T..T, (⟨d, t⟩ : ℂ)⁻¹) atTop (𝓝 (Real.pi : ℂ)) := by
  simp_rw [integral_inv_vertical d _ hd.ne']
  have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (tendsto_id.atTop_div_const hd)
  simpa only [Function.comp_def, id_eq, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring] using
    (Complex.continuous_ofReal.tendsto _).comp (h.const_mul (2 : ℝ))

private theorem vertical_pole_limit_neg {d : ℝ} (hd : d < 0) :
    Tendsto (fun T : ℝ => ∫ t in -T..T, (⟨d, t⟩ : ℂ)⁻¹) atTop (𝓝 (-(Real.pi : ℂ))) := by
  simp_rw [integral_inv_vertical d _ hd.ne]
  have hdiv : Tendsto (fun t : ℝ => t / d) atTop atBot := by
    simpa only [div_neg, neg_neg, Function.comp_def, id_eq] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (neg_pos.mpr hd))
  have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hdiv
  simpa only [Function.comp_def, Complex.ofReal_neg,
    show (2 : ℝ) * -(Real.pi / 2) = -Real.pi by ring] using
    (Complex.continuous_ofReal.tendsto _).comp (h.const_mul (2 : ℝ))

private theorem horizontal_limit {G : ℂ → ℂ} {a b : ℝ} (hab : a < b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc a b → T ≤ |y| →
      ‖G ⟨x, y⟩‖ ≤ ε) (s : ℝ) (hs : |s| = 1) :
    Tendsto (fun t : ℝ => ∫ x in a..b, G ⟨x, s * t⟩) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  let δ := ε / (2 * (b - a))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨T, hT⟩ := h δ hδ
  refine ⟨max 0 T, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have hTt : T ≤ |s * t| := by
    rw [abs_mul, hs, abs_of_nonneg ht0, one_mul]
    exact (le_max_right _ _).trans ht
  rw [dist_zero_right]
  calc
    _ ≤ δ * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hT x (s * t) (by
        rw [uIoc_of_le hab.le] at hx
        exact Ioc_subset_Icc_self hx) hTt
    _ = ε / 2 := by
      rw [abs_of_pos (sub_pos.mpr hab)]
      dsimp [δ]
      field_simp [sub_ne_zero.mpr hab.ne']
    _ < ε := by linarith

private theorem holomorphic_remainder_decay {F G : ℂ → ℂ} {a b r : ℝ} {res : ℂ}
    (hshift : ∀ z : ℂ, z.re ∈ Icc a b → z ≠ (r : ℂ) →
      F z = G z + res / (z - (r : ℂ)))
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc a b → T ≤ |y| →
      ‖F ⟨x, y⟩‖ ≤ ε) :
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc a b → T ≤ |y| → ‖G ⟨x, y⟩‖ ≤ ε := by
  intro ε hε
  obtain ⟨T, hT⟩ := hdecay (ε / 2) (by positivity)
  refine ⟨max T (max 1 (‖res‖ / (ε / 2))), fun x y hx hy => ?_⟩
  have hy1 : 1 ≤ |y| := (le_max_left _ _).trans ((le_max_right _ _).trans hy)
  have hnorm : |y| ≤ ‖(⟨x, y⟩ : ℂ) - r‖ := by
    simpa using Complex.abs_im_le_norm ((⟨x, y⟩ : ℂ) - r)
  have hnonzero : (⟨x, y⟩ : ℂ) ≠ r := by
    intro h
    have he : y = 0 := congrArg Complex.im h
    nlinarith [hy1, show |y| = 0 by simp [he]]
  have hp : ‖res / ((⟨x, y⟩ : ℂ) - r)‖ ≤ ε / 2 := by
    rw [norm_div, div_le_iff₀ (by linarith : 0 < ‖(⟨x, y⟩ : ℂ) - r‖)]
    have hlarge : ‖res‖ / (ε / 2) ≤ |y| :=
      (le_max_right _ _).trans ((le_max_right _ _).trans hy)
    calc
      ‖res‖ ≤ |y| * (ε / 2) := (div_le_iff₀ (by positivity : 0 < ε / 2)).mp hlarge
      _ ≤ ‖(⟨x, y⟩ : ℂ) - r‖ * (ε / 2) := mul_le_mul_of_nonneg_right hnorm (by positivity)
      _ = _ := mul_comm _ _
  rw [← add_sub_cancel_right (G ⟨x, y⟩) (res / ((⟨x, y⟩ : ℂ) - r)),
    ← hshift ⟨x, y⟩ hx hnonzero]
  exact (norm_sub_le _ _).trans (by linarith [hT x y hx ((le_max_left _ _).trans hy)])

/-- A strip contour shift across one simple real pole. Integrability on the two vertical
boundaries and uniform decay away from the real axis justify passing to the infinite lines. -/
theorem contourShift_one_real_pole {F G : ℂ → ℂ} {a r b : ℝ} {res : ℂ}
    (har : a < r) (hrb : r < b)
    (hhol : DifferentiableOn ℂ G {z : ℂ | z.re ∈ Icc a b})
    (hshift : ∀ z : ℂ, z.re ∈ Icc a b → z ≠ (r : ℂ) →
      F z = G z + res / (z - (r : ℂ)))
    (ha : Integrable fun t : ℝ => F ⟨a, t⟩)
    (hb : Integrable fun t : ℝ => F ⟨b, t⟩)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc a b → T ≤ |y| →
      ‖F ⟨x, y⟩‖ ≤ ε) :
    (∫ t : ℝ, F ⟨b, t⟩) - (∫ t : ℝ, F ⟨a, t⟩) =
      ((2 * Real.pi : ℝ) : ℂ) * res := by
  have hab := har.trans hrb
  have hG := holomorphic_remainder_decay hshift hdecay
  have hhbelow : Tendsto (fun T : ℝ => ∫ x in a..b, G ⟨x, -T⟩) atTop (𝓝 0) := by
    simpa using horizontal_limit hab hG (-1) (by norm_num)
  have hhabove : Tendsto (fun T : ℝ => ∫ x in a..b, G ⟨x, T⟩) atTop (𝓝 0) := by
    simpa using horizontal_limit hab hG 1 (by norm_num)
  have hvertical (x : ℝ) (hx : x ∈ Icc a b) (hxr : x ≠ r)
      (hint : Integrable fun t : ℝ => F ⟨x, t⟩) (T : ℝ) :
      (∫ t in -T..T, G ⟨x, t⟩) =
        (∫ t in -T..T, F ⟨x, t⟩) - res * (∫ t in -T..T, (⟨x - r, t⟩ : ℂ)⁻¹) := by
    have hpeq (t : ℝ) : G ⟨x, t⟩ = F ⟨x, t⟩ - res * (⟨x - r, t⟩ : ℂ)⁻¹ := by
      have hs := hshift ⟨x, t⟩ hx (fun h => hxr (congrArg Complex.re h))
      have hsub : (⟨x, t⟩ : ℂ) - (r : ℂ) = ⟨x - r, t⟩ := by
        apply Complex.ext <;> simp
      rw [hsub, div_eq_mul_inv] at hs
      rw [hs, add_sub_cancel_right]
    simp_rw [hpeq]
    rw [intervalIntegral.integral_sub hint.intervalIntegrable
      (((continuous_inv_vertical (x - r) (sub_ne_zero.mpr hxr)).const_mul res).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul]
  have hLa := (intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id).sub
    ((vertical_pole_limit_neg (sub_neg.mpr har)).const_mul res)
  have hLb := (intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id).sub
    ((vertical_pole_limit_pos (sub_pos.mpr hrb)).const_mul res)
  have hLa := hLa.congr fun T => (hvertical a ⟨le_rfl, hab.le⟩ har.ne ha T).symm
  have hLb := hLb.congr fun T => (hvertical b ⟨hab.le, le_rfl⟩ hrb.ne' hb T).symm
  have hfinite (T : ℝ) :
      (∫ x in a..b, G ⟨x, -T⟩) - (∫ x in a..b, G ⟨x, T⟩) +
        I • (∫ t in -T..T, G ⟨b, t⟩) - I • (∫ t in -T..T, G ⟨a, t⟩) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
      (⟨a, -T⟩ : ℂ) (⟨b, T⟩ : ℂ) (hhol.mono (by
        intro z hz
        have hx : z.re ∈ uIcc a b := (Complex.mem_reProdIm.mp hz).1
        exact (uIcc_of_le hab.le ▸ hx)))
    simpa only [← Complex.mk_eq_add_mul_I] using h
  have hcomb := ((hhbelow.sub hhabove).add (hLb.const_smul I)).sub (hLa.const_smul I)
  simp_rw [hfinite] at hcomb
  have heq := tendsto_nhds_unique hcomb (tendsto_const_nhds (x := (0 : ℂ)))
  simp only [sub_self, zero_add, smul_eq_mul, sub_eq_zero] at heq
  have hcancel := mul_left_cancel₀ Complex.I_ne_zero heq
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination hcancel

end AbcLFunctions
