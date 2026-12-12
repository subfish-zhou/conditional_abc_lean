import AbcLFunctions.FreyModelScale
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

open MeasureTheory Set

namespace AbcLFunctions

noncomputable section

/-- The invariant-differential integrand on the ray beyond the largest real root,
translated so the endpoint is zero. The two gaps from the endpoint are `a` and `c`. -/
def freyRayKernel (a c x : ℝ) : ℝ :=
  (Real.sqrt (x * (x + a) * (x + c)))⁻¹

private lemma integrate_le_of_bound {f g : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hf : Measurable f) (hg : IntegrableOn g s) (h₀ : ∀ x ∈ s, 0 ≤ f x)
    (hle : ∀ x ∈ s, f x ≤ g x) :
    IntegrableOn f s ∧ (∫ x in s, f x) ≤ ∫ x in s, g x := by
  have hfi : IntegrableOn f s := hg.mono' hf.aestronglyMeasurable
    (ae_restrict_of_forall_mem hs fun x hx => by simpa [Real.norm_of_nonneg (h₀ x hx)] using hle x hx)
  exact ⟨hfi, setIntegral_mono_on hfi hg hs hle⟩

set_option maxHeartbeats 1500000 in
/-- Bound the upper-ray period integral by comparing separately with
`x^(-1/2) / √c`, `x⁻¹ / √c`, and `x^(-3/2)`. -/
theorem freyRayIntegral_le {a c : ℝ} (ha : 1 ≤ a) (hc : 1 ≤ c) :
    IntegrableOn (freyRayKernel a c) (Ioi 0) ∧
      (∫ x in Ioi 0, freyRayKernel a c x) ≤ (4 + Real.log c) / Real.sqrt c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let f : ℝ → ℝ := freyRayKernel a c
  let g₁ : ℝ → ℝ := fun x => (Real.sqrt c)⁻¹ * x ^ (-(1 / 2) : ℝ)
  let g₂ : ℝ → ℝ := fun x => (Real.sqrt c)⁻¹ * x⁻¹
  let g₃ : ℝ → ℝ := fun x => x ^ (-(3 / 2) : ℝ)
  have hfm : Measurable f := ((measurable_id.mul (measurable_id.add_const a)).mul
    (measurable_id.add_const c)).sqrt.inv
  have hf₀ (x : ℝ) : 0 ≤ f x := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hg₁ : IntegrableOn g₁ (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
  have hnot : (0 : ℝ) ∉ uIcc 1 c := by rw [uIcc_of_le hc]; simp
  have hg₂ : IntegrableOn g₂ (Ioc 1 c) := by
    have hi : IntervalIntegrable (fun x : ℝ => x ^ (-1 : ℝ)) volume 1 c :=
      intervalIntegral.intervalIntegrable_rpow (.inr hnot)
    have hi' : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 1 c := by
      simpa only [Real.rpow_neg_one] using hi
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mp hi').const_mul _
  have hg₃ : IntegrableOn g₃ (Ioi c) := integrableOn_Ioi_rpow_of_lt (by norm_num) hc0
  have h₁ (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : f x ≤ g₁ x := by
    have hx₀ : 0 < x := hx.1
    dsimp [f, freyRayKernel, g₁]
    rw [Real.rpow_neg hx.1.le, ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul hc0.le]
    apply inv_anti₀ (Real.sqrt_pos.2 (mul_pos hc0 hx.1))
    apply Real.sqrt_le_sqrt
    calc
      c * x = x * 1 * c := by ring
      _ ≤ x * (x + a) * (x + c) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) hx₀.le
        · linarith
        · exact hc0.le
        · exact mul_nonneg hx₀.le (by linarith)
  have h₂ (x : ℝ) (hx : x ∈ Ioc (1 : ℝ) c) : f x ≤ g₂ x := by
    have hx0 : 0 < x := zero_lt_one.trans hx.1
    dsimp [f, freyRayKernel, g₂]
    calc
      _ ≤ (Real.sqrt (x ^ 2 * c))⁻¹ := by
        apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
        apply Real.sqrt_le_sqrt
        rw [pow_two]
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
        · linarith
        · exact hc0.le
        · exact mul_nonneg hx0.le (by linarith)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx0.le, mul_inv, mul_comm]
  have h₃ (x : ℝ) (hx : x ∈ Ioi c) : f x ≤ g₃ x := by
    have hx0 : 0 < x := hc0.trans hx
    dsimp [f, freyRayKernel, g₃]
    rw [Real.rpow_neg hx0.le, show (3 / 2 : ℝ) = (↑(3 : ℕ) : ℝ) * (1 / 2) by norm_num,
      Real.rpow_natCast_mul hx0.le, ← Real.sqrt_eq_rpow]
    apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
    apply Real.sqrt_le_sqrt
    rw [show x ^ 3 = x * x * x by ring]
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (by linarith) hx0.le
    · linarith
    · exact hx0.le
    · exact mul_nonneg hx0.le (by linarith)
  obtain ⟨hf₁, hle₁⟩ := integrate_le_of_bound measurableSet_Ioc hfm hg₁ (fun x _ => hf₀ x) h₁
  obtain ⟨hf₂, hle₂⟩ := integrate_le_of_bound measurableSet_Ioc hfm hg₂ (fun x _ => hf₀ x) h₂
  obtain ⟨hf₃, hle₃⟩ := integrate_le_of_bound measurableSet_Ioi hfm hg₃ (fun x _ => hf₀ x) h₃
  have hcalc₁ : (∫ x in Ioc (0 : ℝ) 1, g₁ x) = 2 / Real.sqrt c := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    dsimp [g₁]
    rw [intervalIntegral.integral_const_mul, integral_rpow (.inl (by norm_num))]
    norm_num
    ring
  have hcalc₂ : (∫ x in Ioc (1 : ℝ) c, g₂ x) = Real.log c / Real.sqrt c := by
    rw [← intervalIntegral.integral_of_le hc]
    dsimp [g₂]
    rw [intervalIntegral.integral_const_mul, integral_inv hnot, div_one]
    ring
  have hcalc₃ : (∫ x in Ioi c, g₃ x) = 2 / Real.sqrt c := by
    dsimp [g₃]
    rw [integral_Ioi_rpow_of_lt (by norm_num) hc0,
      show (-(3 / 2) + 1 : ℝ) = -(1 / 2) by norm_num,
      Real.rpow_neg hc0.le, ← Real.sqrt_eq_rpow]
    ring
  have hu₁ : Ioc (0 : ℝ) 1 ∪ Ioc 1 c = Ioc 0 c := Ioc_union_Ioc_eq_Ioc (by norm_num) hc
  have hu₂ : Ioc (0 : ℝ) c ∪ Ioi c = Ioi 0 := Ioc_union_Ioi_eq_Ioi hc0.le
  have hfin : IntegrableOn f (Ioc 0 c) := hu₁ ▸ hf₁.union hf₂
  refine ⟨hu₂ ▸ hfin.union hf₃, ?_⟩
  have hd₁ : Disjoint (Ioc (0 : ℝ) 1) (Ioc 1 c) :=
    disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2 hy.1)
  have hd₂ : Disjoint (Ioc (0 : ℝ) c) (Ioi c) :=
    disjoint_left.2 fun _ hx hy => (not_lt_of_ge hx.2 hy)
  change (∫ x in Ioi 0, f x) ≤ _
  rw [← hu₂, setIntegral_union hd₂ measurableSet_Ioi hfin hf₃, ← hu₁,
    setIntegral_union hd₁ measurableSet_Ioc hf₁ hf₂]
  rw [hcalc₁] at hle₁
  rw [hcalc₂] at hle₂
  rw [hcalc₃] at hle₃
  calc
    _ ≤ 2 / Real.sqrt c + Real.log c / Real.sqrt c + 2 / Real.sqrt c :=
      add_le_add (add_le_add hle₁ hle₂) hle₃
    _ = _ := by ring

/-- The bounded component of the real locus contributes exactly the upper-ray
integral. The positive ray is sent to the bounded interval by
`x ↦ b*x/(a+x)`. -/
theorem freyMiddleIntegral_eq_freyRay {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let middle := fun t : ℝ => (Real.sqrt (t * (b - t) * (a + b - t)))⁻¹
    (IntegrableOn middle (Ioo 0 b) ↔ IntegrableOn (freyRayKernel a (a + b)) (Ioi 0)) ∧
      (∫ t in Ioo 0 b, middle t) = ∫ x in Ioi 0, freyRayKernel a (a + b) x := by
  let F : ℝ → ℝ := fun x => b * x / (a + x)
  let F' : ℝ → ℝ := fun x => a * b / (a + x) ^ 2
  let g : ℝ → ℝ := fun t => (Real.sqrt (t * (b - t) * (a + b - t)))⁻¹
  have hd (x : ℝ) (hx : x ∈ Ioi 0) : HasDerivWithinAt F (F' x) (Ioi 0) x := by
    have hx₀ : 0 < x := hx
    have hn : a + x ≠ 0 := (add_pos ha hx₀).ne'
    have hh := ((hasDerivAt_id x).const_mul b).div ((hasDerivAt_id x).const_add a) hn
    convert hh.hasDerivWithinAt using 1
    · rfl
    · dsimp [F']
      ring
  have hinj : InjOn F (Ioi 0) := by
    intro x hx y hy h
    have hx₀ : 0 < x := hx
    have hy₀ : 0 < y := hy
    have hh := (div_eq_div_iff (add_pos ha hx₀).ne' (add_pos ha hy₀).ne').mp h
    apply mul_left_cancel₀ (mul_pos ha hb).ne'
    linear_combination hh
  have himage : F '' Ioi 0 = Ioo 0 b := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx₀ : 0 < x := hx
      refine ⟨by dsimp [F]; positivity, (div_lt_iff₀ (add_pos ha hx₀)).mpr ?_⟩
      nlinarith [mul_pos ha hb]
    · intro ht
      have htb : 0 < b - t := sub_pos.mpr ht.2
      have ht0 : 0 < t := ht.1
      refine ⟨a * t / (b - t), Set.mem_Ioi.mpr (by positivity), ?_⟩
      have hsum : 0 < a + a * t / (b - t) := by positivity
      dsimp [F]
      field_simp [htb.ne', hsum.ne', hb.ne']
      ring
  have hkernel (x : ℝ) (hx : x ∈ Ioi 0) :
      |F' x| • g (F x) = freyRayKernel a (a + b) x := by
    have hx₀ : 0 < x := hx
    have hn : a + x ≠ 0 := (add_pos ha hx₀).ne'
    have hpos : 0 < F' x := by dsimp [F']; positivity
    have hh : F x * (b - F x) * (a + b - F x) =
        (F' x) ^ 2 * (x * (x + a) * (x + (a + b))) := by
      dsimp [F, F']
      field_simp [hn]
      ring
    rw [smul_eq_mul, abs_of_pos hpos]
    dsimp only [g]
    rw [hh, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hpos.le, freyRayKernel, mul_inv, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  change (IntegrableOn g (Ioo 0 b) ↔ IntegrableOn (freyRayKernel a (a + b)) (Ioi 0)) ∧ _
  rw [← himage]
  constructor
  · rw [integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hinj g]
    exact integrableOn_congr_fun hkernel measurableSet_Ioi
  · change (∫ t in F '' Ioi 0, g t) = ∫ x in Ioi 0, freyRayKernel a (a + b) x
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hinj g]
    exact setIntegral_congr_fun measurableSet_Ioi hkernel

private theorem positiveAffine_substitution (s : Set ℝ) (hs : MeasurableSet s) (g : ℝ → ℝ)
    {u : ℝ} (hu : 0 < u) (v : ℝ) :
    (IntegrableOn g ((fun x : ℝ => u * x + v) '' s) ↔
      IntegrableOn (fun x => u * g (u * x + v)) s) ∧
      (∫ x in (fun x : ℝ => u * x + v) '' s, g x) = ∫ x in s, u * g (u * x + v) := by
  let F : ℝ → ℝ := fun x => u * x + v
  have hd (x : ℝ) (_hx : x ∈ s) : HasDerivWithinAt F u s x := by
    have hh := (((hasDerivAt_id x).const_mul u).add_const v).hasDerivWithinAt (s := s)
    simpa [F] using hh
  have hinj : InjOn F s := by
    intro x _ y _ h
    exact mul_left_cancel₀ hu.ne' (add_right_cancel h)
  constructor
  · simpa only [F, abs_of_pos hu, smul_eq_mul] using
      integrableOn_image_iff_integrableOn_abs_deriv_smul hs hd hinj g
  · simpa only [F, abs_of_pos hu, smul_eq_mul] using
      integral_image_eq_integral_abs_deriv_smul hs hd hinj g

private theorem scale_period_kernel {u : ℝ} (hu : 0 < u) (z : ℝ) :
    u * (Real.sqrt (u ^ 3 * z))⁻¹ = (Real.sqrt u)⁻¹ * (Real.sqrt z)⁻¹ := by
  have h : Real.sqrt (u ^ 3) = u * Real.sqrt u := by
    rw [pow_succ, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu.le]
  rw [Real.sqrt_mul (by positivity), h, mul_inv, mul_inv, ← mul_assoc,
    ← mul_assoc, mul_inv_cancel₀ hu.ne', one_mul]

/-- The cubic appearing after the denominator (2y) of the differential is squared. -/
def freyPeriodCubic (a b d x : ℝ) : ℝ := x * (x - d * a) * (x + d * b)

private theorem freyPeriodCubic_pos_set {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    {x | 0 < freyPeriodCubic a b d x} = Ioo (-(d * b)) 0 ∪ Ioi (d * a) := by
  ext x
  change 0 < x * (x - d * a) * (x + d * b) ↔ x ∈ Ioo (-(d * b)) 0 ∨ d * a < x
  have hda := mul_pos hd ha
  have hdb := mul_pos hd hb
  constructor
  · intro hh
    by_cases hxa : d * a < x
    · exact Or.inr hxa
    · have hxa' : x - d * a ≤ 0 := by linarith
      have hx0 : x < 0 := by
        by_contra! hnonneg
        have h₁ := mul_nonpos_of_nonneg_of_nonpos hnonneg hxa'
        have h₂ : 0 ≤ x + d * b := by positivity
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h₁ h₂)) hh
      have hxb : -(d * b) < x := by
        by_contra! hxb'
        have h₁ := mul_nonneg_of_nonpos_of_nonpos hx0.le hxa'
        have h₂ : x + d * b ≤ 0 := by linarith
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h₁ h₂)) hh
      exact Or.inl ⟨hxb, hx0⟩
  · rintro (hx | hx)
    · exact mul_pos (mul_pos_of_neg_of_neg hx.2 (by linarith [hx.2])) (by linarith [hx.1])
    · have hx0 := hda.trans hx
      exact mul_pos (mul_pos hx0 (sub_pos.mpr hx)) (by positivity)

/-- The positive-locus integral of the split Frey cubic. For the real period
convention integrating both components this is twice its upper-ray contribution. -/
noncomputable def freyDisplayedPeriod (a b d : ℝ) : ℝ :=
  ∫ x in {x | 0 < freyPeriodCubic a b d x}, (Real.sqrt (freyPeriodCubic a b d x))⁻¹

set_option maxHeartbeats 1000000 in
theorem freyDisplayedPeriod_eq {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 0 < d) :
    freyDisplayedPeriod a b d =
      2 * (Real.sqrt d)⁻¹ * ∫ x in Ioi 0, freyRayKernel a (a + b) x := by
  have ha0 := zero_lt_one.trans_le ha
  have hb0 := zero_lt_one.trans_le hb
  have hc : 1 ≤ a + b := by linarith
  let g : ℝ → ℝ := fun x => (Real.sqrt (freyPeriodCubic a b d x))⁻¹
  let g' : ℝ → ℝ := fun t => (Real.sqrt (t * (b - t) * (a + b - t)))⁻¹
  let k : ℝ → ℝ := freyRayKernel a (a + b)
  have hmid := freyMiddleIntegral_eq_freyRay ha0 hb0
  dsimp only at hmid
  change (IntegrableOn g' (Ioo 0 b) ↔ IntegrableOn k (Ioi 0)) ∧
    (∫ x in Ioo 0 b, g' x) = ∫ x in Ioi 0, k x at hmid
  have hray : IntegrableOn k (Ioi 0) := (freyRayIntegral_le ha hc).1
  have hg' : IntegrableOn g' (Ioo 0 b) := hmid.1.mpr hray
  have haray : (fun x : ℝ => d * x + d * a) '' Ioi 0 = Ioi (d * a) := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      have ht0 : (0 : ℝ) < t := ht
      change d * a < d * t + d * a
      linarith [mul_pos hd ht0]
    · intro hx
      refine ⟨(x - d * a) / d, div_pos (sub_pos.mpr hx) hd, ?_⟩
      dsimp only
      field_simp
      ring
  have hamid : (fun x : ℝ => d * x + (-(d * b))) '' Ioo 0 b = Ioo (-(d * b)) 0 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨by linarith [mul_pos hd ht.1], by linarith [mul_lt_mul_of_pos_left ht.2 hd]⟩
    · intro hx
      refine ⟨(x + d * b) / d, ⟨?_, ?_⟩, ?_⟩
      · exact div_pos (by linarith [hx.1]) hd
      · exact (div_lt_iff₀ hd).2 (by linarith [hx.2])
      · dsimp only
        field_simp
        ring
  have hrayKernel (x : ℝ) :
      d * g (d * x + d * a) = (Real.sqrt d)⁻¹ * k x := by
    have heq : freyPeriodCubic a b d (d * x + d * a) =
        d ^ 3 * (x * (x + a) * (x + (a + b))) := by simp [freyPeriodCubic]; ring
    simpa only [g, k, freyRayKernel, heq] using scale_period_kernel hd (x * (x + a) * (x + (a + b)))
  have hmidKernel (x : ℝ) :
      d * g (d * x + (-(d * b))) = (Real.sqrt d)⁻¹ * g' x := by
    have heq : freyPeriodCubic a b d (d * x + (-(d * b))) =
        d ^ 3 * (x * (b - x) * (a + b - x)) := by simp [freyPeriodCubic]; ring
    simpa only [g, g', heq] using scale_period_kernel hd (x * (b - x) * (a + b - x))
  have hU := positiveAffine_substitution (Ioi 0) measurableSet_Ioi g hd (d * a)
  have hM := positiveAffine_substitution (Ioo 0 b) measurableSet_Ioo g hd (-(d * b))
  simp_rw [haray, hrayKernel] at hU
  simp_rw [hamid, hmidKernel] at hM
  have hUg := hU.1.mpr (hray.const_mul (Real.sqrt d)⁻¹)
  have hMg := hM.1.mpr (hg'.const_mul (Real.sqrt d)⁻¹)
  have hdU : Disjoint (Ioo (-(d * b)) 0) (Ioi (d * a)) :=
    disjoint_left.2 fun x hx hy => by linarith [hx.2, show d * a < x from hy, mul_pos hd ha0]
  change (∫ x in {x | 0 < freyPeriodCubic a b d x}, g x) = _
  rw [freyPeriodCubic_pos_set ha0 hb0 hd, setIntegral_union hdU measurableSet_Ioi hMg hUg,
    hM.2, hU.2, integral_const_mul, integral_const_mul, hmid.2]
  ring

/-- Uniform bound for the displayed-model period for either sign of the twist. -/
theorem freyDisplayedPeriod_le {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : d ≠ 0) :
    freyDisplayedPeriod a b d ≤
      2 * (4 + Real.log (a + b)) / Real.sqrt (|d| * (a + b)) := by
  have hbase {a b d : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 0 < d) :
      freyDisplayedPeriod a b d ≤
        2 * (4 + Real.log (a + b)) / Real.sqrt (d * (a + b)) := by
    rw [freyDisplayedPeriod_eq ha hb hd, Real.sqrt_mul hd.le]
    have hc : 1 ≤ a + b := by linarith
    calc
      _ ≤ 2 * (Real.sqrt d)⁻¹ * ((4 + Real.log (a + b)) / Real.sqrt (a + b)) :=
        mul_le_mul_of_nonneg_left (freyRayIntegral_le ha hc).2 (by positivity)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv]; ring
  rcases lt_or_gt_of_ne hd with hneg | hpos
  · have hcubic (x : ℝ) : freyPeriodCubic a b d x = freyPeriodCubic b a (-d) x := by
      simp [freyPeriodCubic]
      ring
    rw [show freyDisplayedPeriod a b d = freyDisplayedPeriod b a (-d) by
      simp only [freyDisplayedPeriod, hcubic], abs_of_neg hneg, add_comm a b]
    exact hbase hb ha (neg_pos.mpr hneg)
  · rw [abs_of_pos hpos]
    exact hbase ha hb hpos

/-- The square of the denominator of the invariant differential in the displayed
Frey twist is four times its factored cubic. -/
theorem freyTwist_eval_Ψ₂Sq (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) (x : ℝ) :
    ((twistAt (freyCurve t) d).val.baseChange ℝ).Ψ₂Sq.eval x =
      4 * freyPeriodCubic t.a t.b d x := by
  rw [← freyTwistIntegralModel_baseChange t d hd]
  simp [WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.baseChange, freyTwistIntegralModel,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, freyPeriodCubic]
  ring

/-- The period integral on a real Weierstrass equation, including both real
components when present. This is the positive-locus integral used in Tau Ceti's
`WeierstrassCurve.realPeriod`. -/
noncomputable def differentialPeriodIntegral (W : WeierstrassCurve ℝ) : ℝ :=
  2 * ∫ x in {x | 0 < W.Ψ₂Sq.eval x}, (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹

theorem differentialPeriodIntegral_freyTwist (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) :
    differentialPeriodIntegral ((twistAt (freyCurve t) d).val.baseChange ℝ) =
      freyDisplayedPeriod t.a t.b d := by
  unfold differentialPeriodIntegral freyDisplayedPeriod
  simp_rw [freyTwist_eval_Ψ₂Sq t d hd]
  have hs : {x : ℝ | 0 < 4 * freyPeriodCubic t.a t.b d x} =
      {x : ℝ | 0 < freyPeriodCubic t.a t.b d x} := by
    ext x
    simp [mul_pos_iff_of_pos_left (show (0 : ℝ) < 4 by norm_num)]
  rw [hs]
  simp_rw [Real.sqrt_mul (show (0 : ℝ) ≤ 4 by norm_num),
    show Real.sqrt (4 : ℝ) = 2 by norm_num, mul_inv, integral_const_mul]
  ring

theorem differentialPeriodIntegral_freyTwist_le (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) :
    differentialPeriodIntegral ((twistAt (freyCurve t) d).val.baseChange ℝ) ≤
      2 * (4 + Real.log (t.c : ℝ)) / Real.sqrt ((d.natAbs : ℝ) * t.c) := by
  have ha : (1 : ℝ) ≤ t.a := by exact_mod_cast (Nat.succ_le_of_lt t.a_pos)
  have hb : (1 : ℝ) ≤ t.b := by exact_mod_cast (Nat.succ_le_of_lt t.b_pos)
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [differentialPeriodIntegral_freyTwist t d hd]
  have h := freyDisplayedPeriod_le ha hb hd₀
  rw [← Nat.cast_add, t.add_eq, ← Int.cast_abs, ← Nat.cast_natAbs] at h
  exact h


open WeierstrassCurve

private lemma eval_Ψ₂Sq_smul (W : WeierstrassCurve ℝ) (C : VariableChange ℝ) (x : ℝ) :
    (C • W).Ψ₂Sq.eval x =
      ((C.u : ℝ)⁻¹) ^ 6 * W.Ψ₂Sq.eval ((C.u : ℝ) ^ 2 * x + C.r) := by
  have hu : (C.u : ℝ) ≠ 0 := C.u.ne_zero
  simp [WeierstrassCurve.Ψ₂Sq, variableChange_b₂, variableChange_b₄, variableChange_b₆,
    Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- The real period integral scales by the absolute value of the change-of-variables
coefficient. -/
theorem differentialPeriodIntegral_smul (W : WeierstrassCurve ℝ) (C : VariableChange ℝ) :
    differentialPeriodIntegral (C • W) = |(C.u : ℝ)| * differentialPeriodIntegral W := by
  let u : ℝ := C.u
  let T : Set ℝ := {x | 0 < (C • W).Ψ₂Sq.eval x}
  let S : Set ℝ := {x | 0 < W.Ψ₂Sq.eval x}
  let F : ℝ → ℝ := fun x => u ^ 2 * x + C.r
  let g : ℝ → ℝ := fun x => (Real.sqrt (W.Ψ₂Sq.eval x))⁻¹
  have hu : u ≠ 0 := C.u.ne_zero
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  have ht : MeasurableSet T := measurableSet_lt measurable_const
    (Polynomial.continuous _).measurable
  have hpoly (x : ℝ) : (C • W).Ψ₂Sq.eval x = u⁻¹ ^ 6 * W.Ψ₂Sq.eval (F x) :=
    eval_Ψ₂Sq_smul W C x
  have hmem (x : ℝ) : x ∈ T ↔ F x ∈ S := by
    change 0 < (C • W).Ψ₂Sq.eval x ↔ 0 < W.Ψ₂Sq.eval (F x)
    have h6 : 0 < u⁻¹ ^ 6 := (by decide : Even 6).pow_pos (inv_ne_zero hu)
    rw [hpoly, mul_pos_iff_of_pos_left h6]
  have himage : F '' T = S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hmem y).mp hy
    · intro hx
      have heq : F ((x - C.r) / u ^ 2) = x := by
        dsimp only [F]
        field_simp
        ring
      refine ⟨(x - C.r) / u ^ 2, (hmem _).mpr ?_, heq⟩
      rwa [heq]
  have hF (x : ℝ) (_ : x ∈ T) : HasDerivWithinAt F (u ^ 2) T x := by
    have h := (((hasDerivAt_id x).const_mul (u ^ 2)).add_const C.r).hasDerivWithinAt (s := T)
    simpa [F] using h
  have hF_inj : InjOn F T := fun _ _ _ _ h => mul_left_cancel₀ hu2.ne' (add_right_cancel h)
  have hjac : (∫ x in S, g x) = ∫ x in T, u ^ 2 * g (F x) := by
    simpa only [himage, abs_of_pos hu2, smul_eq_mul] using
      integral_image_eq_integral_abs_deriv_smul ht hF hF_inj g
  have hpow : u⁻¹ ^ 6 = ((|u| ^ 3)⁻¹) ^ 2 := by
    have habs : |u| ^ 6 = u ^ 6 := (by decide : Even 6).pow_abs _
    rw [inv_pow, inv_pow, ← pow_mul, habs]
  have hkernel (x : ℝ) :
      (Real.sqrt ((C • W).Ψ₂Sq.eval x))⁻¹ = |u| * (u ^ 2 * g (F x)) := by
    rw [hpoly, hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), mul_inv, inv_inv]
    change |u| ^ 3 * g (F x) = _
    rw [pow_succ', sq_abs, mul_assoc]
  change 2 * (∫ x in T, (Real.sqrt ((C • W).Ψ₂Sq.eval x))⁻¹) = |u| * (2 * ∫ x in S, g x)
  rw [setIntegral_congr_fun ht (fun x _ => hkernel x), integral_const_mul, ← hjac]
  ring

theorem differentialPeriodIntegral_nonneg (W : WeierstrassCurve ℝ) :
    0 ≤ differentialPeriodIntegral W := by
  unfold differentialPeriodIntegral
  exact mul_nonneg (by norm_num)
    (integral_nonneg fun x => inv_nonneg.mpr (Real.sqrt_nonneg _))

/-- Choose an integral equation achieving the least absolute discriminant. -/
noncomputable def leastDiscriminantIntegralModel (E : RationalCurve) : WeierstrassCurve ℤ :=
  (leastIntegralDiscriminant_mem E).choose

theorem leastDiscriminantIntegralModel_spec (E : RationalCurve) :
    ∃ C : VariableChange ℚ, C • E.val = (leastDiscriminantIntegralModel E).baseChange ℚ ∧
      (leastDiscriminantIntegralModel E).Δ.natAbs = leastIntegralDiscriminant E :=
  (leastIntegralDiscriminant_mem E).choose_spec

/-- The invariant differential integral of a least-discriminant integral equation. -/
noncomputable def minimalDifferentialPeriod (E : RationalCurve) : ℝ :=
  differentialPeriodIntegral ((leastDiscriminantIntegralModel E).baseChange ℝ)

theorem minimalDifferentialPeriod_nonneg (E : RationalCurve) :
    0 ≤ minimalDifferentialPeriod E :=
  differentialPeriodIntegral_nonneg _

/-- The two-adic scaling estimate transfers the displayed Frey period bound to
the invariant differential on a least-discriminant integral equation. -/
theorem minimalDifferentialPeriod_freyTwist_le (t : AbcTriple) (d : ℤ) (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) :
    minimalDifferentialPeriod (twistAt (freyCurve t) d) ≤
      4 * (4 + Real.log (t.c : ℝ)) / Real.sqrt ((d.natAbs : ℝ) * t.c) := by
  let E := twistAt (freyCurve t) d
  let V := leastDiscriminantIntegralModel E
  obtain ⟨C, hC, _⟩ := leastDiscriminantIntegralModel_spec E
  have hC' : C • (freyTwistIntegralModel t d).baseChange ℚ = V.baseChange ℚ := by
    rw [freyTwistIntegralModel_baseChange t d hd]
    exact hC
  have hscale : |((C.u : ℚ) : ℝ)| ≤ 2 := by
    exact_mod_cast freyTwist_integral_change_scale_le_two t d hd hs C V hC'
  let φ : ℚ →+* ℝ := algebraMap ℚ ℝ
  have hCR : (C.map φ) • (E.val.baseChange ℝ) = V.baseChange ℝ := by
    rw [baseChange, map_variableChange, hC, baseChange, map_map]
    rfl
  change differentialPeriodIntegral (V.baseChange ℝ) ≤ _
  rw [← hCR, differentialPeriodIntegral_smul]
  change |((C.u : ℚ) : ℝ)| * differentialPeriodIntegral (E.val.baseChange ℝ) ≤ _
  calc
    _ ≤ 2 * differentialPeriodIntegral (E.val.baseChange ℝ) :=
      mul_le_mul_of_nonneg_right hscale (differentialPeriodIntegral_nonneg _)
    _ ≤ 2 * (2 * (4 + Real.log (t.c : ℝ)) / Real.sqrt ((d.natAbs : ℝ) * t.c)) :=
      mul_le_mul_of_nonneg_left (differentialPeriodIntegral_freyTwist_le t d hd) (by norm_num)
    _ = _ := by ring

/-- Uniform Frey period estimate in the form used for the arithmetic reduction. -/
theorem minimalDifferentialPeriod_freyTwist_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (d : ℤ), d ≠ 0 → Squarefree d.natAbs →
      minimalDifferentialPeriod (twistAt (freyCurve t) d) ≤
        C * Real.log (2 * (t.c : ℝ)) / ((d.natAbs : ℝ) * (t.c : ℝ)) ^ (1 / 2 : ℝ) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 * (4 / Real.log 2 + 1), by positivity, ?_⟩
  intro t d hd hs
  have hc : (1 : ℝ) ≤ t.c := by exact_mod_cast (Nat.succ_le_of_lt t.c_pos)
  have hc0 := zero_lt_one.trans_le hc
  have h₁ := Real.log_le_log hc0 (show (t.c : ℝ) ≤ 2 * t.c by linarith)
  have h₂ := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ 2 * t.c by linarith)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (show (0 : ℝ) ≤ 4 / Real.log 2 by positivity)
  rw [div_mul_cancel₀ _ hl2.ne'] at h₃
  rw [← Real.sqrt_eq_rpow]
  refine (minimalDifferentialPeriod_freyTwist_le t d hd hs).trans
    (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc
    _ ≤ 4 * (4 / Real.log 2 * Real.log (2 * (t.c : ℝ)) + Real.log (2 * (t.c : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₃ h₁) (by norm_num)
    _ = _ := by ring


end
end AbcLFunctions
