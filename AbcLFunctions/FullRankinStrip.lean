/-
The change of measure below is adapted from the Tau Ceti contributors'
Petersson/RankinSelberg.lean, revision c1a54cd66fac (Apache 2.0).
-/
import AbcLFunctions.FullRankinMellin
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! The hyperbolic strip integral on the actual weight-two form, in the
normalization of the Rankin--Selberg unfolding theorem. -/

namespace AbcLFunctions.TateLevelFrickeForms
open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped ENNReal NNReal Topology
noncomputable section

private theorem measurable_from_complex : Measurable UpperHalfPlane.ofComplex := by
  classical
  apply measurableEmbedding_coe.measurable_comp_iff.mp
  have h : UpperHalfPlane.coe ∘ ofComplex =
      {w : ℂ | 0 < w.im}.piecewise id (fun _ => ((Classical.choice inferInstance : ℍ) : ℂ)) := by
    funext w
    by_cases hw : 0 < w.im <;> simp [ofComplex_apply_eq_ite,hw]
  rw [h]
  exact measurable_id.piecewise (isOpen_lt continuous_const Complex.continuous_im).measurableSet measurable_const

private def strip := {z : ℍ | z.re ∈ Ico (0:ℝ) 1}
private theorem measurable_strip : MeasurableSet strip := measurableSet_Ico.preimage continuous_re.measurable

private def row (F : TateLevelFrickeForms) (E : RationalCurve) (y : ℝ) : ℝ :=
  ∫ x in Ico (0:ℝ) 1, ‖F.form E (ofComplex ((x:ℂ)+(y:ℂ)*Complex.I))‖^2

private theorem row_measurable (F : TateLevelFrickeForms) (E : RationalCurve) :
    Measurable (row F E) := by
  have h : Measurable (fun p : ℝ × ℝ => (p.2:ℂ)+(p.1:ℂ)*Complex.I) := by fun_prop
  exact (((ModularFormClass.continuous (F.form E)).measurable.comp (measurable_from_complex.comp h)).norm.pow_const 2
    |>.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ico (0:ℝ) 1))).measurable

private theorem row_eq (F : TateLevelFrickeForms) (E : RationalCurve) {y : ℝ} (hy : 0 < y) :
    row F E y = F.horizontalMeanSquare E y := by
  unfold row horizontalMeanSquare
  rw [dite_eq_left hy,intervalIntegral.integral_of_le zero_le_one,Measure.restrict_congr_set Ico_ae_eq_Ioc]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only
  rw [ofComplex_apply_of_im_pos (by simpa using hy : 0 < ((x:ℂ)+(y:ℂ)*Complex.I).im)]
  rfl

private theorem strip_lintegral (F : TateLevelFrickeForms) (E : RationalCurve) (s : ℝ) :
    ∫⁻ τ in strip, ENNReal.ofReal (‖F.form E τ‖^2*τ.im^2*τ.im^s) =
      ∫⁻ y in Ioi (0:ℝ), ENNReal.ofReal (row F E y * y^s) := by
  let f := F.form E
  let G (w : ℂ) := ENNReal.ofReal (‖f (ofComplex w)‖^2 * (ofComplex w).im^s)
  let K (τ : ℍ) := ‖f τ‖^2*τ.im^2*τ.im^s
  have hpow : Continuous (fun τ : ℍ => τ.im^s) := continuous_im.rpow continuous_const fun τ => Or.inl τ.im_pos.ne'
  have hcont : Continuous K := (((ModularFormClass.continuous f).norm.pow 2).mul (continuous_im.pow 2)).mul hpow
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((((ModularFormClass.continuous f).norm.pow 2).mul hpow).measurable.comp measurable_from_complex)
  have hd : Measurable fun z : ℍ => (((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2 : ℝ≥0) : ℝ≥0∞) := by fun_prop
  have hm : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) :=
    ⟨UpperHalfPlane.measurable_coe,by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
  have hx : (UpperHalfPlane.coe '' strip) =
      Complex.measurableEquivRealProd ⁻¹' (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)) := by
    ext w
    exact ⟨fun ⟨τ,hτ,he⟩ => he ▸ ⟨hτ,τ.im_pos⟩,fun ⟨hr,hi⟩ => ⟨⟨w,hi⟩,hr,rfl⟩⟩
  have he : (∫⁻ τ in strip, ENNReal.ofReal (K τ)) =
      ∫⁻ y in Ioi (0:ℝ), ∫⁻ x in Ico (0:ℝ) 1, G (Complex.measurableEquivRealProd.symm (x,y)) := by
    have hK : Measurable fun τ => ENNReal.ofReal (K τ) := ENNReal.measurable_ofReal.comp hcont.measurable
    rw [UpperHalfPlane.volume_def,setLIntegral_withDensity_eq_setLIntegral_mul _ hd
      hK measurable_strip]
    simp_rw [Pi.mul_apply,show ∀ τ : ℍ,
        (((1 / NNReal.mk τ.im τ.im_pos.le : ℝ≥0)^2 : ℝ≥0) : ℝ≥0∞)*ENNReal.ofReal (K τ) =
        G τ from fun τ => by
      have hn : 0 ≤ (τ.im^2)⁻¹ := by positivity
      rw [show (((1/NNReal.mk τ.im τ.im_pos.le : ℝ≥0)^2:ℝ≥0):ℝ≥0∞) = ENNReal.ofReal ((τ.im^2)⁻¹) by
        rw [ENNReal.ofReal_eq_coe_nnreal hn]; congr 1; ext; simp [one_div,inv_pow],← ENNReal.ofReal_mul hn]
      simp only [G,K,ofComplex_apply]
      congr 1
      field_simp [τ.im_ne_zero]]
    rw [hm.setLIntegral_comp_emb UpperHalfPlane.measurableEmbedding_coe G strip,
      Measure.restrict_restrict' UpperHalfPlane.measurableEmbedding_coe.measurableSet_range,
      inter_eq_self_of_subset_left (image_subset_range _ _),hx]
    have ht := Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding (fun p : ℝ × ℝ => G (Complex.measurableEquivRealProd.symm p))
      (Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ))
    simp only [MeasurableEquiv.symm_apply_apply] at ht
    rw [ht,Measure.volume_eq_prod]
    exact setLIntegral_prod_symm _ (hG.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable
  apply he.trans
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  let pt (x : ℝ) : ℍ := ⟨(x:ℂ)+(y:ℂ)*Complex.I,by simpa using (show 0 < y from hy)⟩
  have hpt (x : ℝ) : Complex.measurableEquivRealProd.symm (x,y) = (pt x:ℂ) := by
    rw [Complex.measurableEquivRealProd_symm_apply]
    apply Complex.ext <;> simp [pt]
  have hcont' : Continuous fun x => f (pt x) := (ModularFormClass.continuous f).comp
    (continuous_induced_rng.mpr (Complex.continuous_ofReal.add continuous_const))
  have hmline : Measurable fun x => ENNReal.ofReal (‖f (pt x)‖^2) :=
    ENNReal.measurable_ofReal.comp (hcont'.measurable.norm.pow_const 2)
  have hint : IntegrableOn (fun x : ℝ => ‖f (pt x)‖^2) (Ioc (0:ℝ) 1) :=
    (hcont'.norm.pow 2).integrableOn_Ioc
  simp_rw [hpt,G,ofComplex_apply,show ∀ x, (pt x).im = y from fun x => by simp [pt],
    ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_mul_const _ hmline,
    Measure.restrict_congr_set Ico_ae_eq_Ioc,← ofReal_integral_eq_lintegral_ofReal
      hint (ae_of_all _ fun _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (integral_nonneg fun _ => sq_nonneg _),row_eq F E hy]
  rw [horizontalMeanSquare,dite_eq_left (show 0 < y from hy),intervalIntegral.integral_of_le zero_le_one]
  rfl

/-- Hyperbolic area on the width-one strip, with the exact residue of the
complete squared-coefficient series. The limit is taken over real s > 1. -/
theorem tendsto_fullRankinStrip (F : TateLevelFrickeForms) (E : RationalCurve) :
    Tendsto (fun s : ℝ => (s-1) * ∫ τ in {z : ℍ | z.re ∈ Ico (0:ℝ) 1},
      ‖F.form E τ‖^2*τ.im^2*τ.im^s) (𝓝[>] 1) (𝓝 (F.fullRankinResidue E/(16*Real.pi^2))) := by
  have hreal (s : ℝ) :
      (∫ τ in strip, ‖F.form E τ‖^2*τ.im^2*τ.im^s) =
      ∫ y in Ioi (0:ℝ), row F E y * y^s := by
    have hcont : Continuous fun τ : ℍ => ‖F.form E τ‖^2*τ.im^2*τ.im^s :=
      ((((ModularFormClass.continuous (F.form E)).norm.pow 2).mul (continuous_im.pow 2)).mul
        (continuous_im.rpow continuous_const (fun τ => Or.inl τ.im_pos.ne')))
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun τ => by positivity) hcont.aestronglyMeasurable,
      strip_lintegral]
    symm
    exact integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun y hy => mul_nonneg (integral_nonneg fun _ => sq_nonneg _) (Real.rpow_nonneg hy.le _)))
      ((row_measurable F E).mul (measurable_id.pow_const s)).aestronglyMeasurable
  have hm (s : ℝ) : mellin (fun y => (F.horizontalMeanSquare E y:ℂ)) ((s:ℂ)+1) =
      ((∫ y in Ioi (0:ℝ), row F E y * y^s : ℝ):ℂ) := by
    rw [mellin,← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    dsimp only
    rw [add_sub_cancel_right,ofReal_mul,Complex.ofReal_cpow hy.le,row_eq F E hy,smul_eq_mul,mul_comm]
  have ht : Tendsto (fun s : ℝ => (s:ℂ)) (𝓝[>] 1) (𝓝[{z : ℂ | 1 < z.re}] 1) :=
    continuous_ofReal.continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ hs => hs)
  have H := Complex.continuous_re.continuousAt.tendsto.comp ((F.tendsto_mellin_horizontalMeanSquare E).comp ht)
  change Tendsto (fun x : ℝ => (((x:ℂ)-1)*mellin (fun y => (F.horizontalMeanSquare E y:ℂ)) ((x:ℂ)+1)).re)
    _ (𝓝 (((F.fullRankinResidue E:ℂ)/(16*(Real.pi:ℂ)^2)).re)) at H
  simp only [hm,← hreal] at H
  simp only [← ofReal_one,← ofReal_sub,← ofReal_mul,ofReal_re,
    ← ofReal_pow,← ofReal_ofNat,← ofReal_div] at H
  exact H

end
end AbcLFunctions.TateLevelFrickeForms
