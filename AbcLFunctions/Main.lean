import AbcLFunctions.CentralStrip
import AbcLFunctions.ContourDecay
import AbcLFunctions.ContourShift
import AbcLFunctions.ControlledEulerBounds
import AbcLFunctions.DivisorMajorant
import AbcLFunctions.EulerRestoration
import AbcLFunctions.FreyReduction
import AbcLFunctions.InitialSeries
import AbcLFunctions.LocalWeights
import AbcLFunctions.MellinEstimate
import AbcLFunctions.MellinInversion
import AbcLFunctions.MomentCutoff
import AbcLFunctions.MomentMass
import AbcLFunctions.ResidueAssembly
import AbcLFunctions.ResidueEstimate
import AbcLFunctions.SmallFrey

/-! The conditional proof of abc, from the analytic inputs and the Frey curve estimates. -/

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace AbcLFunctions

noncomputable section

/-- Analytic inputs for the concrete first moment in §§3.1–3.3. -/
structure FirstMomentInputs {I : CurveInvariants} (D : DoubleDirichlet I) where
  residue : RationalCurve → ℝ
  residue_classes : ∀ E, CentralResidueClassData D E (residue E : ℂ)
  incomplete_compact_growth : ∀ E A, 0 < A → ∃ C κ : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
    (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ A → ∀ d, TwistAdmissible (I.conductor E) d →
    ‖D.inputs.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ κ
  finite_order : CentralFiniteOrder D

set_option maxHeartbeats 1000000 in
/-- Move the first-moment integration line from absolute convergence to 1/2. -/
theorem FirstMomentInputs.shifted_contour {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D) {θ : ℝ} (hLindelof : LindelofBound D θ)
    (E : RationalCurve) (X : ℝ) (hX : 0 < X) :
    (((smoothedMoment D momentCutoff momentCutoff_nonneg
      (correction_nonneg_of_seriesIndex D.inputs)).value
      D.inputs.incompleteCentral E X - M.residue E * X : ℝ) : ℂ) =
      criticalMellinIntegral (fun t => D.Z E (1 / 2) (criticalLine t))
        (fun t => smoothingMellin momentCutoff (criticalLine t)) X := by
  obtain ⟨C, κ, hC, hcompact⟩ := M.incomplete_compact_growth E 1 zero_lt_one
  have hc := hcompact (1 / 2 : ℂ) (by norm_num) (by norm_num [norm_div])
  obtain ⟨B₀, hfar⟩ := central_far_right_of_uniform_twist_bounds D E
    (M.incomplete_compact_growth E)
  let b : ℝ := max B₀ (max 1 (κ + 1)) + 1
  have hbgt : max B₀ (max 1 (κ + 1)) < b := lt_add_of_pos_right _ zero_lt_one
  have hbfar : B₀ < b := (le_max_left _ _).trans_lt hbgt
  have hb1 : 1 < b := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbgt
  have hbκ : κ + 1 < b := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hbgt
  have hbhalf : (1 / 2 : ℝ) ≤ b := (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hb1.le
  let Z := D.Z E (1 / 2)
  let f : ℝ → ℂ := fun x => momentCutoff x
  let V : ℂ → ℂ := fun w => (X : ℂ) ^ w
  let K : ℂ → ℂ := fun w => mellin f w * V w
  let F : ℂ → ℂ := fun w => Z w * mellin f w * V w
  let ρ : ℂ := M.residue E
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x => Complex.ofRealCLM (momentCutoff x))
    exact Complex.ofRealCLM.contDiff.comp momentCutoff_smooth
  have hs : Function.support f ⊆ Icc (1 : ℝ) 2 := by
    intro x hx
    by_contra hnot
    exact hx (by simp [f, momentCutoff_support x (fun hx' => hnot (Ioo_subset_Icc_self hx'))])
  have hV : Differentiable ℂ V := by
    dsimp only [V]
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne')]
    fun_prop
  have hK : Differentiable ℂ K :=
    (mellin_differentiable_of_supported hf.continuous hs).mul hV
  have hK₁ : K 1 = (X : ℂ) := by
    change mellin (fun x => (momentCutoff x : ℂ)) 1 * (X : ℂ) ^ (1 : ℂ) = _
    rw [mellin_ofReal_one, integral_complex_ofReal, momentCutoff_integral,
      Complex.ofReal_one, one_mul, Complex.cpow_one]
  obtain ⟨H, hH, hdecomp⟩ := D.central_laurent E ρ (M.residue_classes E).tendsto
  let G := fun w : ℂ => H w * K w + ρ * dslope K 1 w
  have hGanalytic : AnalyticOnNhd ℂ G ({0}ᶜ : Set ℂ) := by
    intro w hw
    exact ((hH w hw).mul (hK.analyticAt w)).add
      (analyticAt_const.mul ((hK.analyticAt w).dslope 1))
  have hG : DifferentiableOn ℂ G {w : ℂ | w.re ∈ Icc (1 / 2 : ℝ) b} := by
    intro w hw
    have hwp : 0 < w.re := lt_of_lt_of_le (by norm_num) hw.1
    have hw0 : w ≠ 0 := fun hz => by simp [hz] at hwp
    exact (hGanalytic w hw0).differentiableAt.differentiableWithinAt
  have hrelation (w : ℂ) (hw : w.re ∈ Icc (1 / 2 : ℝ) b)
      (hw1 : w ≠ ((1 : ℝ) : ℂ)) : F w = G w + (ρ * X) / (w - ((1 : ℝ) : ℂ)) := by
    have hwp : 0 < w.re := lt_of_lt_of_le (by norm_num) hw.1
    have hw0 : w ≠ 0 := fun hz => by simp [hz] at hwp
    have hw1' : w ≠ (1 : ℂ) := by simpa using hw1
    change Z w * mellin f w * V w = _
    rw [mul_assoc]
    change D.Z E (1 / 2) w * K w = H w * K w + ρ * dslope K 1 w + _
    rw [hdecomp w hw0 hw1', dslope_of_ne K hw1', slope_def_field, hK₁, Complex.ofReal_one]
    field_simp
    ring
  obtain ⟨B, hB, htail⟩ := mellin_weighted_tail_bound hX hf hs
    (D.strip_growth_of_finite_order hLindelof M.incomplete_compact_growth M.finite_order E b hb1)
  have hline (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) b) (hx1 : x ≠ 1) :
      Integrable (fun t : ℝ => F ⟨x, t⟩) := by
    have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num) hx.1).ne'
    have hmk : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) := by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    have hline_cont : Continuous (fun t : ℝ => F ⟨x, t⟩) := by
      have heq : (fun t : ℝ => F ⟨x, t⟩) =
          fun t => G ⟨x, t⟩ + (ρ * X) / ((⟨x, t⟩ : ℂ) - ((1 : ℝ) : ℂ)) := by
        funext t
        exact hrelation _ hx (fun h => hx1 (congrArg Complex.re h))
      rw [heq]
      have hcG : Continuous (fun t : ℝ => G ⟨x, t⟩) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hGAt := (hGanalytic (⟨x, t⟩ : ℂ) (fun h => hx0 (congrArg Complex.re h))).continuousAt
        exact hGAt.comp hmk.continuousAt
      exact hcG.add (continuous_const.div (hmk.sub continuous_const)
        (fun t => sub_ne_zero.mpr fun h => hx1 (congrArg Complex.re h)))
    exact integrable_of_continuous_inv_sq_tail hline_cont hB (fun t ht => htail ⟨x, t⟩ hx ht)
  have hL := hline (1 / 2) ⟨le_rfl, hbhalf⟩ (by norm_num)
  have hR := hline b ⟨hbhalf, le_rfl⟩ hb1.ne'
  have hshift := contourShift_one_real_pole (F := F) (G := G) (r := 1) (res := ρ * X)
    (by norm_num) hb1 hG hrelation hL hR (strip_decay_of_inv_sq_tail htail)
  have habs := centralTermsSummable_of_convexity D.inputs E hC hc (b : ℂ)
    (by simpa using hb1.le) (by simpa using hbκ)
  have hseries (t : ℝ) := hfar (⟨b, t⟩ : ℂ) hbfar
  have hstart := smoothedMoment_eq_initialMellin D E b hX momentCutoff_nonneg
    momentCutoff_smooth momentCutoff_support habs hseries
  let S : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hS : S * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    have hr : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show S = ((1 / (2 * Real.pi) : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hr, Complex.ofReal_one]
  have hscaled := congrArg (fun z : ℂ => S * z) hshift
  change S * ((∫ t : ℝ, F ⟨b, t⟩) - (∫ t : ℝ, F ⟨1 / 2, t⟩)) =
    S * (((2 * Real.pi : ℝ) : ℂ) * (ρ * X)) at hscaled
  rw [mul_sub, ← mul_assoc, hS, one_mul] at hscaled
  rw [Complex.ofReal_sub, Complex.ofReal_mul, hstart]
  change S * (∫ t : ℝ, F ⟨b, t⟩) - ρ * (X : ℂ) = S * (∫ t : ℝ, F ⟨1 / 2, t⟩)
  linear_combination hscaled

/-- The weight bound (3.5), from the actual central correction coefficients. -/
theorem momentCutoff_mass_bound {I : CurveInvariants} {D : DoubleDirichlet I} :
    ∃ C : ℝ, 0 < C ∧ ∀ E X, 0 < X →
      ∑ i ∈ smoothedIndices (I.conductor E) X, smoothedWeight D momentCutoff E X i ≤ C * X := by
  have hbdd : BddAbove (momentCutoff '' Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.bddAbove_image momentCutoff_smooth.continuous.continuousOn
  obtain ⟨b, hb⟩ := hbdd
  let H : ℝ := max 1 b
  have hH : 0 ≤ H := zero_le_one.trans (le_max_left _ _)
  have hs (x : ℝ) : momentCutoff x ≤ H := by
    by_cases hx : x ∈ Set.Icc (1 : ℝ) 2
    · exact (hb ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · rw [momentCutoff_support x (fun hx' => hx (Set.Ioo_subset_Icc_self hx'))]
      exact hH
  let P := fun m : ℕ => (m.divisors.card : ℝ) ^ (5 : ℕ)
  let C : ℝ := max 1 (2 * H * ∑' m : ℕ, P m / (m : ℝ) ^ (2 : ℕ))
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun E X hX => ?_⟩
  have hmass := sum_twistWeights_le (smoothedIndices (I.conductor E) X)
    (smoothedWeight D momentCutoff E X) P hX hH (fun m => by dsimp [P]; positivity)
    (fun i hi => by
      have h := mem_smoothedIndices_iff.mp hi
      exact ⟨h.1.1.1, h.1.2.1, h.2⟩)
    (fun i hi => by
      have h := (mem_smoothedIndices_iff.mp hi).1
      have hcorr := (correction_bounds_of_seriesIndex D.inputs E h).2
      unfold smoothedWeight
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [mul_comm H (P i.2)]
      exact mul_le_mul hcorr (hs _) (momentCutoff_nonneg _) (by dsimp [P]; positivity))
    summable_divisorCard_pow_five_div_sq
  exact hmass.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hX.le)

/-- Theorem 3.1 with the conductor loss from §4.2. The quantitative first-moment error
is obtained from the Lindelöf bound and the shifted contour identity. -/
theorem theorem3_1_for_family_with_loss_of_residue_lower {ι : Type*} {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D) (curve : ι → RationalCurve)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ i,
      c * (I.conductor (curve i) : ℝ)^(-δ) ≤ M.residue (curve i))
    {θ : ℝ} (hLindelof : LindelofBound D θ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ i, ∃ d, TwistAdmissible (I.conductor (curve i)) d ∧
        (d.natAbs : ℝ) ≤ C * (I.conductor (curve i) : ℝ) ^ (2 * θ + η) ∧
        B * (I.conductor (curve i) : ℝ) ^ (-η) ≤ I.centralValue (twistAt (curve i) d) := by
  let moment := smoothedMoment D momentCutoff momentCutoff_nonneg
    (correction_nonneg_of_seriesIndex D.inputs)
  let familyMoment : TwistMoment (fun i => I.conductor (curve i)) :=
    ⟨fun i => moment.indices (curve i), fun i => moment.weight (curve i),
      fun i => moment.weight_nonneg (curve i), fun i => moment.weight_support (curve i)⟩
  have herror := mellinError_of_lindelof I.conductor
    (fun E t => D.Z E (1 / 2) (criticalLine t))
    (fun t => smoothingMellin momentCutoff (criticalLine t))
    (moment.value D.inputs.incompleteCentral) M.residue θ
    (integrable_smoothingMellin_weight momentCutoff_smooth momentCutoff_support)
    (M.shifted_contour hLindelof) hLindelof
  have hlocal (δ : ℝ) (hδ : 0 < δ) : ∃ F : ℝ, 0 < F ∧ ∀ E d,
      TwistAdmissible (I.conductor E) d →
      F * (I.conductor E : ℝ) ^ (-δ) ≤
        rationalCanonicalOmittedEulerProduct (twistAt E d) (2 * I.conductor E) := by
    obtain ⟨F, hF, hbound⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower hδ
    exact ⟨F, hF, fun E d _ => hbound (twistAt E d) (I.conductor E) (I.conductor_pos E)⟩
  refine smallTwists_of_moment_with_loss (fun i => I.conductor_pos (curve i))
    (L₀ := fun i => D.inputs.incompleteCentral (curve i))
    (localProduct := fun i d =>
      rationalCanonicalOmittedEulerProduct (twistAt (curve i) d) (2 * I.conductor (curve i))) familyMoment
    ?_ lower ?_ ?_ ?_
  · obtain ⟨W, hW, hbound⟩ := momentCutoff_mass_bound (D := D)
    exact ⟨W, hW, fun i => hbound (curve i)⟩
  · intro δ hδ
    obtain ⟨K, hK, hbound⟩ := herror δ hδ
    exact ⟨K, hK, fun i => hbound (curve i)⟩
  · intro δ hδ
    obtain ⟨F, hF, hbound⟩ := hlocal δ hδ
    exact ⟨F, hF, fun i => hbound (curve i)⟩
  · exact fun i d hd => rational_restoreEuler D.inputs (curve i) hd

/-- Apply the lower bound obtained from the finite set of small-conductor values. -/
theorem theorem3_1_for_family_with_loss {ι : Type*} {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D) (curve : ι → RationalCurve)
    (R : SymmetricSquareResidueData (fun i => I.conductor (curve i)) (fun i => M.residue (curve i)))
    {θ : ℝ} (hLindelof : LindelofBound D θ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ i, ∃ d, TwistAdmissible (I.conductor (curve i)) d ∧
        (d.natAbs : ℝ) ≤ C * (I.conductor (curve i) : ℝ) ^ (2 * θ + η) ∧
        B * (I.conductor (curve i) : ℝ) ^ (-η) ≤ I.centralValue (twistAt (curve i) d) :=
  theorem3_1_for_family_with_loss_of_residue_lower M curve
    (R.uniform_lower fun i => I.conductor_pos (curve i)) hLindelof

/-- Theorem 3.1 for the bound in Hypothesis 1.2. -/
theorem theorem3_1 {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D) (R : SymmetricSquareResidueData I.conductor M.residue)
    (hLindelof : Hypothesis12 D) :
    HasUniformTwistBounds I.conductor (fun E d => I.centralValue (twistAt E d)) := by
  simpa only [HasUniformTwistBounds, mul_zero, zero_add] using
    theorem3_1_for_family_with_loss M (fun E => E) R hLindelof

/-- The small-conductor case on the Frey family reduces to six triples, up to
interchanging the two summands. -/
def freySymmetricSquareResidueData {I : CurveInvariants} {κ : RationalCurve → ℝ}
    (R : SymmetricSquareLocalData (fun t => I.conductor (freyCurve t)) (fun t => κ (freyCurve t)))
    (hN : ∀ t, 0 < R.adjConductor t) (hdiv : ∀ t, t.oddRadical ^ 2 ∣ R.adjConductor t) :
    SymmetricSquareResidueData (fun t => I.conductor (freyCurve t)) (fun t => κ (freyCurve t)) where
  toSymmetricSquareLocalData := R
  small_values_finite := by
    have h := AbcTriple.finite_smallFreyTriples_of_oddRadical_sq_dvd R.adjConductor hN hdiv
    exact h.image R.adjValue

/-- Equation (4.3) follows from (4.2), rank-zero BSD and Goldfeld–Szpiro, given the
analytic and arithmetic inputs listed above. -/
theorem abc_with_conductor_loss {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D)
    (R : SymmetricSquareLocalData (fun t => I.conductor (freyCurve t)) (fun t => M.residue (freyCurve t)))
    (hAdj : ∀ t, 0 < R.adjConductor t)
    (hOddAdj : ∀ t p, p ∈ (t.a * t.b * t.c).primeFactors.erase 2 → p ^ 2 ∣ R.adjConductor t)
    (hFrey : FreyEstimates I) (hBSD : I.Hypothesis11)
    {θ : ℝ} (hθ : 0 ≤ θ) (hLindelof : LindelofBound D θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ t : AbcTriple, (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (1 + 2 * θ + ε) :=
  (freyArithmetic I).abc_bound hFrey.toArithmetic hθ
    (freyTwistBounds_of_smallTwists hBSD θ (theorem3_1_for_family_with_loss M freyCurve
      (freySymmetricSquareResidueData R hAdj (fun t => t.oddRadical_sq_dvd_of_local (hOddAdj t))) hLindelof))

/-- The proof of Theorem 1.3 with the infrastructure from §§2–4 passed explicitly. -/
theorem theorem1_3 {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D)
    (R : SymmetricSquareLocalData (fun t => I.conductor (freyCurve t)) (fun t => M.residue (freyCurve t)))
    (hAdj : ∀ t, 0 < R.adjConductor t)
    (hOddAdj : ∀ t p, p ∈ (t.a * t.b * t.c).primeFactors.erase 2 → p ^ 2 ∣ R.adjConductor t)
    (hFrey : FreyEstimates I)
    (hBSD : I.Hypothesis11) (hLindelof : Hypothesis12 D) : AbcConjecture := by
  simpa only [AbcConjecture, mul_zero, add_zero] using
    abc_with_conductor_loss M R hAdj hOddAdj hFrey hBSD (θ := 0) le_rfl hLindelof

end
end AbcLFunctions
