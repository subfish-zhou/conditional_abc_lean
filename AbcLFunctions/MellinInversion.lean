import AbcLFunctions.DivisorMajorant
import AbcLFunctions.LocalWeights
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MellinInversion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Mellin inversion and interchange with the absolutely convergent Dirichlet series in §3.3. -/

open MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace AbcLFunctions

noncomputable section

/-- A continuous weight supported in `(1,2)` has an absolutely convergent Mellin
transform on every vertical line. -/
theorem smoothing_mellinConvergent {h : ℝ → ℝ} (hcont : Continuous h)
    (hsupport : ∀ x, x ∉ Ioo (1 : ℝ) 2 → h x = 0) (s : ℂ) :
    MellinConvergent (fun x => (h x : ℂ)) s := by
  let f : ℝ → ℂ := fun x => (x : ℂ) ^ (s - 1) * (h x : ℂ)
  have hpow : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s - 1)) (Icc 1 2) := by
    intro x hx
    exact (Complex.continuousAt_ofReal_cpow_const x (s - 1)
      (Or.inr (zero_lt_one.trans_le hx.1).ne')).continuousWithinAt
  have hi : Integrable (Set.indicator (Icc 1 2) f) :=
    ((hpow.mul (Complex.continuous_ofReal.comp hcont).continuousOn).integrableOn_compact
      isCompact_Icc).integrable_indicator measurableSet_Icc
  have heq : Set.indicator (Icc 1 2) f = f := by
    funext x
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · simp [hx]
    · simp [hx, f, hsupport x (fun h' => hx (Ioo_subset_Icc_self h'))]
  rw [heq] at hi
  exact hi.integrableOn

/-- The Mellin transform on any fixed vertical line is integrable for a smooth
weight supported in `(1,2)`. -/
theorem smoothing_verticalIntegrable {h : ℝ → ℝ}
    (hsmooth : ContDiff ℝ ∞ h) (hsupport : ∀ x, x ∉ Ioo (1 : ℝ) 2 → h x = 0)
    (σ : ℝ) : Complex.VerticalIntegrable (mellin (fun x => (h x : ℂ))) σ := by
  let g : ℝ → ℂ := fun u => Real.exp (-σ * u) • (h (Real.exp (-u)) : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun u : ℝ =>
      Real.exp (-σ * u) • Complex.ofRealCLM (h (Real.exp (-u))))
    fun_prop
  have hg_support : HasCompactSupport g := by
    apply HasCompactSupport.intro' (K := Icc (-Real.log 2) 0) isCompact_Icc isClosed_Icc
    intro u hu
    have hun : Real.exp (-u) ∉ Ioo (1 : ℝ) 2 := by
      intro hexp
      have hl := Real.strictMonoOn_log (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
        (mem_Ioi.mpr (Real.exp_pos (-u))) hexp.1
      have hr := Real.strictMonoOn_log (mem_Ioi.mpr (Real.exp_pos (-u)))
        (mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) hexp.2
      rw [Real.log_one, Real.log_exp] at hl
      rw [Real.log_exp] at hr
      exact hu ⟨by linarith, by linarith⟩
    simp [g, hsupport _ hun]
  let G : 𝓢(ℝ, ℂ) := hg_support.toSchwartzMap hg_smooth
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let e : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv
  let F : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e (𝓕 G)
  have hM (t : ℝ) : mellin (fun x => (h x : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) = F t := by
    rw [mellin_eq_fourier]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero,
      mul_one, sub_self, add_zero, zero_add]
    change (𝓕 g) (t / (2 * Real.pi)) = (𝓕 G) (c * t)
    rw [SchwartzMap.fourier_coe]
    change (𝓕 g) (t / (2 * Real.pi)) = (𝓕 g) (c * t)
    simp [c, div_eq_mul_inv, mul_comm]
  unfold Complex.VerticalIntegrable
  simp_rw [hM]
  exact F.integrable

private theorem divided_cpow_neg {x X : ℝ} (hx : 0 < x) (hX : 0 < X) (s : ℂ) :
    ((x / X : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ (-s) * (X : ℂ) ^ s := by
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hx.le hX.le, Complex.cpow_neg (X : ℂ),
    div_inv_eq_mul]

/-- Mellin inversion for a Dirichlet series with absolutely summable coefficients
on the integration line. The interchange is justified by the integrable product
of the absolute coefficient sum and the Mellin transform of the weight. -/
theorem smoothedDirichlet_mellin {ι : Type*} [Countable ι] (a : ι → ℂ) (n : ι → ℝ)
    (hn : ∀ i, 0 < n i) (σ : ℝ) {X : ℝ} (hX : 0 < X) {h : ℝ → ℝ}
    (hsmooth : ContDiff ℝ ∞ h) (hsupport : ∀ x, x ∉ Ioo (1 : ℝ) 2 → h x = 0)
    (ha : Summable fun i => ‖a i‖ * (n i) ^ (-σ)) :
    (∑' i, a i * (h (n i / X) : ℂ)) =
      (1 / (2 * Real.pi) : ℝ) •
        ∫ t : ℝ,
          (∑' i, a i * (n i : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) *
            mellin (fun x => (h x : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) *
              (X : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  let z : ℝ → ℂ := fun t => (σ : ℂ) + (t : ℂ) * Complex.I
  let H : ℂ → ℂ := mellin (fun x => (h x : ℂ))
  let F : ι → ℝ → ℂ := fun i t => a i * (((n i / X : ℝ) : ℂ) ^ (-z t) * H (z t))
  let A : ι → ℝ := fun i => ‖a i‖ * (n i / X) ^ (-σ)
  have hz (t : ℝ) : (z t).re = σ := by simp [z, Complex.mul_re]
  have hH : Integrable (fun t => H (z t)) := smoothing_verticalIntegrable hsmooth hsupport σ
  have hnorm (i : ι) (t : ℝ) : ‖F i t‖ = A i * ‖H (z t)‖ := by
    have hh (i : ι) : 0 < n i / X := div_pos (hn i) hX
    simp only [F, A, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hh i), Complex.neg_re, hz,
      mul_assoc]
  have hF (i : ι) : Integrable (F i) := by
    have hphase : Continuous (fun t => (((n i / X : ℝ) : ℂ) ^ (-z t))) := by
      have hne : ((n i / X : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (div_pos (hn i) hX).ne'
      simp_rw [Complex.cpow_def_of_ne_zero hne]
      dsimp [z]
      fun_prop
    apply (hH.norm.const_mul (A i)).mono'
    · exact (hphase.aestronglyMeasurable.mul hH.aestronglyMeasurable).const_mul (a i)
    · filter_upwards [] with t
      exact (hnorm i t).le
  have hA : Summable A := by
    convert ha.div_const (X ^ (-σ)) using 1
    funext i
    dsimp [A]
    rw [Real.div_rpow (hn i).le hX.le, mul_div_assoc]
  have hsumF : Summable fun i => ∫ t : ℝ, ‖F i t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact hA.mul_right _
  have hs (i : ι) :
      a i * (h (n i / X) : ℂ) = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, F i t := by
    have hi := mellinInv_mellin_eq σ (fun x => (h x : ℂ)) (div_pos (hn i) hX)
      (smoothing_mellinConvergent hsmooth.continuous hsupport (σ : ℂ))
      (smoothing_verticalIntegrable hsmooth hsupport σ)
      (Complex.continuous_ofReal.comp hsmooth.continuous).continuousAt
    change ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
      (((n i / X : ℝ) : ℂ) ^ (-z t)) * H (z t)) = (h (n i / X) : ℂ) at hi
    rw [← hi]
    dsimp only [F]
    rw [integral_const_mul]
    simp only [Complex.real_smul]
    ring
  simp_rw [hs, Complex.real_smul]
  rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hF hsumF]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with t
  change (∑' i, F i t) = _
  have ht (i : ι) : F i t = a i * (n i : ℂ) ^ (-z t) * (H (z t) * (X : ℂ) ^ z t) := by
    dsimp only [F]
    rw [divided_cpow_neg (hn i) hX]
    ring
  calc
    _ = ∑' i, (a i * (n i : ℂ) ^ (-z t)) * (H (z t) * (X : ℂ) ^ z t) :=
      tsum_congr ht
    _ = _ := by rw [tsum_mul_right, ← mul_assoc]

/-- The first equality of §3.3 for the actual smoothed moment and the continued
series. Its only series hypotheses are absolute summability and agreement with
the original series on the chosen integration line. -/
theorem smoothedMoment_eq_initialMellin {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (σ : ℝ) {X : ℝ} (hX : 0 < X) {h : ℝ → ℝ}
    (hnonneg : ∀ x, 0 ≤ h x) (hsmooth : ContDiff ℝ ∞ h)
    (hsupport : ∀ x, x ∉ Ioo (1 : ℝ) 2 → h x = 0)
    (habs : Summable fun i => ‖D.inputs.term E (1 / 2) (σ : ℂ) i‖)
    (hseries : ∀ t : ℝ, D.Z E (1 / 2) ⟨σ, t⟩ =
      (∑' i, D.inputs.term E (1 / 2) ⟨σ, t⟩ i) / 2) :
    (((smoothedMoment D h hnonneg (correction_nonneg_of_seriesIndex D.inputs)).value
        D.inputs.incompleteCentral E X : ℝ) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, D.Z E (1 / 2) ⟨σ, t⟩ * smoothingMellin h ⟨σ, t⟩ *
          (X : ℂ) ^ (⟨σ, t⟩ : ℂ) := by
  classical
  let N := I.conductor E
  let n : ℤ × ℕ → ℝ := fun i => if SeriesIndex N i then
    (i.1.natAbs : ℝ) * (i.2 : ℝ) ^ (2 : ℕ) else 1
  let a : ℤ × ℕ → ℂ := fun i => if SeriesIndex N i then
    D.inputs.incompleteL E i.1 (1 / 2) * D.inputs.correction E i.1 i.2 (1 / 2) / 2 else 0
  have hn (i : ℤ × ℕ) : 0 < n i := by
    by_cases hi : SeriesIndex N i
    · have h1 : (0 : ℝ) < i.1.natAbs := by
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1)
      have h2 : (0 : ℝ) < i.2 := by exact_mod_cast hi.2.1
      simp only [n, ite_eq_left hi]
      positivity
    · simp [n, hi]
  have hterm (z : ℂ) (i : ℤ × ℕ) :
      D.inputs.term E (1 / 2) z i / 2 = a i * (n i : ℂ) ^ (-z) := by
    by_cases hi : SeriesIndex N i
    · simp only [DirichletInputs.term, a, n, N] at hi ⊢
      simp only [ite_eq_left hi, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.cpow_neg, Nat.cast_mul, Nat.cast_pow]
      ring
    · have hi' : ¬ SeriesIndex (I.conductor E) i := hi
      simp [DirichletInputs.term, a, hi, hi']
  have hnorm (i : ℤ × ℕ) : ‖a i‖ * (n i) ^ (-σ) =
      ‖D.inputs.term E (1 / 2) (σ : ℂ) i / 2‖ := by
    rw [hterm, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hn i)]
    simp
  have ha : Summable fun i => ‖a i‖ * (n i) ^ (-σ) := by
    simp_rw [hnorm, norm_div]
    exact habs.div_const ‖(2 : ℂ)‖
  have hfinite :
      (∑' i, a i * (h (n i / X) : ℂ)) =
        (((smoothedMoment D h hnonneg (correction_nonneg_of_seriesIndex D.inputs)).value
          D.inputs.incompleteCentral E X : ℝ) : ℂ) := by
    rw [tsum_eq_sum (s := smoothedIndices N X)]
    · change _ = ((∑ i ∈ smoothedIndices N X,
        smoothedWeight D h E X i * D.inputs.incompleteCentral E i.1 : ℝ) : ℂ)
      push_cast
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := (mem_smoothedIndices_iff.mp hi).1
      have hL : (D.inputs.incompleteCentral E i.1 : ℂ) = D.inputs.incompleteL E i.1 (1 / 2) := by
        apply Complex.ext
        · simp [DirichletInputs.incompleteCentral]
        · exact (D.inputs.incompleteL_central_real E _ hi'.1).symm
      have hP : ((D.inputs.correction E i.1 i.2 (1 / 2)).re : ℂ) =
          D.inputs.correction E i.1 i.2 (1 / 2) := by
        apply Complex.ext
        · simp
        · exact (correction_im_of_seriesIndex D.inputs E hi').symm
      simp only [a, n, ite_eq_left hi', smoothedWeight, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_ofNat, hL, hP]
      ring
    · intro i hi
      by_cases hi' : SeriesIndex N i
      · have hle : 2 * X ≤ (i.1.natAbs : ℝ) * (i.2 : ℝ) ^ (2 : ℕ) :=
          le_of_not_gt (fun ht => hi (mem_smoothedIndices_iff.mpr ⟨hi', ht⟩))
        have hx : ¬ n i / X ∈ Ioo (1 : ℝ) 2 := by
          intro hx
          apply not_lt_of_ge ?_ hx.2
          exact (le_div_iff₀ hX).mpr (by simpa only [n, ite_eq_left hi'] using hle)
        simp [hsupport _ hx]
      · simp [a, hi']
  have hline (t : ℝ) : ((σ : ℂ) + (t : ℂ) * Complex.I) = (⟨σ,t⟩ : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hDirichlet (t : ℝ) : (∑' i, a i * (n i : ℂ) ^ (-(⟨σ,t⟩ : ℂ))) =
      D.Z E (1 / 2) ⟨σ,t⟩ := by
    rw [hseries, ← tsum_div_const]
    exact tsum_congr fun i => (hterm _ i).symm
  rw [← hfinite, smoothedDirichlet_mellin a n hn σ hX hsmooth hsupport ha]
  simp_rw [hline, hDirichlet]
  rfl

/-- The central Dirichlet expansion converges absolutely to the right of
`Re w = ρ + 1`, given the pointwise central twist estimate of exponent `ρ`. -/
theorem centralTermsSummable_of_convexity {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {ρ C : ℝ} (hC : 0 ≤ C)
    (hconvexity : ∀ d, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d (1 / 2)‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (w : ℂ) (hσ : 1 ≤ w.re) (hρ : ρ + 1 < w.re) :
    Summable (fun i => ‖P.term E (1 / 2) w i‖) := by
  classical
  let b : ℤ → ℝ := fun d => C * (d.natAbs : ℝ) ^ (ρ - w.re)
  let c : ℕ → ℝ := fun m => (m.divisors.card : ℝ) ^ (5 : ℕ) / (m : ℝ) ^ (2 : ℕ)
  have hcast (d : ℤ) : (d.natAbs : ℝ) = |(d : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb : Summable b := by
    have h := (Real.summable_abs_int_rpow (b := w.re - ρ) (by linarith)).mul_left C
    simpa only [b, hcast, neg_sub] using h
  have hc : Summable c := summable_divisorCard_pow_five_div_sq
  have hbc := hb.mul_of_nonneg hc (fun d => by dsimp [b]; positivity)
    (fun m => by dsimp [c]; positivity)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hbc
  by_cases hi : SeriesIndex (I.conductor E) i
  · let d : ℝ := i.1.natAbs
    let m : ℝ := i.2
    let τ : ℝ := (i.2.divisors.card : ℝ) ^ (5 : ℕ)
    have hd : 0 < d := by
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1))
    have hm₁ : 1 ≤ m := by
      change (1 : ℝ) ≤ (i.2 : ℝ)
      exact_mod_cast (show 1 ≤ i.2 from hi.2.1)
    have hm : 0 < m := zero_lt_one.trans_le hm₁
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have hp := correction_bounds_of_seriesIndex P E hi
    have hP : ‖P.correction E i.1 i.2 (1 / 2)‖ ≤ τ := by
      rw [← show ((P.correction E i.1 i.2 (1 / 2)).re : ℂ) =
          P.correction E i.1 i.2 (1 / 2) from
        Complex.ext (Complex.ofReal_re _) (correction_im_of_seriesIndex P E hi).symm,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hp.1)]
      exact hp.2
    have hM : m ^ (2 : ℕ) ≤ (m ^ (2 : ℕ)) ^ w.re := by
      nth_rw 1 [← Real.rpow_one (m ^ (2 : ℕ))]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (m - 1)]) hσ
    unfold DirichletInputs.term
    rw [ite_eq_left hi, norm_div, norm_mul]
    have hbase :
        ((i.1.natAbs * i.2 ^ (2 : ℕ) : ℕ) : ℂ) = ((d * m ^ (2 : ℕ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Real.mul_rpow hd.le (by positivity)]
    calc
      _ ≤ (C * d ^ ρ * τ) / (d ^ w.re * (m ^ (2 : ℕ)) ^ w.re) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hconvexity _ hi.1) hP (norm_nonneg _) (by positivity))
          (by positivity)
      _ ≤ (C * d ^ ρ * τ) / (d ^ w.re * m ^ (2 : ℕ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = _ := by
        change _ = (C * d ^ (ρ - w.re)) * (τ / m ^ (2 : ℕ))
        rw [Real.rpow_sub hd]
        ring
  · simp only [DirichletInputs.term, ite_eq_right hi, norm_zero]
    dsimp [b, c]
    positivity

/-- The absolute central series analytically continues its far-right formula
throughout the half-plane used for the initial Mellin line. -/
theorem centralSeries_eq_of_summable {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) {ρ : ℝ}
    (hsummable : ∀ r : ℝ, 1 ≤ r → ρ + 1 < r →
      Summable (fun i => ‖D.inputs.term E (1 / 2) (r : ℂ) i‖))
    (hfar : ∃ B : ℝ, ∀ w : ℂ, B < w.re →
      D.Z E (1 / 2) w = (∑' i, D.inputs.term E (1 / 2) w i) / 2)
    (w : ℂ) (hσ : 1 < w.re) (hρ : ρ + 1 < w.re) :
    D.Z E (1 / 2) w = (∑' i, D.inputs.term E (1 / 2) w i) / 2 := by
  classical
  let U : Set ℂ := {z | max 1 (ρ + 1) < z.re}
  let S : ℂ → ℂ := fun z => (∑' i, D.inputs.term E (1 / 2) z i) / 2
  let Z : ℂ → ℂ := D.Z E (1 / 2)
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  have htermDiff (i : ℤ × ℕ) : Differentiable ℂ (fun z => D.inputs.term E (1 / 2) z i) := by
    by_cases hi : SeriesIndex (I.conductor E) i
    · have hbase : ((i.1.natAbs * i.2 ^ (2 : ℕ) : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast mul_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1)
          (pow_ne_zero _ (Nat.ne_of_gt hi.2.1))
      simp only [DirichletInputs.term, ite_eq_left hi]
      simp_rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hbase]
      fun_prop
    · simp only [DirichletInputs.term, ite_eq_right hi]
      exact differentiable_const _
  have hdiffS : DifferentiableOn ℂ S U := by
    intro z hz
    obtain ⟨r, hrl, hrz⟩ := exists_between (show max 1 (ρ + 1) < z.re from hz)
    let V : Set ℂ := {q | r < q.re}
    have hv : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hr1 : 1 ≤ r := (le_max_left _ _).trans hrl.le
    have hrρ : ρ + 1 < r := (le_max_right _ _).trans_lt hrl
    have hsum := hsummable r hr1 hrρ
    have hmaj (i : ℤ × ℕ) (q : ℂ) (hq : q ∈ V) :
        ‖D.inputs.term E (1 / 2) q i‖ ≤ ‖D.inputs.term E (1 / 2) (r : ℂ) i‖ := by
      by_cases hi : SeriesIndex (I.conductor E) i
      · let n : ℕ := i.1.natAbs * i.2 ^ (2 : ℕ)
        have hn : 0 < n := Nat.mul_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1))
          (pow_pos hi.2.1 _)
        have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        simp only [DirichletInputs.term, ite_eq_left hi, norm_div]
        change ‖_‖ / ‖(n : ℂ) ^ q‖ ≤ ‖_‖ / ‖(n : ℂ) ^ (r : ℂ)‖
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnR,
          Complex.norm_cpow_eq_rpow_re_of_pos hnR, Complex.ofReal_re]
        exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hnR _)
          (Real.rpow_le_rpow_of_exponent_le hn₁ (le_of_lt hq))
      · simp [DirichletInputs.term, hi]
    have hd := Complex.differentiableOn_tsum_of_summable_norm hsum
      (fun i => (htermDiff i).differentiableOn) hv hmaj
    have hdd : DifferentiableAt ℂ S z := by
      change DifferentiableAt ℂ (fun z => (∑' i, D.inputs.term E (1 / 2) z i) / 2) z
      exact ((hd z hrz).differentiableAt (hv.mem_nhds hrz)).div_const _
    exact hdd.differentiableWithinAt
  have hdiffZ : DifferentiableOn ℂ Z U := by
    obtain ⟨F, hF, hZF⟩ := D.regularized_entire E
    let p : ℂ → ℂ := fun z => (z * (1 - z)) ^ (2 : ℕ)
    have hpe (z : ℂ) : LocalFactors.polarFactor (1 / 2, z) = p z := by
      unfold LocalFactors.polarFactor LocalFactors.polarCoordinate p
      dsimp
      ring
    have hp_ne (z : ℂ) (hz : z ∈ U) : p z ≠ 0 := by
      have hz1 : 1 < z.re := (le_max_left _ _).trans_lt hz
      have hz0 : z ≠ 0 := by
        rintro rfl
        norm_num at hz1
      have hzn1 : z ≠ 1 := by
        rintro rfl
        norm_num at hz1
      exact pow_ne_zero _ (mul_ne_zero hz0 (sub_ne_zero.mpr (Ne.symm hzn1)))
    have hf : Differentiable ℂ (fun z : ℂ => F (1 / 2, z)) := hF.comp (by fun_prop)
    have hp : Differentiable ℂ p := by dsimp [p]; fun_prop
    refine (hf.differentiableOn.div hp.differentiableOn hp_ne).congr (fun z hz => ?_)
    have hz' := hZF (1 / 2, z) (by rw [hpe]; exact hp_ne z hz)
    rw [hpe] at hz'
    symm
    change F (1 / 2, z) / p z = Z z
    exact (div_eq_iff (hp_ne z hz)).2 (hz'.trans (mul_comm _ _))
  obtain ⟨B, hB⟩ := hfar
  let z₀ : ℂ := ((max (max 1 (ρ + 1)) B + 1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ U := by
    change max 1 (ρ + 1) < z₀.re
    simp only [z₀, Complex.ofReal_re]
    linarith [le_max_left (max 1 (ρ + 1)) B]
  have hzB : B < z₀.re := by
    simp only [z₀, Complex.ofReal_re]
    linarith [le_max_right (max 1 (ρ + 1)) B]
  have hset : {z : ℂ | B < z.re} ∈ nhds z₀ :=
    (isOpen_lt (show Continuous (fun _ : ℂ => B) from continuous_const)
      Complex.continuous_re).mem_nhds (show z₀ ∈ {z : ℂ | B < z.re} from hzB)
  have hnear : Z =ᶠ[nhds z₀] S := by
    filter_upwards [hset] with z hz
    exact hB z hz
  exact (hdiffZ.analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    (hdiffS.analyticOnNhd hopen) hpre hz₀ hnear ((max_lt_iff).mpr ⟨hσ,hρ⟩)

/-- Pointwise convexity provides the absolute convergence needed to continue
the central Dirichlet expansion to the initial Mellin line. -/
theorem centralSeries_eq_of_eq_farRight {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) {ρ C : ℝ} (hC : 0 ≤ C)
    (hconvexity : ∀ d, TwistAdmissible (I.conductor E) d →
      ‖D.inputs.incompleteL E d (1 / 2)‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (hfar : ∃ B : ℝ, ∀ w : ℂ, B < w.re →
      D.Z E (1 / 2) w = (∑' i, D.inputs.term E (1 / 2) w i) / 2)
    (w : ℂ) (hσ : 1 < w.re) (hρ : ρ + 1 < w.re) :
    D.Z E (1 / 2) w = (∑' i, D.inputs.term E (1 / 2) w i) / 2 :=
  centralSeries_eq_of_summable D E (fun r hr h => centralTermsSummable_of_convexity
    D.inputs E hC hconvexity (r : ℂ) hr h) hfar w hσ hρ

end
end AbcLFunctions
