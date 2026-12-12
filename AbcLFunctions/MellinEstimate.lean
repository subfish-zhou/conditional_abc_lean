import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Estimating the shifted Mellin integral

The norm estimate in (3.11) of Li–Liu–Zhai follows from the pointwise
Lindelöf bound and the integrability of the rapidly decaying Mellin
transform against every fixed polynomial weight. The contour identity
is supplied as a separate input.
-/

open MeasureTheory
open scoped ContDiff FourierTransform SchwartzMap

namespace AbcLFunctions

/-- The line integral left after shifting the Mellin-inversion contour. -/
noncomputable def criticalMellinIntegral (Z kernel : ℝ → ℂ) (X : ℝ) : ℂ :=
  ((1 / (2 * Real.pi) : ℝ) : ℂ) *
    ∫ t : ℝ, Z t * kernel t * (X : ℂ) ^ (⟨1 / 2, t⟩ : ℂ)

/-- Uniform first-moment error (3.11) from the shifted Mellin identity. -/
theorem mellinError_of_lindelof {Curve : Type*} (N : Curve → ℕ)
    (Z : Curve → ℝ → ℂ) (kernel : ℝ → ℂ)
    (moment : Curve → ℝ → ℝ) (κ : Curve → ℝ) (θ : ℝ)
    (hdecay : ∀ A : ℝ, 0 ≤ A →
      Integrable (fun t : ℝ => ‖kernel t‖ * (1 + |t|) ^ A))
    (hshift : ∀ E X, 0 < X →
      ((moment E X - κ E * X : ℝ) : ℂ) = criticalMellinIntegral (Z E) kernel X)
    (hbound : ∀ δ : ℝ, 0 < δ →
      ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ E (t : ℝ),
        ‖Z E t‖ ≤ C * (N E : ℝ) ^ (θ + δ) * (1 + |t|) ^ A) :
    ∀ δ : ℝ, 0 < δ →
      ∃ K : ℝ, 0 < K ∧ ∀ E X, 0 < X →
        |moment E X - κ E * X| ≤ K * (N E : ℝ) ^ (θ + δ) * Real.sqrt X := by
  intro δ hδ
  obtain ⟨C, hC, A, hA, hZ⟩ := hbound δ hδ
  let B : ℝ → ℝ := fun t => ‖kernel t‖ * (1 + |t|) ^ A
  let J : ℝ := ∫ t, B t
  let scale : ℝ := 1 / (2 * Real.pi)
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hB (t : ℝ) : 0 ≤ B t := by dsimp [B]; positivity
  have hJ : 0 ≤ J := integral_nonneg hB
  refine ⟨scale * C * (J + 1), by positivity, ?_⟩
  intro E X hX
  let G : ℝ → ℂ := fun t => Z E t * kernel t * (X : ℂ) ^ (⟨1 / 2, t⟩ : ℂ)
  let Q : ℝ := C * (N E : ℝ) ^ (θ + δ) * Real.sqrt X
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hmajor (t : ℝ) : ‖G t‖ ≤ Q * B t := by
    have hpower : ‖(X : ℂ) ^ (⟨1 / 2, t⟩ : ℂ)‖ = Real.sqrt X := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX, Real.sqrt_eq_rpow]
    dsimp [G, Q, B]
    rw [norm_mul, norm_mul, hpower]
    calc
      _ ≤ (C * (N E : ℝ) ^ (θ + δ) * (1 + |t|) ^ A) * ‖kernel t‖ * Real.sqrt X :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hZ E t) (norm_nonneg _)) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hmajorInt : (∫ t, ‖G t‖) ≤ Q * J := by
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun t => norm_nonneg (G t))
      ((hdecay A hA).const_mul Q) (Filter.Eventually.of_forall hmajor)
  have hint : ‖∫ t, G t‖ ≤ Q * J :=
    (norm_integral_le_integral_norm G).trans hmajorInt
  have hshift' : ((moment E X - κ E * X : ℝ) : ℂ) = (scale : ℂ) * ∫ t, G t :=
    hshift E X hX
  calc
    |moment E X - κ E * X| = scale * ‖∫ t, G t‖ := by
      change ‖moment E X - κ E * X‖ = _
      rw [← Complex.norm_real, hshift', norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hscale.le]
    _ ≤ scale * (Q * J) := mul_le_mul_of_nonneg_left hint hscale.le
    _ ≤ scale * (Q * (J + 1)) := by gcongr; linarith
    _ = _ := by dsimp [Q]; ring

/-- The Mellin transform of a smooth function supported in `(1,2)` is
integrable against every fixed polynomial weight on the critical line. -/
theorem integrable_smoothingMellin_weight {h : ℝ → ℝ}
    (hsmooth : ContDiff ℝ ∞ h) (hsupport : ∀ x, x ∉ Set.Ioo (1 : ℝ) 2 → h x = 0)
    (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun t : ℝ =>
      ‖mellin (fun x => (h x : ℂ)) (⟨1 / 2, t⟩ : ℂ)‖ * (1 + |t|) ^ A) := by
  let g : ℝ → ℂ := fun u => Real.exp (-(1 / 2 : ℝ) * u) • (h (Real.exp (-u)) : ℂ)
  have hg_smooth : ContDiff ℝ ∞ g := by
    change ContDiff ℝ ∞ (fun u : ℝ =>
      Real.exp (-(1 / 2 : ℝ) * u) •
        Complex.ofRealCLM (h (Real.exp (-u))))
    fun_prop
  have hg_support : HasCompactSupport g := by
    apply HasCompactSupport.intro' (K := Set.Icc (- Real.log 2) 0) isCompact_Icc isClosed_Icc
    intro u hu
    have hun : Real.exp (-u) ∉ Set.Ioo (1 : ℝ) 2 := by
      intro hexp
      have hl := Real.strictMonoOn_log (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 1))
        (Set.mem_Ioi.mpr (Real.exp_pos (-u))) hexp.1
      have hr := Real.strictMonoOn_log (Set.mem_Ioi.mpr (Real.exp_pos (-u)))
        (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 2)) hexp.2
      rw [Real.log_one, Real.log_exp] at hl
      rw [Real.log_exp] at hr
      exact hu ⟨by linarith, by linarith⟩
    simp [g, hsupport _ hun]
  let G : 𝓢(ℝ, ℂ) := hg_support.toSchwartzMap hg_smooth
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc : c ≠ 0 := by dsimp [c]; positivity
  let e : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ c hc).toContinuousLinearEquiv
  let F : 𝓢(ℝ, ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e (𝓕 G)
  have hM (t : ℝ) : mellin (fun x => (h x : ℂ)) (⟨1 / 2, t⟩ : ℂ) = F t := by
    rw [mellin_eq_fourier]
    change (𝓕 g) (t / (2 * Real.pi)) = (𝓕 G) (c * t)
    rw [SchwartzMap.fourier_coe]
    change (𝓕 g) (t / (2 * Real.pi)) = (𝓕 g) (c * t)
    simp [c, div_eq_mul_inv, mul_comm]
  simp_rw [hM]
  obtain ⟨n, hn⟩ := exists_nat_ge A
  have hi₀ : Integrable (fun t : ℝ => ‖F t‖) := F.integrable.norm
  have hiₙ : Integrable (fun t : ℝ => |t| ^ n * ‖F t‖) := by
    simpa only [Real.norm_eq_abs] using F.integrable_pow_mul volume n
  have hi : Integrable (fun t : ℝ => (2 : ℝ) ^ (n - 1) * (‖F t‖ + |t| ^ n * ‖F t‖)) :=
    (hi₀.add hiₙ).const_mul _
  apply hi.mono'
  · exact (F.continuous.norm.mul ((continuous_const.add continuous_id.abs).rpow_const
      fun _ => Or.inr hA)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖F t‖ * (1 + |t|) ^ A)]
    have hpow : (1 + |t|) ^ A ≤ (1 + |t|) ^ n := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hn
    calc
      _ ≤ ‖F t‖ * (1 + |t|) ^ n := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ ≤ ‖F t‖ * ((2 : ℝ) ^ (n - 1) * (1 ^ n + |t| ^ n)) :=
        mul_le_mul_of_nonneg_left (add_pow_le zero_le_one (abs_nonneg t) n) (norm_nonneg _)
      _ = _ := by rw [one_pow]; ring

end AbcLFunctions
