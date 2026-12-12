import AbcLFunctions.SchwartzLogKernel
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.MellinInversion
import Mathlib.Tactic

namespace AbcLFunctions.HeathBrown
open MeasureTheory Filter Set
open scoped Topology SchwartzMap FourierTransform
noncomputable section

private def dilateSchwartz (f : 𝓢(ℝ, ℂ)) (a : ℝ) (ha : a ≠ 0) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearEquiv.smulOfNeZero ℝ ℝ a ha).toContinuousLinearEquiv f

/-- The Mellin transform of a Schwartz weight on every positive vertical line,
as a Schwartz function of the height. -/
theorem schwartz_mellin_vertical (g : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ V : 𝓢(ℝ, ℂ), ∀ t : ℝ, mellin g ((σ : ℂ) + t * Complex.I) = V t := by
  obtain ⟨K, hK⟩ := logKernel_isSchwartz g (σ / 2) (by positivity)
  let F := dilateSchwartz K (-2) (by norm_num)
  have hF : (fun u : ℝ => Real.exp (-σ * u) • g (Real.exp (-u))) = (F : ℝ → ℂ) := by
    funext u
    change _ = K (-2 * u)
    rw [hK]
    unfold logKernel
    rw [show -2 * u / 2 = -u by ring, show σ / 2 * (-2 * u) = -σ * u by ring,
      Complex.real_smul, mul_comm]
  refine ⟨dilateSchwartz (𝓕 F) ((2 * Real.pi)⁻¹) (by positivity), fun t => ?_⟩
  rw [mellin_eq_fourier]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_self, add_zero, zero_add, hF]
  change (𝓕 (F : ℝ → ℂ)) (t / (2 * Real.pi)) = (𝓕 F) ((2 * Real.pi)⁻¹ * t)
  rw [SchwartzMap.fourier_coe, div_eq_inv_mul]

private theorem schwartz_mellin_convergent (g : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    MellinConvergent g (σ : ℂ) := by
  apply mellinConvergent_of_isBigO_rpow (a := σ + 1) (b := 0)
    g.integrable.integrableOn.locallyIntegrableOn
  · apply ((g.isBigO_cocompact_rpow (-(σ + 1))).mono atTop_le_cocompact).congr'
      Filter.EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_of_nonneg hx]
  · change σ < σ + 1
    linarith
  · simpa using ((g.continuous.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  · exact hσ

/-- Heath–Brown, Lemma 12, on the positive half-line. The three arguments
can vary independently, with a single integrable Mellin weight. -/
theorem heathBrown_mellin_separation (g : 𝓢(ℝ, ℂ)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ V : 𝓢(ℝ, ℂ), (∀ t : ℝ, V t = mellin g ((σ : ℂ) + t * Complex.I)) ∧
      ∀ {x y z : ℝ}, 0 < x → 0 < y → 0 < z →
        g (x * y * z) = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
          let s := -((σ : ℂ) + t * Complex.I)
          (x : ℂ) ^ s * (y : ℂ) ^ s * (z : ℂ) ^ s * V t := by
  obtain ⟨V, hV⟩ := schwartz_mellin_vertical g hσ
  refine ⟨V, fun t => (hV t).symm, ?_⟩
  intro x y z hx hy hz
  have hI : Complex.VerticalIntegrable (mellin g) σ := by
    unfold Complex.VerticalIntegrable
    simp_rw [hV]
    exact V.integrable
  rw [← mellinInv_mellin_eq σ g (mul_pos (mul_pos hx hy) hz)
    (schwartz_mellin_convergent g hσ) hI g.continuous.continuousAt]
  unfold mellinInv
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (mul_pos hx hy).le hz.le,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le hy.le, hV, smul_eq_mul]

end
end AbcLFunctions.HeathBrown
