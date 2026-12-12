import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The central Taylor coefficient determines the sign in a reflected functional equation. -/

namespace AbcLFunctions
open Filter Set
open scoped Topology

theorem reflection_multiplier_at_center {f w : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ f c) (hfin : analyticOrderAt f c ≠ ⊤)
    (hw : ContinuousAt w c)
    (hFE : ∀ᶠ z in 𝓝 c, f (2*c-z) = w z * f z) :
    w c = (-1) ^ analyticOrderNatAt f c := by
  let n := analyticOrderNatAt f c
  obtain ⟨g, hg, hg₀, hfg⟩ := hf.analyticOrderAt_ne_top.mp hfin
  have hfix : 2*c-c = c := by ring
  have hT : Tendsto (fun z : ℂ => 2*c-z) (𝓝 c) (𝓝 c) := by
    simpa only [id_eq, hfix] using (tendsto_const_nhds (x := 2*c)).sub (tendsto_id : Tendsto (fun z : ℂ => z) (𝓝 c) (𝓝 c))
  have h : (fun z => w z * g z) =ᶠ[𝓝[≠] c] fun z => (-1:ℂ)^n * g (2*c-z) := by
    have hf' := hT.eventually hfg
    filter_upwards [hfg.filter_mono nhdsWithin_le_nhds, hf'.filter_mono nhdsWithin_le_nhds,
      hFE.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz' he hzc
    have hne : z - c ≠ 0 := sub_ne_zero.mpr hzc
    change f z = (z-c)^n * g z at hz
    change f (2*c-z) = (2*c-z-c)^n * g (2*c-z) at hz'
    rw [hz, hz', show 2*c-z-c = (-1)*(z-c) by ring, mul_pow] at he
    apply mul_left_cancel₀ (pow_ne_zero n hne)
    linear_combination -he
  have h₁ : Tendsto (fun z => w z * g z) (𝓝[≠] c) (𝓝 (w c * g c)) := (hw.mul hg.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Tendsto (fun z => (-1:ℂ)^n * g (2*c-z)) (𝓝[≠] c) (𝓝 ((-1:ℂ)^n * g c)) := ((tendsto_const_nhds (x := (-1:ℂ)^n)).mul (hg.continuousAt.tendsto.comp hT)).mono_left
    nhdsWithin_le_nhds
  exact mul_right_cancel₀ hg₀ (tendsto_nhds_unique_of_eventuallyEq h₁ h₂ h)

theorem reflection_sign_eq_of_equal_order {f g : ℂ → ℂ} {c ε η : ℂ}
    (hf : AnalyticAt ℂ f c) (hg : AnalyticAt ℂ g c) (hfin : analyticOrderAt f c ≠ ⊤)
    (hord : analyticOrderAt f c = analyticOrderAt g c)
    (hF : ∀ᶠ z in 𝓝 c, f (2*c-z) = ε * f z)
    (hG : ∀ᶠ z in 𝓝 c, g (2*c-z) = η * g z) : ε = η := by
  have h := reflection_multiplier_at_center hf hfin (w := fun _ => ε) continuousAt_const hF
  have h' := reflection_multiplier_at_center hg (hord ▸ hfin) (w := fun _ => η) continuousAt_const hG
  simpa only [analyticOrderNatAt, hord] using h.trans (by simpa only [analyticOrderNatAt, hord] using h'.symm)

end AbcLFunctions
