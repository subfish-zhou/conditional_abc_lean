import AbcLFunctions.FrickeWeightTwoSign

namespace AbcLFunctions
open Filter Complex Set
open scoped Topology

/-- Remove an entire common factor even when it vanishes at the central point. -/
theorem entire_cancel_on_central_strip {H A B : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hA : Differentiable ℂ A) (hB : Differentiable ℂ B) (hn : ∃ u, H u ≠ 0)
    (he : ∀ z : ℂ, 3/4 < z.re → z.re < 5/4 → H z * A z = H z * B z) :
    ∀ z, A z = B z := by
  have hlo : ∀ᶠ z : ℂ in 𝓝 1, 3/4 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num : (3/4:ℝ) < (1:ℂ).re)
  have hhi : ∀ᶠ z : ℂ in 𝓝 1, z.re < 5/4 :=
    (isOpen_lt continuous_re continuous_const).mem_nhds (by norm_num : (1:ℂ).re < (5/4:ℝ))
  have hp : H*A =ᶠ[𝓝 (1:ℂ)] H*B := by
    filter_upwards [hlo,hhi] with z hz hu
    exact he z hz hu
  have eq : H*A = H*B := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => (hH.mul hA).analyticAt z) (fun z _ => (hH.mul hB).analyticAt z) hp
  obtain ⟨u,hu⟩ := hn
  have hab : A =ᶠ[𝓝 u] B := by
    filter_upwards [(hH.continuous.continuousAt (x := u)).eventually_ne hu] with z hz
    exact mul_left_cancel₀ hz (congrFun eq z)
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => hA.analyticAt z) (fun z _ => hB.analyticAt z) hab)

/-- The first Dirichlet coefficient of an elliptic curve is one, hence its
continued L-function has finite central order and is nonzero somewhere. -/
theorem ellipticL_exists_ne_zero (I : CurveInvariants) (E : RationalCurve) :
    ∃ z, I.lFunction E z ≠ 0 := by
  by_contra! h
  exact ellipticL_order_finite I E (analyticOrderAt_eq_top.mpr (Eventually.of_forall h))

end AbcLFunctions
