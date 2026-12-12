import AbcLFunctions.Continuation

open Set
open scoped Topology

namespace AbcLFunctions.Continuation

/-- Scalar Bochner continuation preserves a uniform norm bound. This is the
range argument used after dividing by a polynomial in Lemma 2.1. -/
theorem norm_le_of_convexification (convexify : TubeConvexification ℂ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsConnected U)
    {f g : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (tube U))
    (hg : AnalyticOnNhd ℂ g (tube (convexHull ℝ U))) (hext : EqOn g f (tube U))
    {B : ℝ} (hB : ∀ z ∈ tube U, ‖f z‖ ≤ B) {z : ℂ × ℂ}
    (hz : z ∈ tube (convexHull ℝ U)) : ‖g z‖ ≤ B := by
  by_contra! hBad
  let value := g z
  have hne (w : ℂ × ℂ) (hw : w ∈ tube U) : f w - value ≠ 0 := by
    intro h
    have hwEq := sub_eq_zero.mp h
    have hwBound := hB w hw
    rw [hwEq] at hwBound
    exact (not_le_of_gt hBad) hwBound
  have hinv : AnalyticOnNhd ℂ (fun w => (f w - value)⁻¹) (tube U) := by
    intro w hw
    exact ((hf w hw).sub analyticAt_const).inv (hne w hw)
  obtain ⟨v, hv, hve⟩ := convexify hU hUc hinv
  let F := fun w => (g w - value) * v w
  have hF : AnalyticOnNhd ℂ F (tube (convexHull ℝ U)) :=
    (hg.sub analyticOnNhd_const).mul hv
  have hOne : AnalyticOnNhd ℂ (fun _ => (1 : ℂ)) (tube (convexHull ℝ U)) :=
    analyticOnNhd_const
  obtain ⟨p, hp⟩ := hUc.nonempty
  let w : ℂ × ℂ := ((p.1 : ℂ) + 1 / 2, (p.2 : ℂ) + 1 / 2)
  have hw : w ∈ tube U := by
    change centeredReal w ∈ U
    simpa [centeredReal, w, Complex.add_re] using hp
  have hw' : w ∈ tube (convexHull ℝ U) := preimage_mono (subset_convexHull ℝ U) hw
  have hnear : F =ᶠ[𝓝 w] fun _ => (1 : ℂ) := by
    filter_upwards [(tube_open hU).mem_nhds hw] with y hy
    dsimp [F]
    rw [hext hy, hve hy, mul_inv_cancel₀ (hne y hy)]
  have hEq := hF.eqOn_of_preconnected_of_eventuallyEq hOne
    (tube_convex (convex_convexHull ℝ _)).isPreconnected hw' hnear hz
  norm_num [F, value] at hEq

end AbcLFunctions.Continuation
