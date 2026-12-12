import AbcLFunctions.AdjointCriticalLine

/-! Analytic gluing for the normalized symmetric-square functional equation. -/
namespace AbcLFunctions
open Complex Filter
open scoped Topology
noncomputable section

def adjointReflected (Q : ℝ) (ε : ℂ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  ε * ((Q / (4 * Real.pi^3) : ℝ) : ℂ) ^ (1/2-s) *
    (adjointGamma (1-s) / adjointGamma s) * L (1-s)

set_option maxHeartbeats 900000 in
theorem adjointReflected_differentiableAt {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) (L : ℂ → ℂ)
    (hL : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re}) {z : ℂ} (hz : z.re < 1) :
    DifferentiableAt ℂ (adjointReflected Q ε L) z := by
  have hbase : ((Q / (4 * Real.pi^3) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hpow := (show Differentiable ℂ (fun s : ℂ => 1/2-s) by fun_prop).const_cpow (Or.inl hbase)
  have h₁ : DifferentiableAt ℂ (fun s : ℂ => Gamma (1-s+1)) z :=
    (hasDerivAt_Gamma_of_re_pos (s := 1-z+1) (by simp [sub_re]; linarith)).differentiableAt.comp z (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun s : ℂ => Gamma ((1-s+1)/2)) z :=
    (hasDerivAt_Gamma_of_re_pos (s := (1-z+1)/2) (by simp [div_ofNat_re,sub_re]; linarith)).differentiableAt.comp z (by fun_prop)
  have h₃ : DifferentiableAt ℂ (fun s : ℂ => (Gamma (s+1))⁻¹) z :=
    differentiable_one_div_Gamma.differentiableAt.comp z (by fun_prop)
  have h₄ : DifferentiableAt ℂ (fun s : ℂ => (Gamma ((s+1)/2))⁻¹) z :=
    differentiable_one_div_Gamma.differentiableAt.comp z (by fun_prop)
  have h₅ : DifferentiableAt ℂ (fun s : ℂ => L (1-s)) z :=
    (hL (1-z) (by change 0 < (1-z).re; simp [sub_re]; linarith)).differentiableAt.comp z (by fun_prop)
  unfold adjointReflected adjointGamma
  simp only [div_eq_mul_inv (a := Gamma _ * _), mul_inv_rev]
  exact ((hpow.differentiableAt.const_mul ε).mul ((h₁.mul h₂).mul (h₄.mul h₃))).mul h₅

/-- An equation on the common open strip, for an adjoint function already
holomorphic to the right of zero, gives both entireness and the left boundary
equation used for convexity. -/
theorem exists_entire_adjoint_of_overlap_with_reflection {Q : ℝ} (hQ : 0 < Q) (ε : ℂ)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re})
    (hFE : ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = adjointReflected Q ε L s) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z : ℂ, 0 < z.re → H z = L z) ∧
      ∀ z : ℂ, z.re < 1 → H z = adjointReflected Q ε H z := by
  let H (s : ℂ) := if 0 < s.re then L s else adjointReflected Q ε L s
  have hr (z : ℂ) (hz : 0 < z.re) : H z = L z := ite_eq_left hz
  have hl (z : ℂ) (hz : z.re < 1) : H z = adjointReflected Q ε L z := by
    by_cases he : 0 < z.re
    · exact (hr z he).trans (hFE z he hz)
    · exact ite_eq_right he
  refine ⟨H, fun z => ?_, hr, fun z hz => ?_⟩
  · by_cases hz : 0 < z.re
    · exact (hL z hz).differentiableAt.congr_of_eventuallyEq
        (by filter_upwards [(isOpen_lt (f := fun _ : ℂ => (0:ℝ)) continuous_const continuous_re).mem_nhds (x := z) hz] with y hy; exact hr y hy)
    · have hz' : z.re < 1 := by linarith
      exact (adjointReflected_differentiableAt hQ ε L hL hz').congr_of_eventuallyEq
        (by filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds (x := z) hz'] with y hy; exact hl y hy)
  · rw [hl z hz, adjointReflected, adjointReflected, hr (1-z) (by simp [sub_re]; linarith)]

/-- Restriction of the global glued reflection identity to the boundary
used in the critical-line convexity argument. -/
theorem exists_entire_adjoint_of_overlap {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) (hε : ‖ε‖ = 1)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re})
    (hFE : ∀ s : ℂ, 0 < s.re → s.re < 1 → L s = adjointReflected Q ε L s) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z : ℂ, 0 < z.re → H z = L z) ∧
      AdjointBoundaryFunctionalEquation Q H := by
  obtain ⟨H, hH, hr, hl⟩ := exists_entire_adjoint_of_overlap_with_reflection hQ ε L hL hFE
  exact ⟨H, hH, hr, ε, hε, fun z hz => hl z (by linarith)⟩

end
end AbcLFunctions
