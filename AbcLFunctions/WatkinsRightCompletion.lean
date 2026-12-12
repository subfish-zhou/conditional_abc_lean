import AbcLFunctions.WatkinsEulerFourthPower

namespace AbcLFunctions
open Complex Filter
open scoped Topology
noncomputable section

/-- Right-hand Watkins product with the pole of zeta at one removed explicitly. -/
def watkinsRegularizedRight (Q Q₄ : ℝ) (L L₄ : ℂ → ℂ) (z : ℂ) : ℂ :=
  z^2 * Complex.exp (z * (watkinsConductorLog Q Q₄ : ℂ)) *
    Gamma (z/2)^3 * Gamma (z+1)^4 * Gamma ((z+1)/2)^3 * Gamma (z+2) *
    riemannZeta₁ z ^ 2 * L z ^ 3 * L₄ z

theorem watkinsRegularizedRight_eq (Q Q₄ : ℝ) (L L₄ : ℂ → ℂ) {z : ℂ} (hz : z ≠ 1) :
    watkinsRegularizedRight Q Q₄ L L₄ z =
      watkinsCompletionFactor Q Q₄ z * watkinsAuxiliaryProduct L L₄ z := by
  simp only [watkinsRegularizedRight, watkinsCompletionFactor, watkinsAuxiliaryProduct,
    Pi.mul_apply, Pi.pow_apply, riemannZeta_eq_inv_sub_mul hz]
  field_simp [sub_ne_zero.mpr hz]

set_option maxHeartbeats 1200000 in
private theorem regularizedRight_diff (Q Q₄ : ℝ) {L L₄ : ℂ → ℂ}
    (hL : Differentiable ℂ L) (h₄ : AnalyticOnNhd ℂ L₄ {z : ℂ | 0 < z.re}) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (watkinsRegularizedRight Q Q₄ L L₄) z := by
  have h₀ : DifferentiableAt ℂ (fun s : ℂ => Gamma (s/2)) z :=
    (hasDerivAt_Gamma_of_re_pos (s := z/2) (by simp [div_ofNat_re]; linarith)).differentiableAt.comp z (by fun_prop)
  have h₁ : DifferentiableAt ℂ (fun s : ℂ => Gamma (s+1)) z :=
    (hasDerivAt_Gamma_of_re_pos (s := z+1) (by simp; linarith)).differentiableAt.comp z (by fun_prop)
  have h₂ : DifferentiableAt ℂ (fun s : ℂ => Gamma ((s+1)/2)) z :=
    (hasDerivAt_Gamma_of_re_pos (s := (z+1)/2) (by simp [div_ofNat_re]; linarith)).differentiableAt.comp z (by fun_prop)
  have h₃ : DifferentiableAt ℂ (fun s : ℂ => Gamma (s+2)) z :=
    (hasDerivAt_Gamma_of_re_pos (s := z+2) (by simp; linarith)).differentiableAt.comp z (by fun_prop)
  have hE : DifferentiableAt ℂ (fun s : ℂ => s^2 * Complex.exp (s * (watkinsConductorLog Q Q₄ : ℂ))) z := by fun_prop
  exact ((((((hE.mul (h₀.pow 3)).mul (h₁.pow 4)).mul (h₂.pow 3)).mul h₃).mul
    ((differentiable_riemannZeta₁ z).pow 2)).mul ((hL z).pow 3)).mul (h₄ z hz).differentiableAt

private def reflectRight (R : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 < z.re then R z else R (1-z)

private theorem reflectRight_spec {R : ℂ → ℂ}
    (hR : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ R z)
    (hFE : ∀ z : ℂ, 0 < z.re → z.re < 1 → R z = R (1-z)) :
    Differentiable ℂ (reflectRight R) ∧
    (∀ z, reflectRight R (1-z) = reflectRight R z) := by
  have hr (z : ℂ) (hz : 0 < z.re) : reflectRight R z = R z := ite_eq_left hz
  have hl (z : ℂ) (hz : z.re < 1) : reflectRight R z = R (1-z) := by
    by_cases he : 0 < z.re
    · exact (hr z he).trans (hFE z he hz)
    · exact ite_eq_right he
  constructor
  · intro z
    by_cases hz : 0 < z.re
    · exact (hR z hz).congr_of_eventuallyEq
        (by filter_upwards [(isOpen_lt (f := fun _ : ℂ => (0:ℝ)) continuous_const continuous_re).mem_nhds (x := z) hz] with y hy; exact hr y hy)
    · have hz' : z.re < 1 := by linarith
      have hd : DifferentiableAt ℂ (fun y : ℂ => R (1-y)) z :=
        (hR (1-z) (by simp [sub_re]; linarith)).comp z (by fun_prop)
      exact hd.congr_of_eventuallyEq
        (by filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds (x := z) hz'] with y hy; exact hl y hy)
  · intro z
    by_cases hz : 0 < z.re
    · rw [hl (1-z) (by simp [sub_re]; linarith), hr z hz]; ring_nf
    · rw [hl z (by linarith), hr (1-z) (by simp [sub_re]; linarith)]

private theorem reflectRight_growth {R : ℂ → ℂ}
    (hFE : ∀ z, reflectRight R (1-z) = reflectRight R z)
    {A : ℝ} (hA : 0 < A)
    (hg : ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, 1/2 ≤ z.re → ‖z‖ ≤ r →
      ‖R z‖ ≤ Real.exp (A*r*Real.log (r+2))) :
    ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖reflectRight R z‖ ≤ Real.exp ((4*A)*r*Real.log (r+2)) := by
  intro r hr z hz
  have hh (w : ℂ) (hw : 1/2 ≤ w.re) (hw' : ‖w‖ ≤ 2*r) :
      ‖reflectRight R w‖ ≤ Real.exp ((4*A)*r*Real.log (r+2)) := by
    rw [reflectRight, ite_eq_left (show 0 < w.re by linarith)]
    apply (hg (2*r) (by linarith) w hw hw').trans
    apply Real.exp_le_exp.mpr
    have hlog : Real.log (2*r+2) ≤ 2*Real.log (r+2) := by
      calc
        _ ≤ Real.log ((r+2)^2) := Real.log_le_log (by linarith) (by nlinarith [sq_nonneg r])
        _ = _ := by rw [Real.log_pow]; norm_num
    have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ A*(2*r) by positivity)
    linarith
  by_cases hw : 1/2 ≤ z.re
  · exact hh z hw (by linarith)
  · rw [← hFE z]
    apply hh (1-z) (by simp [sub_re]; linarith)
    calc
      ‖1-z‖ ≤ ‖(1:ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ 2*r := by rw [norm_one]; linarith

/-- Construct the entire Watkins completion from the actual right-hand formula,
a reflection identity on the open overlap, and growth on Re(s) ≥ 1/2. -/
def WatkinsFourthPowerEulerInputs.ofRightProduct {Q V : ℝ} (D : AdjointLData Q V)
    (Q₄ : ℝ) (hQ₄ : 0 < Q₄) (L₄ : ℂ → ℂ) (h₄ : AnalyticOnNhd ℂ L₄ {z : ℂ | 0 < z.re})
    (roots₄ : ℕ → List ℂ) (hd : ∀ p, Nat.Prime p → (roots₄ p).length ≤ 5)
    (hn : ∀ p, Nat.Prime p → ∀ a ∈ roots₄ p, ‖a‖ ≤ 1)
    (hloc : ∀ p, Nat.Prime p → WatkinsAuxiliaryLocalData (D.root p) (roots₄ p))
    (heuler : ∀ z : ℂ, 1 < z.re →
      HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor roots₄ p z) (L₄ z))
    (hFE : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      watkinsRegularizedRight Q Q₄ D.L L₄ z = watkinsRegularizedRight Q Q₄ D.L L₄ (1-z))
    (hg : ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, 1/2 ≤ z.re → ‖z‖ ≤ r →
      ‖watkinsRegularizedRight Q Q₄ D.L L₄ z‖ ≤ Real.exp (A*r*Real.log (r+2))) :
    WatkinsFourthPowerEulerInputs D := by
  let R := watkinsRegularizedRight Q Q₄ D.L L₄
  have hs := reflectRight_spec (R := R) (fun _ hz => regularizedRight_diff Q Q₄ D.entire h₄ hz) hFE
  refine ⟨Q₄, hQ₄, L₄, h₄, roots₄, hd, hn, hloc, heuler, reflectRight R, hs.1,
    fun z hz hne => ?_, hs.2, ?_⟩
  · rw [reflectRight, ite_eq_left hz]
    exact watkinsRegularizedRight_eq Q Q₄ D.L L₄ hne
  · obtain ⟨A, hA, h⟩ := hg
    exact ⟨4*A, by positivity, reflectRight_growth hs.2 hA h⟩

end
end AbcLFunctions

