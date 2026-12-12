import AbcLFunctions.WatkinsCompletion
import AbcLFunctions.WatkinsHadamard

/-! Deduction of the Frey interval from the classical non-CM symmetric-fourth-power
completion, using finite disks instead of assuming an explicit formula over zeros. -/

namespace AbcLFunctions
open Complex Set Filter
open scoped Topology
noncomputable section

/-- Analytic properties of Watkins's non-CM auxiliary product. The conductor, the fourth
power, and its entire pole-cleared completion are exhibited explicitly. -/
structure WatkinsFourthPowerData (Q : ℝ) (L : ℂ → ℂ) where
  conductor : ℝ
  conductor_pos : 0 < conductor
  conductor_le : conductor ≤ Q^2
  fourth : ℂ → ℂ
  analytic_fourth : AnalyticOnNhd ℂ fourth {z : ℂ | 0 < z.re}
  completed : ℂ → ℂ
  entire : Differentiable ℂ completed
  completion_eq : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
    completed z = watkinsCompletionFactor Q conductor z * watkinsAuxiliaryProduct L fourth z
  reflection : ∀ z, completed (1-z) = completed z
  nonzero_right : ∀ z : ℂ, 1 < z.re → completed z ≠ 0
  growth : ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, ‖z‖ ≤ r →
    ‖completed z‖ ≤ Real.exp (A*r*Real.log (r+2))
  euler_sign : (logDeriv (watkinsAuxiliaryProduct L fourth) (watkinsSigma Q : ℂ)).re ≤ 0

theorem WatkinsFourthPowerData.nonzero_on_interval {Q : ℝ} {L : ℂ → ℂ}
    (H : WatkinsFourthPowerData Q L) (hL : Differentiable ℂ L) (hQ : 142 ≤ Q)
    {β : ℝ} (hb : β ∈ Ico (watkinsPoint Q) 1) : L (β:ℂ) ≠ 0 := by
  let P := watkinsAuxiliaryProduct L H.fourth
  let σ := watkinsSigma Q
  have hs := (watkinsSigma_bounds hQ).1
  have hb₀ : 1/2 < β := by linarith [watkinsPoint_lower hQ,hb.1]
  have hP {z : ℂ} (hzpos : 0 < z.re) (hz : z ≠ 1) : AnalyticAt ℂ P z := by
    have hζ : AnalyticAt ℂ riemannZeta z :=
      DifferentiableOn.analyticAt (s := {1}ᶜ) (fun v hv => (differentiableAt_riemannZeta hv).differentiableWithinAt)
        (isOpen_compl_singleton.mem_nhds hz)
    exact ((hζ.pow 2).mul ((hL.analyticAt z).pow 3)).mul (H.analytic_fourth z hzpos)
  have hnear {z : ℂ} (hz : 0 < z.re) (hz' : z ≠ 1) :
      H.completed =ᶠ[𝓝 z] watkinsCompletionFactor Q H.conductor * P := by
    filter_upwards [(show ∀ᶠ w : ℂ in 𝓝 z, 0 < w.re from (isOpen_lt continuous_const continuous_re).mem_nhds hz),
      (show ∀ᶠ w : ℂ in 𝓝 z, w ≠ 1 from isOpen_ne.mem_nhds hz')] with w hw hw'
    exact H.completion_eq _ hw hw'
  have hPN {x : ℝ} (hx : 1 < x) : P (x:ℂ) ≠ 0 := by
    have h := H.nonzero_right (x:ℂ) hx
    rw [H.completion_eq _ (by exact zero_lt_one.trans hx) (by exact_mod_cast hx.ne')] at h
    exact right_ne_zero_of_mul h
  have h₂ := hPN (by norm_num : (1:ℝ) < 2)
  change (riemannZeta ((2:ℝ):ℂ))^2 * (L ((2:ℝ):ℂ))^3 * H.fourth ((2:ℝ):ℂ) ≠ 0 at h₂
  norm_num only [ofReal_ofNat] at h₂
  have h₂L : L 2 ≠ 0 := fun h => h₂ (by simp [h])
  have h₂F : H.fourth 2 ≠ 0 := right_ne_zero_of_mul h₂
  intro hzero
  have horder := watkins_auxiliary_zero_multiplicity_right hQ hb hL H.analytic_fourth h₂L h₂F hzero
  have hb' : (β:ℂ) ≠ 1 := by exact_mod_cast hb.2.ne
  have hβpos : 0 < β := by linarith
  have hβord := analyticOrderAt_congr (hnear (z := (β:ℂ)) hβpos hb')
  rw [analyticOrderAt_mul (watkinsCompletionFactor_analytic Q H.conductor hβpos) (hP hβpos hb'),
    (watkinsCompletionFactor_analytic Q H.conductor hβpos).analyticOrderAt_eq_zero.mpr
      (watkinsCompletionFactor_ne_zero Q H.conductor hβpos hb.2.ne), zero_add] at hβord
  have hm : 3 ≤ analyticOrderNatAt H.completed (β:ℂ) := by
    simpa only [analyticOrderNatAt, hβord] using horder
  have hstrip (z : ℂ) (hz : H.completed z = 0) : z.re ∈ Icc (0:ℝ) 1 := by
    constructor
    · by_contra! hn
      exact (H.nonzero_right (1-z) (by simp; linarith)) ((H.reflection z).trans hz)
    · exact le_of_not_gt (fun hr => H.nonzero_right _ hr hz)
  obtain ⟨A,hA,hgrowth⟩ := H.growth
  have htriple := triple_zero_le_logDeriv_of_disk_growth H.completed H.entire (H.nonzero_right 2 (by norm_num))
    H.reflection hstrip hA hgrowth hb₀ hb.2 hs hm
  have hσ : 1 < σ := hs
  have hσ₀ : 0 < σ := zero_lt_one.trans hσ
  have hσ' : (σ:ℂ) ≠ 1 := by exact_mod_cast hσ.ne'
  have hlog := (logDeriv_congr_nhds (hnear (z := (σ:ℂ)) hσ₀ hσ')).self_of_nhds
  rw [logDeriv_mul _ (watkinsCompletionFactor_ne_zero Q H.conductor hσ₀ hσ.ne') (hPN hσ)
    (watkinsCompletionFactor_analytic Q H.conductor hσ₀).differentiableAt (hP hσ₀ hσ').differentiableAt] at hlog
  have hlogR := congrArg re hlog
  rw [Complex.add_re, watkinsCompletionFactor_logDeriv _ _ hσ] at hlogR
  have hcond := Real.log_le_log H.conductor_pos H.conductor_le
  rw [Real.log_pow] at hcond
  norm_num only [Nat.cast_ofNat] at hcond
  dsimp only [watkinsConductorLog, σ, P] at hlogR
  linarith only [hlogR,hcond,htriple,H.euler_sign,watkins_triple_zero_excess hQ hb,
    watkins_archimedean_bound hs (watkinsSigma_bounds hQ).2]

end
end AbcLFunctions
