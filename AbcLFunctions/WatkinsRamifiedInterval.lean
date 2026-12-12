import AbcLFunctions.WatkinsEulerFourthPower
import AbcLFunctions.WatkinsRamifiedLoss

/-! Deduction of the Frey interval from the classical non-CM symmetric-fourth-power
completion, using finite disks instead of assuming an explicit formula over zeros. -/

namespace AbcLFunctions
open Complex Set Filter
open scoped Topology
noncomputable section

/-- Analytic properties of Watkins's non-CM auxiliary product. The conductor, the fourth
power, and its entire pole-cleared completion are exhibited explicitly. -/
structure WatkinsCompletionData (Q : ℝ) (L : ℂ → ℂ) where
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

theorem watkins_triple_zero_excess_with_loss {Q β : ℝ} (hQ : 142 ≤ Q)
    (hβ : β ∈ Ico (watkinsPoint Q) 1) :
    2/(watkinsSigma Q-1) + (5/2+1/100)*Real.log Q < 3/(watkinsSigma Q-β) := by
  let ℓ := Real.log Q
  have hl : 0 < ℓ := Real.log_pos (by linarith)
  have hσ := (watkinsSigma_bounds hQ).1
  have hβ' : 1 - 1/(25*ℓ) ≤ β := hβ.1
  have hd : 0 < watkinsSigma Q-β := by linarith [hβ.2]
  have hu : watkinsSigma Q-β ≤ 11/(50*ℓ) := by
    change 1 + 9/(50*ℓ) - β ≤ _
    linarith only [hβ', show 9/(50*ℓ) + 1/(25*ℓ) = 11/(50*ℓ) by field_simp; ring]
  have hleft : 2/(watkinsSigma Q-1) = (100/9)*ℓ := by
    change 2/(1+9/(50*ℓ)-1) = _
    field_simp
    ring
  have hr : 3/(11/(50*ℓ)) ≤ 3/(watkinsSigma Q-β) := div_le_div_of_nonneg_left (by norm_num) hd hu
  have he : 3/(11/(50*ℓ)) = (150/11)*ℓ := by field_simp; ring
  rw [hleft]
  change (100/9)*ℓ + (5/2+1/100)*ℓ < _
  linarith


theorem WatkinsCompletionData.nonzero_on_interval_of_euler_loss {Q : ℝ} {L : ℂ → ℂ}
    (H : WatkinsCompletionData Q L) (hL : Differentiable ℂ L) (hQ : 142 ≤ Q)
    (heuler : (logDeriv (watkinsAuxiliaryProduct L H.fourth) (watkinsSigma Q : ℂ)).re ≤ Real.log Q/100)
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
  linarith only [hlogR,hcond,htriple,heuler,watkins_triple_zero_excess_with_loss hQ hb,
    watkins_archimedean_bound hs (watkinsSigma_bounds hQ).2]


/-- The usual Watkins interval, for large conductors, needs the trace
positivity only outside m. At every omitted prime only the fourth-power
degree and the bounds on individual inverse roots enter. -/
theorem watkins_interval_of_good_primes (K : ℝ) (hK : 0<K) :
    ∃ Q₀ : ℝ, ∀ {Q V : ℝ}, Q₀ ≤ Q → ∀ (D : AdjointLData Q V)
      (H : WatkinsCompletionData Q D.L) (m : ℕ), m ≠ 0 → (m:ℝ) ≤ K*Q →
      ∀ R : ℕ → List ℂ, (∀ p, p.Prime → (R p).length ≤ 5) →
      (∀ p, p.Prime → ∀ r ∈ R p, ‖r‖ ≤ 1) →
      (∀ x : ℝ, 1<x → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p (x:ℂ)) (H.fourth (x:ℂ))) →
      (∀ p, p.Prime → p ∉ m.primeFactors → ∀ k : ℕ, 0 ≤ ((watkinsAuxiliaryRoots (D.root p) (R p)).map fun r => r^k).sum.re) →
      ∀ β ∈ Ico (watkinsPoint Q) 1, D.L (β:ℂ) ≠ 0 := by
  obtain ⟨B,hB⟩ := good_prime_traces_eventual_logDeriv_bound 16 K (1/100) hK (by norm_num)
  refine ⟨max B 142,fun hQ D H m hm hscale R hd hn he ht β hb => ?_⟩
  have h142 := (le_max_right B 142).trans hQ
  apply H.nonzero_on_interval_of_euler_loss D.entire h142 _ hb
  rw [div_eq_inv_mul,← one_div (100:ℝ)]
  apply hB _ ((le_max_left B 142).trans hQ) m hm hscale (fun p => watkinsAuxiliaryRoots (D.root p) (R p))
    _ _ ht (watkinsAuxiliaryProduct D.L H.fourth) _ _ (watkinsSigma_bounds h142).1
  · intro p hp r hr
    simp only [watkinsAuxiliaryRoots, List.mem_append, List.mem_cons, List.not_mem_nil,or_false] at hr
    rcases hr with ((((h|h)|h)|h)|h)|h
    · simp [h]
    · simp [h]
    · exact D.local_root_norm p hp r h
    · exact D.local_root_norm p hp r h
    · exact D.local_root_norm p hp r h
    · exact hn p hp r h
  · intro p hp
    have h := D.local_degree p (Nat.prime_of_mem_primeFactors hp)
    have h' := hd p (Nat.prime_of_mem_primeFactors hp)
    simp only [watkinsAuxiliaryRoots,List.length_append,List.length_cons,List.length_nil] 
    omega
  · intro x hx
    have hz := riemannZeta_eulerProduct_hasProd (s := (x:ℂ)) hx
    have h₂ := D.eulerProduct (x:ℂ) hx
    convert ((((hz.mul hz).mul h₂).mul h₂).mul h₂).mul (he x hx) using 1
    · funext p
      simp [symmetricSquareEulerFactor,watkinsAuxiliaryRoots,mul_assoc]
    · change riemannZeta (x:ℂ)^2 * D.L (x:ℂ)^3 * H.fourth (x:ℂ) = _
      ring

end
end AbcLFunctions
