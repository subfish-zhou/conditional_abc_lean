import AbcLFunctions.WatkinsZeroFree
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Analytic.Order

/-! The numerical and zero-multiplicity argument for Watkins's non-CM auxiliary product. -/

namespace AbcLFunctions
open Filter Set
open scoped Topology ComplexConjugate
noncomputable section

/-- The logarithmic derivative of the four archimedean Gamma factors in
Watkins's non-CM auxiliary product, with the chain-rule factors at half arguments. -/
def watkinsGammaDerivative (σ : ℝ) : ℝ :=
  3/2 * deriv (Real.log ∘ Real.Gamma) (σ/2) +
  4 * deriv (Real.log ∘ Real.Gamma) (σ+1) +
  3/2 * deriv (Real.log ∘ Real.Gamma) ((σ+1)/2) +
  deriv (Real.log ∘ Real.Gamma) (σ+2)

theorem deriv_logGamma_le_log {x : ℝ} (hx : 0 < x) :
    deriv (Real.log ∘ Real.Gamma) x ≤ Real.log x := by
  have hGamma := Real.Gamma_pos_of_pos hx
  have hd := (Real.hasDerivAt_Gamma_of_pos hx).differentiableAt
  have hs := Real.convexOn_log_Gamma.deriv_le_slope hx
    (show x+1 ∈ Ioi (0:ℝ) by exact show 0 < x+1 by linarith) (lt_add_one x)
    ((Real.differentiableAt_log hGamma.ne').comp x hd)
  simpa only [slope_def_field, Function.comp_apply, Real.Gamma_add_one hx.ne',
    Real.log_mul hx.ne' hGamma.ne', add_sub_cancel_right, add_sub_cancel_left, div_one] using hs

theorem watkins_archimedean_bound {σ : ℝ} (hσ : 1 < σ) (hσ' : σ ≤ 2) :
    2/σ - Real.log (32 * Real.pi^8) + watkinsGammaDerivative σ ≤ 0 := by
  have hψ {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :=
    (deriv_logGamma_le_log hx).trans (Real.log_le_log hx hxy)
  have h₁ := hψ (x := σ/2) (y := 1) (by linarith) (by linarith)
  have h₂ := hψ (x := σ+1) (y := 3) (by linarith) (by linarith)
  have h₃ := hψ (x := (σ+1)/2) (y := 2) (by linarith) (by linarith)
  have h₄ := hψ (x := σ+2) (y := 4) (by linarith) (by linarith)
  rw [Real.log_one] at h₁
  rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow] at h₄
  have hπ := Real.log_le_log (by norm_num : (0:ℝ)<3) Real.pi_gt_three.le
  have h₅ := Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3)
  have hdiv : 2/σ ≤ 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ Real.pi_pos.ne'),
    show (32:ℝ) = 2^5 by norm_num, Real.log_pow, Real.log_pow]
  unfold watkinsGammaDerivative
  push_cast at *
  linarith [Real.log_two_gt_d9]

/-- Evaluation point for extracting a single real zero from the logarithmic derivative. -/
def watkinsSigma (Q : ℝ) := 1 + 9 / (50 * Real.log Q)

theorem watkinsSigma_bounds {Q : ℝ} (hQ : 142 ≤ Q) :
    1 < watkinsSigma Q ∧ watkinsSigma Q ≤ 2 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2 ≤ Q by linarith)
  have hlog : 0 < Real.log Q := by linarith [Real.log_two_gt_d9]
  have h' : 9 / (50 * Real.log Q) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
    linarith [Real.log_two_gt_d9])
  unfold watkinsSigma
  exact ⟨lt_add_of_pos_right _ (by positivity), by linarith⟩

theorem watkins_triple_zero_excess {Q β : ℝ} (hQ : 142 ≤ Q)
    (hβ : β ∈ Ico (watkinsPoint Q) 1) :
    2/(watkinsSigma Q-1) + (5/2)*Real.log Q < 3/(watkinsSigma Q-β) := by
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
  change (100/9)*ℓ + (5/2)*ℓ < _
  linarith


/-- At an unramified prime set `u = α^(2k)`, so the other parameter is its
conjugate. This is the prime-power coefficient of minus the logarithmic derivative
of ζ² Sym²³ Sym⁴, apart from the positive factor log(p). -/
theorem watkins_good_prime_trace (u : ℂ) (hu : ‖u‖ = 1) :
    2 + 3 * (1 + u + conj u) +
      (1 + u + conj u + u^2 + (conj u)^2) = (((2+2*u.re)^2 : ℝ) : ℂ) := by
  have h : u * conj u = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
  have hs : u + conj u = ((2*u.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
    ring
  push_cast
  rw [show (2:ℂ)*(u.re:ℂ) = u + conj u by simpa using hs.symm]
  linear_combination -2*h

/-- The auxiliary product used in Watkins's non-CM argument, with its
three global factors regarded as functions of the complex variable. -/
def watkinsAuxiliaryProduct (L L₄ : ℂ → ℂ) : ℂ → ℂ := riemannZeta ^ 2 * L ^ 3 * L₄

private theorem entire_order_finite {G : ℂ → ℂ} (hG : Differentiable ℂ G) {w : ℂ}
    (hw : G w ≠ 0) (z : ℂ) : analyticOrderAt G z ≠ ⊤ :=
  AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := univ)
    (fun x _ => hG.analyticAt x) isPreconnected_univ (mem_univ w) (mem_univ z)
    (by rw [(hG.analyticAt w).analyticOrderAt_eq_zero.mpr hw]; simp)

theorem watkins_auxiliary_zero_multiplicity_right {L L₄ : ℂ → ℂ} {Q β : ℝ}
    (hQ : 142 ≤ Q) (hβ : β ∈ Ico (watkinsPoint Q) 1)
    (hL : Differentiable ℂ L) (h₄ : AnalyticOnNhd ℂ L₄ {z : ℂ | 0 < z.re})
    (h₂ : L 2 ≠ 0) (h₂' : L₄ 2 ≠ 0) (hz : L (β:ℂ) = 0) :
    3 ≤ analyticOrderNatAt (watkinsAuxiliaryProduct L L₄) (β:ℂ) := by
  have hb : (β : ℂ) ≠ 1 := by exact_mod_cast hβ.2.ne
  have ha : AnalyticAt ℂ riemannZeta (β:ℂ) := by
    apply DifferentiableOn.analyticAt (s := {1}ᶜ) _ (isOpen_compl_singleton.mem_nhds hb)
    exact fun z h => (differentiableAt_riemannZeta h).differentiableWithinAt
  have hf := entire_order_finite hL h₂ (β:ℂ)
  have hβpos : (β:ℂ) ∈ {z : ℂ | 0 < z.re} := by
    change 0 < β; linarith [watkinsPoint_lower hQ, hβ.1]
  have htwopos : (2:ℂ) ∈ {z : ℂ | 0 < z.re} := by change 0 < (2:ℂ).re; norm_num
  have hg := h₄.analyticOrderAt_ne_top_of_isPreconnected (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
    htwopos hβpos (by rw [(h₄ _ htwopos).analyticOrderAt_eq_zero.mpr h₂']; simp)
  have he : analyticOrderAt riemannZeta (β:ℂ) = 0 :=
    ha.analyticOrderAt_eq_zero.mpr (riemannZeta_ne_zero_on_watkins_interval hQ hβ)
  have hp : analyticOrderAt (riemannZeta ^ 2 * L ^ 3) (β:ℂ) ≠ ⊤ := by
    rw [analyticOrderAt_mul (ha.pow 2) ((hL.analyticAt _).pow 3),
      analyticOrderAt_pow ha, analyticOrderAt_pow (hL.analyticAt _), he,
      ← Nat.cast_analyticOrderNatAt hf]
    simpa using ENat.natCast_ne_top (3 * analyticOrderNatAt L (β:ℂ))
  have hζ : analyticOrderAt (riemannZeta ^ 2) (β:ℂ) ≠ ⊤ := by rw [analyticOrderAt_pow ha, he]; simp
  have hf' : analyticOrderAt (L ^ 3) (β:ℂ) ≠ ⊤ := by
    rw [analyticOrderAt_pow (hL.analyticAt _), ← Nat.cast_analyticOrderNatAt hf]
    simpa using ENat.natCast_ne_top (3 * analyticOrderNatAt L (β:ℂ))
  have hm : analyticOrderNatAt L (β:ℂ) ≠ 0 := by
    intro h
    apply ((hL.analyticAt _).analyticOrderAt_ne_zero.mpr hz)
    rw [← Nat.cast_analyticOrderNatAt hf, h, Nat.cast_zero]
  unfold watkinsAuxiliaryProduct
  rw [analyticOrderNatAt_mul ((ha.pow 2).mul ((hL.analyticAt _).pow 3)) (h₄ _ hβpos) hp hg,
    analyticOrderNatAt_mul (ha.pow 2) ((hL.analyticAt _).pow 3) hζ hf',
    analyticOrderNatAt_pow (hL.analyticAt _)]
  simp only [nsmul_eq_mul] at *
  omega

theorem watkins_auxiliary_zero_multiplicity {L L₄ : ℂ → ℂ} {Q β : ℝ}
    (hQ : 142 ≤ Q) (hβ : β ∈ Ico (watkinsPoint Q) 1)
    (hL : Differentiable ℂ L) (h₄ : Differentiable ℂ L₄)
    (h₂ : L 2 ≠ 0) (h₂' : L₄ 2 ≠ 0) (hz : L (β:ℂ) = 0) :
    3 ≤ analyticOrderNatAt (watkinsAuxiliaryProduct L L₄) (β:ℂ) :=
  watkins_auxiliary_zero_multiplicity_right hQ hβ hL (fun z _ => h₄.analyticAt z) h₂ h₂' hz

/-- Zeros in the open critical strip counted with their actual analytic multiplicity. -/
def watkinsZeroTerm (P : ℂ → ℂ) (σ : ℝ) (ρ : {z : ℂ // z.re ∈ Ioo (0:ℝ) 1}) : ℝ :=
  analyticOrderNatAt P ρ.val * (((σ:ℂ)-ρ.val)⁻¹).re

/-- The non-CM explicit formula on the real axis implies the Watkins interval.
The sum may omit boundary zeros, hence the upper inequality on its total. -/
theorem watkins_nonzero_of_explicit_formula {L L₄ : ℂ → ℂ} {Q Q₄ : ℝ}
    (hQ : 142 ≤ Q) (hQ₄ : 0 < Q₄) (hcond : Q₄ ≤ Q^2)
    (hL : Differentiable ℂ L) (h₄ : Differentiable ℂ L₄)
    (h₂ : L 2 ≠ 0) (h₂' : L₄ 2 ≠ 0)
    (hEuler : (logDeriv (watkinsAuxiliaryProduct L L₄) (watkinsSigma Q : ℂ)).re ≤ 0)
    {S : ℝ} (hzeros : HasSum (watkinsZeroTerm (watkinsAuxiliaryProduct L L₄) (watkinsSigma Q)) S)
    (hformula : S ≤ 2/(watkinsSigma Q-1) + 2/watkinsSigma Q + (3/2)*Real.log Q +
      (1/2)*Real.log Q₄ - Real.log (32*Real.pi^8) + watkinsGammaDerivative (watkinsSigma Q) +
      (logDeriv (watkinsAuxiliaryProduct L L₄) (watkinsSigma Q : ℂ)).re)
    {β : ℝ} (hβ : β ∈ Ico (watkinsPoint Q) 1) : L (β:ℂ) ≠ 0 := by
  intro hz
  let σ := watkinsSigma Q
  have hσ := watkinsSigma_bounds hQ
  have harch := watkins_archimedean_bound hσ.1 hσ.2
  have hlog := Real.log_le_log hQ₄ hcond
  rw [Real.log_pow] at hlog
  let b : {z : ℂ // z.re ∈ Ioo (0:ℝ) 1} :=
    ⟨(β:ℂ), (show 0 < β by linarith [watkinsPoint_lower hQ, hβ.1]), hβ.2⟩
  have hnonneg (ρ : {z : ℂ // z.re ∈ Ioo (0:ℝ) 1}) :
      0 ≤ watkinsZeroTerm (watkinsAuxiliaryProduct L L₄) σ ρ := by
    unfold watkinsZeroTerm
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [Complex.inv_re, Complex.sub_re, Complex.ofReal_re]
    exact div_nonneg (by dsimp [σ]; linarith [ρ.property.2, hσ.1]) (Complex.normSq_nonneg _)
  have hbS := hzeros.summable.le_tsum b (fun i _ => hnonneg i)
  rw [hzeros.tsum_eq] at hbS
  change (analyticOrderNatAt _ (β:ℂ) : ℝ) * (((σ:ℂ)-(β:ℂ))⁻¹).re ≤ S at hbS
  rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re] at hbS
  have hd : 0 < σ-β := by dsimp [σ]; linarith [hσ.1, hβ.2]
  have hm : (3:ℝ) ≤ analyticOrderNatAt (watkinsAuxiliaryProduct L L₄) (β:ℂ) := by
    exact_mod_cast watkins_auxiliary_zero_multiplicity hQ hβ hL h₄ h₂ h₂' hz
  have hlo := (mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hd.le)).trans hbS
  rw [← div_eq_mul_inv] at hlo
  dsimp only [σ] at hlo
  norm_num only [Nat.cast_ofNat] at hlog
  linarith only [watkins_triple_zero_excess hQ hβ, hlo, hformula, hEuler, harch, hlog]

end
end AbcLFunctions

