import ConditionalGoldbach.Proofs.HadamardApproximation
import AbcLFunctions.WatkinsExplicitFormula

/-! The real-zero contribution to Watkins's inequality, obtained by a finite-disk
Hadamard estimate. The growth hypothesis is a bound for the actual completed function. -/

namespace AbcLFunctions
open Complex Filter Metric Set MeromorphicOn
open scoped Topology
noncomputable section

private theorem disk_divisor_eq_order {f : ℂ → ℂ} {U : Set ℂ} (h : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) : divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [h.divisor_apply hz]
  by_cases H : analyticOrderAt f z = ⊤
  · simp [analyticOrderNatAt, H]
  · rw [← Nat.cast_analyticOrderNatAt H]
    simp

private def zeroDifferenceKernel (σ : ℝ) (z : ℂ) :=
  (1 / ((σ : ℂ)-z) - 1 / (((1-σ : ℝ) : ℂ)-z)).re

private theorem zeroDifferenceKernel_nonneg {σ : ℝ} (hσ : 1 < σ) {z : ℂ}
    (hz : z.re ∈ Icc (0:ℝ) 1) : 0 ≤ zeroDifferenceKernel σ z := by
  unfold zeroDifferenceKernel
  simp only [one_div, sub_re, inv_re, ofReal_re]
  exact sub_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg (by linarith [hz.1])
    (normSq_nonneg _)).trans (div_nonneg (by linarith [hz.2]) (normSq_nonneg _)))

/-- For an entire function of growth log M(r) = o(r²) with zeros in the
closed strip, each finite set of zeros contributes a lower bound for the
difference of its two logarithmic derivatives. -/
private theorem shifted_real_zero_sum_le_logDeriv_difference (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf₀ : f 0 ≠ 0) (hstrip : ∀ z, f z = 0 → (z+2).re ∈ Icc (0:ℝ) 1)
    (M : ℝ → ℝ) (hM : ∀ᶠ r : ℝ in atTop, ‖f 0‖ < M r ∧ ∀ z ∈ sphere (0:ℂ) (8*r), ‖f z‖ ≤ M r)
    (hlim : Tendsto (fun r : ℝ => Real.log (M r / ‖f 0‖) / r^2) atTop (𝓝 0))
    {σ : ℝ} (hσ : 1 < σ) (Z : Finset ℂ) (hZ : ∀ z ∈ Z, 0 < analyticOrderNatAt f z) :
    ∑ z ∈ Z, (analyticOrderNatAt f z : ℝ) * zeroDifferenceKernel σ (z+2) ≤
      (logDeriv f ((σ:ℂ)-2) - logDeriv f (((1-σ:ℝ):ℂ)-2)).re := by
  classical
  let u : ℂ := (σ:ℂ)-2
  let v : ℂ := ((1-σ:ℝ):ℂ)-2
  let B := 1 + ‖u‖ + ‖v‖ + ∑ z ∈ Z, ‖z‖
  have hfu : f u ≠ 0 := fun he => (not_le.mpr hσ) (by simpa [u] using (hstrip u he).2)
  have hfv : f v ≠ 0 := by
    intro he
    have h : 0 ≤ 1-σ := by simpa [v] using (hstrip v he).1
    linarith
  let S := ∑ z ∈ Z, (analyticOrderNatAt f z : ℝ) * zeroDifferenceKernel σ (z+2)
  let L := (logDeriv f u - logDeriv f v).re
  have hle : ∀ᶠ r : ℝ in atTop,
      S ≤ L + 4 * (Real.log (M r / ‖f 0‖) / r^2) * ‖u-v‖ := by
    filter_upwards [eventually_gt_atTop B, hM] with r hr hrM
    have hsum : 0 ≤ ∑ z ∈ Z, ‖z‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    dsimp only [B] at hr
    have hr₀ : 0 < r := by linarith [norm_nonneg u, norm_nonneg v]
    let U := closedBall (0:ℂ) (4*r)
    let D := divisor f U
    let Y := (D.finiteSupport (isCompact_closedBall ..)).toFinset
    have ha : AnalyticOnNhd ℂ f U := fun z _ => hf.analyticAt z
    have hval {z : ℂ} (hz : z ∈ U) : D z = (analyticOrderNatAt f z : ℤ) :=
      disk_divisor_eq_order ha hz
    have hmem {z : ℂ} (hz : z ∈ Z) : z ∈ U := by
      apply mem_closedBall_zero_iff.mpr
      have hb := Finset.single_le_sum (f := fun z : ℂ => ‖z‖) (fun z _ => norm_nonneg z) hz
      linarith [norm_nonneg u, norm_nonneg v]
    have hsub : Z ⊆ Y := by
      intro z hz
      apply (D.finiteSupport (isCompact_closedBall ..)).mem_toFinset.mpr
      change D z ≠ 0
      rw [hval (hmem hz)]
      exact_mod_cast (hZ z hz).ne'
    let term (z : ℂ) := (D z : ℂ) * (1/(u-z)-1/(v-z))
    have hterm (z : ℂ) : (term z).re = (D z : ℝ) * zeroDifferenceKernel σ (z+2) := by
      have ht (x : ℂ) : x-2-z = x-(z+2) := by ring
      simp [term, u, v, zeroDifferenceKernel, ht, Complex.mul_re]
    have hSY : S ≤ (∑ z ∈ Y, term z).re := by
      rw [Complex.re_sum]
      unfold S
      calc
        _ = ∑ z ∈ Z, (term z).re := Finset.sum_congr rfl fun z hz => by
          rw [hterm, hval (hmem hz)]; norm_cast
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (by
          intro z hy _
          have hsup := (D.finiteSupport (isCompact_closedBall ..)).mem_toFinset.mp hy
          have hd := hval (D.supportWithinDomain hsup)
          have hpos : analyticOrderNatAt f z ≠ 0 := by
            intro he
            exact hsup (by change D z = 0; simp [hd,he])
          rw [hterm, hd]
          exact mul_nonneg (by positivity) (zeroDifferenceKernel_nonneg hσ
            (hstrip z (apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos))))
    have happ := ConditionalGoldbach.logarithmicDerivative_disk_approximation f hf hf₀ r (M r) hr₀
      hrM.1 hrM.2 u v (mem_ball_zero_iff.mpr (by linarith [norm_nonneg v]))
      (mem_ball_zero_iff.mpr (by linarith [norm_nonneg u])) hfu hfv
    change ‖(logDeriv f u - logDeriv f v) - ∑ z ∈ Y, term z‖ ≤ _ at happ
    have hre := Complex.re_le_norm ((∑ z ∈ Y, term z) - (logDeriv f u - logDeriv f v))
    rw [Complex.sub_re, norm_sub_rev] at hre
    dsimp only [L]
    rw [mul_div_assoc] at happ
    linarith only [hSY, hre, happ]
  have hlim' := (tendsto_const_nhds (x := L)).add ((hlim.const_mul 4).mul_const ‖u-v‖)
  change S ≤ L
  exact ge_of_tendsto (by simpa only [mul_zero, zero_mul, add_zero] using hlim') hle

/-- A symmetric entire completion gives both the zero at β and its reflected
zero at 1-β. Their finite-disk contributions already force this bound. -/
theorem triple_zero_le_completed_logDeriv (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf₀ : f 2 ≠ 0) (hFE : ∀ z, f (1-z) = f z)
    (hstrip : ∀ z, f z = 0 → z.re ∈ Icc (0:ℝ) 1)
    (M : ℝ → ℝ) (hM : ∀ᶠ r : ℝ in atTop, ‖f 2‖ < M r ∧ ∀ z ∈ sphere (0:ℂ) (8*r), ‖f (z+2)‖ ≤ M r)
    (hlim : Tendsto (fun r : ℝ => Real.log (M r / ‖f 2‖) / r^2) atTop (𝓝 0))
    {β σ : ℝ} (hb : 1/2 < β) (hb' : β < 1) (hσ : 1 < σ)
    (hm : 3 ≤ analyticOrderNatAt f (β:ℂ)) : 3/(σ-β) ≤ (logDeriv f (σ:ℂ)).re := by
  classical
  let r (z : ℂ) := 1-z
  have he : f ∘ r = f := funext hFE
  have dr (z : ℂ) : HasDerivAt r (-1) z := by simpa [r] using (hasDerivAt_id z).const_sub 1
  have hord : analyticOrderNatAt f ((1-β:ℝ):ℂ) = analyticOrderNatAt f (β:ℂ) := by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := r) (z₀ := (β:ℂ))
      (show AnalyticAt ℂ r (β:ℂ) by dsimp [r]; fun_prop) (by rw [(dr _).deriv]; norm_num)
    simpa [analyticOrderNatAt, he, r] using congrArg ENat.toNat h.symm
  have hLog : logDeriv f ((1-σ:ℝ):ℂ) = -logDeriv f (σ:ℂ) := by
    have h := logDeriv_comp (f := f) (g := r) (x := (σ:ℂ)) (hf _) (dr _).differentiableAt
    rw [he, (dr _).deriv, mul_neg_one] at h
    change logDeriv f (σ:ℂ) = -logDeriv f (1-(σ:ℂ)) at h
    simp only [ofReal_sub, ofReal_one]
    linear_combination h
  let b : ℂ := β
  let b' : ℂ := (1-β:ℝ)
  have hne : b ≠ b' := by
    intro h
    have h' : β = 1-β := Complex.ofReal_injective h
    linarith
  let τ (z : ℂ) := z+2
  let g := f ∘ τ
  have dτ (z : ℂ) : HasDerivAt τ 1 z := (hasDerivAt_id z).add_const 2
  have hg : Differentiable ℂ g := hf.comp (fun z => (dτ z).differentiableAt)
  have go (z : ℂ) : analyticOrderNatAt g (z-2) = analyticOrderNatAt f z := by
    have h := analyticOrderAt_comp_of_deriv_ne_zero (f := f) (g := τ) (z₀ := z-2)
      (show AnalyticAt ℂ τ (z-2) by dsimp [τ]; fun_prop) (by rw [(dτ _).deriv]; norm_num)
    simpa [g, τ, analyticOrderNatAt] using congrArg ENat.toNat h
  have gl (z : ℂ) : logDeriv g (z-2) = logDeriv f z := by
    simpa [g,τ,(dτ _).deriv] using
      (logDeriv_comp (f := f) (g := τ) (x := z-2) (hf _) (dτ _).differentiableAt)
  have hc := shifted_real_zero_sum_le_logDeriv_difference g hg
    (by simpa [g,τ] using hf₀) (fun z hz => hstrip _ hz) M
    (by simpa [g,τ] using hM) (by simpa [g,τ] using hlim) hσ {b-2,b'-2} (by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · rw [go]; change 0 < analyticOrderNatAt f (β:ℂ); omega
      · rw [go]; change 0 < analyticOrderNatAt f ((1-β:ℝ):ℂ); rw [hord]; omega)
  rw [Finset.sum_pair (sub_left_inj.not.mpr hne), go, go, sub_add_cancel, sub_add_cancel, gl, gl] at hc
  have hk (y : ℝ) : zeroDifferenceKernel σ (y:ℂ) = 1/(σ-y) - 1/(1-σ-y) := by
    unfold zeroDifferenceKernel; norm_cast
  rw [Complex.sub_re, hLog, Complex.neg_re] at hc
  dsimp only [b,b'] at hc
  rw [hord, hk, hk] at hc
  have h₁ : 1-σ-β = -(σ-(1-β)) := by ring
  have h₂ : 1-σ-(1-β) = -(σ-β) := by ring
  rw [h₁,h₂,div_neg,div_neg,sub_neg_eq_add,sub_neg_eq_add] at hc
  have hm' : (3:ℝ) ≤ analyticOrderNatAt f (β:ℂ) := by exact_mod_cast hm
  have hd : 0 < σ-β := by linarith
  have hd' : 0 < σ-(1-β) := by linarith
  have hlow := mul_le_mul_of_nonneg_right hm' (one_div_nonneg.mpr hd.le)
  have hoth := mul_nonneg (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt f (β:ℂ))) (one_div_nonneg.mpr hd'.le)
  simp only [mul_add] at hc
  rw [div_eq_mul_one_div]
  linarith only [hc, hlow, hoth]

private lemma log_scaled_radius_div_tendsto :
    Tendsto (fun R : ℝ => Real.log (8*R+2)/R) atTop (𝓝 0) := by
  have hlin : Tendsto (fun R : ℝ => 8*R+2) atTop atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop ((b-2)/8)] with R hR
    linarith
  have hh := (Real.tendsto_pow_log_div_mul_add_atTop (1/8) (-1/4) 1 (by norm_num)).comp hlin
  convert hh using 1
  funext R
  simp only [Function.comp_def,pow_one]
  congr 1
  ring

private lemma hadamard_error_tendsto (A B d : ℝ) :
    Tendsto (fun R : ℝ => (4*(A*(8*R)*Real.log (8*R+2)+B)/R^2)*d) atTop (𝓝 0) := by
  have hi : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hh := ((log_scaled_radius_div_tendsto.const_mul (32*A)).add
    ((hi.pow 2).const_mul (4*B))).mul_const d
  simp only [mul_zero,zero_pow (by decide : (2 : ℕ)≠0),zero_add,zero_mul] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  field_simp
  ring



/-- A classical order-one disk bound suffices for the finite-disk estimate. -/
theorem triple_zero_le_logDeriv_of_disk_growth (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (hf₀ : f 2 ≠ 0) (hFE : ∀ z, f (1-z) = f z)
    (hstrip : ∀ z, f z = 0 → z.re ∈ Icc (0:ℝ) 1)
    {A : ℝ} (hA : 0 < A) (hgrowth : ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, ‖z‖ ≤ r →
      ‖f z‖ ≤ Real.exp (A*r*Real.log (r+2)))
    {β σ : ℝ} (hb : 1/2 < β) (hb' : β < 1) (hσ : 1 < σ)
    (hm : 3 ≤ analyticOrderNatAt f (β:ℂ)) : 3/(σ-β) ≤ (logDeriv f (σ:ℂ)).re := by
  let M (r : ℝ) := Real.exp ((4*A)*(8*r)*Real.log (8*r+2) + ‖f 2‖ + 1)
  apply triple_zero_le_completed_logDeriv f hf hf₀ hFE hstrip M _ _ hb hb' hσ hm
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have hpos : 0 < (4*A)*(8*r)*Real.log (8*r+2) := by
      exact mul_pos (mul_pos (by positivity) (by linarith)) (Real.log_pos (by linarith))
    constructor
    · dsimp [M]
      linarith [Real.add_one_le_exp ((4*A)*(8*r)*Real.log (8*r+2) + ‖f 2‖ + 1)]
    · intro z hz
      have Hnorm : ‖z+(2:ℂ)‖ ≤ 16*r := by
        have h := norm_add_le z (2:ℂ)
        rw [mem_sphere_zero_iff_norm.mp hz] at h
        norm_num at h
        linarith
      apply (hgrowth (16*r) (by linarith) _ Hnorm).trans
      have hlog := Real.log_le_log (by linarith : 0 < 16*r+2)
        (show 16*r+2 ≤ (8*r+2)^2 by nlinarith [sq_nonneg r])
      rw [Real.log_pow] at hlog
      apply Real.exp_le_exp.mpr
      have h := mul_le_mul_of_nonneg_left hlog (show 0 ≤ A*(16*r) by positivity)
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, norm_nonneg (f 2)]
  · let B := ‖f 2‖+1-Real.log ‖f 2‖
    have hh := hadamard_error_tendsto (4*A) B (1/4)
    apply hh.congr'
    filter_upwards [] with r
    dsimp only [M, B]
    rw [Real.log_div (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr hf₀), Real.log_exp]
    ring

end
end AbcLFunctions
