import AbcLFunctions.IncompleteAdjointAtOne
import AbcLFunctions.IncompleteAdjointWatkins
import AbcLFunctions.AdjointTwistComparison
import AbcLFunctions.ResidueEulerLoss

/-! The possible exceptional zero in Lemma 3.3, on a conductor-uniform disc. -/

namespace AbcLFunctions.TateLevelFrickeForms
open Complex Set Metric
noncomputable section

/-- Bounds for a holomorphic divided difference on a disc. The center of
division lies in the half disc, away from the contour. -/
private theorem slope_bound_on_disc {f : ℂ → ℂ} {R B : ℝ} {a : ℂ}
    (hR : 0 < R) (hB : 0 ≤ B) (ha : dist a 1 ≤ R / 2)
    (hf : ∀ z ∈ closedBall (1 : ℂ) R, AnalyticAt ℂ f z)
    (hbound : ∀ z ∈ closedBall (1 : ℂ) R, ‖f z‖ ≤ B) :
    ∀ z ∈ closedBall (1 : ℂ) R, ‖dslope f a z‖ ≤ 4 * B / R := by
  have haR : a ∈ closedBall (1 : ℂ) R := ha.trans (by linarith)
  have hd : DiffContOnCl ℂ (dslope f a) (ball 1 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hR.ne']
    exact fun z hz => ((hf z hz).dslope a).differentiableAt.differentiableWithinAt
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
  · intro w hw
    rw [frontier_ball _ hR.ne'] at hw
    have hwR := mem_sphere.mp hw
    have hwa : R / 2 ≤ dist w a := by linarith [dist_triangle w a 1]
    have hpos : 0 < dist w a := lt_of_lt_of_le (by linarith) hwa
    rw [dslope_of_ne _ (dist_pos.mp hpos), slope_def_field, norm_div, ← dist_eq_norm w a]
    apply (div_le_div₀ (by positivity) ((norm_sub_le _ _).trans
      (add_le_add (hbound _ hwR.le) (hbound _ haR))) (by linarith : 0 < R / 2) hwa).trans_eq
    field_simp
    ring
  · rwa [closure_ball _ hR.ne']

/-- The quotient by any zero within r = 1/(K T^5), T = 4+log N, has norm
bounded below throughout the same disc, including at the zero itself. -/
theorem incompleteAdjoint_exceptional_quotient (F : TateLevelFrickeForms) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (E : RationalCurve),
      let T := 4 + Real.log (curveAlgorithmicConductor E)
      let r := (K * T^5)⁻¹
      ∀ β : ℂ, ‖β - 1‖ ≤ r → F.incompleteAdjoint E β = 0 →
        ∀ z : ℂ, ‖z - 1‖ ≤ r →
          1/8 ≤ ‖dslope (F.incompleteAdjoint E) β z‖ ∧
          ‖dslope (F.incompleteAdjoint E) β z‖ ≤ K * T^4 := by
  obtain ⟨A, hA, hdisc⟩ := F.incompleteAdjoint_one_disc
  let K := 256 * (A + 1)
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hK, fun E => ?_⟩
  let T := 4 + Real.log (curveAlgorithmicConductor E)
  let R := T⁻¹
  let r := (K * T^5)⁻¹
  let L := F.incompleteAdjoint E
  change ∀ β : ℂ, ‖β-1‖ ≤ r → L β = 0 → ∀ z : ℂ, ‖z-1‖ ≤ r →
    1/8 ≤ ‖dslope L β z‖ ∧ ‖dslope L β z‖ ≤ K*T^4
  have hN : (1 : ℝ) ≤ curveAlgorithmicConductor E :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hT : 4 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hN]
  have hT₀ : 0 < T := by linarith
  have hR : 0 < R := inv_pos.mpr hT₀
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have hR₁ : R ≤ 1/4 := by simpa only [R, one_div] using inv_anti₀ (by norm_num) hT
  have hrhalf : r ≤ R/2 := by
    have hTpow : T ≤ T^5 := le_self_pow₀ (by linarith) (by decide)
    have hK₂ : 2 ≤ K := by dsimp [K]; linarith
    have H := inv_anti₀ (by positivity : 0 < 2*T)
      (mul_le_mul hK₂ hTpow hT₀.le hK₀.le)
    simpa only [r, R, mul_inv_rev, div_eq_mul_inv] using H
  have hrR : r ≤ R := hrhalf.trans (by linarith)
  have hana (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) R) : AnalyticAt ℂ L z := by
    have h := (abs_le.mp ((abs_re_le_norm (z-1)).trans (by simpa only [dist_eq_norm] using mem_closedBall.mp hz))).1
    rw [sub_re, one_re] at h
    exact F.incompleteAdjoint_analytic E z (show 0 < z.re by linarith)
  have hbound (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) R) : ‖L z‖ ≤ A*T^3 :=
    hdisc E z (by simpa only [mem_closedBall, dist_eq_norm, R, T] using hz)
  intro β hβ hzero
  change ‖β-1‖ ≤ r at hβ
  let g := dslope L β
  have hg (z : ℂ) (hz : z ∈ closedBall (1 : ℂ) R) : ‖g z‖ ≤ 4*A*T^4 := by
    have H := slope_bound_on_disc hR (by positivity : 0 ≤ A*T^3)
      (show dist β 1 ≤ R/2 by rw [dist_eq_norm]; exact hβ.trans hrhalf) hana hbound z hz
    exact H.trans_eq (by dsimp [R]; field_simp)
  let y : ℂ := ((1+r : ℝ) : ℂ)
  have hy : ‖y-1‖ = r := by simp [y, abs_of_pos hr]
  have hsmall (z : ℂ) (hz : ‖z-1‖ ≤ r) : z ∈ closedBall (1 : ℂ) R := by
    rw [mem_closedBall, dist_eq_norm]; exact hz.trans hrR
  have hnear (z : ℂ) (hz : ‖z-1‖ ≤ r) : ‖z-y‖ ≤ 2*r := by
    have H := norm_sub_le_norm_sub_add_norm_sub z 1 y
    rw [norm_sub_rev (1:ℂ) y, hy] at H
    linarith
  have hden : ‖y-β‖ ≤ 2*r := by rw [norm_sub_rev]; exact hnear β hβ
  have hfactor (z : ℂ) : (z-β) * g z = L z := by
    simpa only [g, smul_eq_mul] using sub_smul_dslope_of_zero (f := L) hzero z
  have htest : 1/4 ≤ ‖g y‖ := by
    have hl := F.incompleteAdjoint_lower_right_explicit E hr
    change r/(1+r) ≤ ‖L y‖ at hl
    rw [← hfactor y, norm_mul] at hl
    have H := hl.trans (mul_le_mul_of_nonneg_right hden (norm_nonneg _))
    have hlow : r/2 ≤ r/(1+r) := div_le_div_of_nonneg_left hr.le (by linarith) (by linarith)
    by_contra! h
    nlinarith only [hlow.trans H, mul_lt_mul_of_pos_left h hr]
  intro z hz
  change ‖z-1‖ ≤ r at hz
  have hdiff : ‖g z - g y‖ ≤ 1/8 := by
    have H := slope_bound_on_disc hR (by positivity : 0 ≤ 4*A*T^4)
      (show dist y 1 ≤ R/2 by rw [dist_eq_norm,hy]; exact hrhalf)
      (fun w hw => (hana w hw).dslope β) hg z (hsmall z hz)
    have he := sub_smul_dslope g y z
    rw [smul_eq_mul] at he
    rw [← he, norm_mul]
    apply (mul_le_mul (hnear z hz) H (norm_nonneg _) (by positivity)).trans
    dsimp only [r,R]
    field_simp
    dsimp only [K]
    nlinarith only [pow_pos hT₀ 5, mul_pos hA (pow_pos hT₀ 5)]
  change 1/8 ≤ ‖g z‖ ∧ ‖g z‖ ≤ K*T^4
  refine ⟨?_, (hg z (hsmall z hz)).trans (mul_le_mul_of_nonneg_right
    (by dsimp [K]; linarith) (by positivity))⟩
  have H := norm_sub_norm_le (g y) (g z)
  rw [norm_sub_rev] at H
  linarith

/-- In this conductor-uniform disc all zeros are simple, and there is at
most one. This assertion counts complex zeros of the actual incomplete
adjoint, including those of curves with complex multiplication. -/
theorem incompleteAdjoint_at_most_one_simple_zero (F : TateLevelFrickeForms) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (E : RationalCurve),
      let r := (K * (4 + Real.log (curveAlgorithmicConductor E))^5)⁻¹
      ∀ β : ℂ, ‖β-1‖ ≤ r → F.incompleteAdjoint E β = 0 →
        deriv (F.incompleteAdjoint E) β ≠ 0 ∧
        ∀ z : ℂ, ‖z-1‖ ≤ r → F.incompleteAdjoint E z = 0 → z = β := by
  obtain ⟨K, hK, H⟩ := F.incompleteAdjoint_exceptional_quotient
  refine ⟨K, hK, fun E => ?_⟩
  dsimp only
  intro β hβ hβ₀
  have h := H E β hβ hβ₀
  have hn (z : ℂ) (hz : ‖z-1‖ ≤ (K * (4 + Real.log (curveAlgorithmicConductor E))^5)⁻¹) :
      dslope (F.incompleteAdjoint E) β z ≠ 0 :=
    norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/8).trans_le (h z hz).1)
  refine ⟨by simpa using hn β hβ, fun z hz hz₀ => ?_⟩
  have he := sub_smul_dslope_of_zero (f := F.incompleteAdjoint E) hβ₀ z
  rw [smul_eq_mul, hz₀] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (hn z hz))

/-- A polylogarithmic lower bound for the residue, with one possible real
exceptional zero. In that case its distance from one gives both a lower
and an upper bound for the same residue, with explicit local loss. -/
theorem residue_lower_or_simple_real_zero (F : TateLevelFrickeForms) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ E : RationalCurve,
      let T := 4 + Real.log (curveAlgorithmicConductor E)
      let D := 1 + ((2 * curveAlgorithmicConductor E).primeFactors.card : ℝ)
      let r := (K * T^5)⁻¹
      c / (T^5 * D) ≤ F.incompleteAdjointResidue E ∨
        ∃ β ∈ Ico (1-r) (1:ℝ), F.incompleteAdjoint E (β:ℂ) = 0 ∧
          deriv (F.incompleteAdjoint E) (β:ℂ) ≠ 0 ∧
          (∀ z : ℂ, ‖z-1‖ ≤ r → F.incompleteAdjoint E z = 0 → z = (β:ℂ)) ∧
          (1-β) / (8*D) ≤ F.incompleteAdjointResidue E ∧
          F.incompleteAdjointResidue E ≤ K*T^4*(1-β) := by
  obtain ⟨K, hK, hquot⟩ := F.incompleteAdjoint_exceptional_quotient
  obtain ⟨a, ha, hwat⟩ := F.incompleteAdjoint_log_lower_of_no_real_zero
  have hK₀ := zero_lt_one.trans_le hK
  refine ⟨K, a/K, hK, div_pos ha hK₀, fun E => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  let T := 4 + Real.log N
  let S := (2 * curveAlgorithmicConductor E).primeFactors
  let D := 1 + (S.card : ℝ)
  let r := (K*T^5)⁻¹
  let L := F.incompleteAdjoint E
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hT : 4 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hN]
  have hT₀ : 0 < T := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hr : 0 < r := by dsimp [r]; positivity
  let P := ∏ p ∈ S, (1 - (p:ℝ)⁻¹)
  have hP : D⁻¹ ≤ P := finite_density_lower S fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hreal : ‖L 1‖ = (L 1).re := by
    have e : L 1 = ((L 1).re : ℂ) := Complex.ext rfl (F.incompleteAdjoint_real_at_one E)
    nth_rw 1 [e]
    exact Complex.norm_of_nonneg (F.incompleteAdjoint_nonneg_at_one E)
  by_cases hz : ∃ β ∈ Ico (1-r) (1:ℝ), L (β:ℂ) = 0
  · right
    obtain ⟨β, hβ, hzero⟩ := hz
    have hdist : ‖(β:ℂ)-1‖ = 1-β := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hβ.2.le)]
      ring
    have hd : ‖(β:ℂ)-1‖ ≤ r := by rw [hdist]; linarith [hβ.1]
    let g := dslope L (β:ℂ)
    have h := hquot E (β:ℂ) hd hzero
    have hne (z : ℂ) (hz : ‖z-1‖ ≤ r) : g z ≠ 0 :=
      norm_pos_iff.mp ((by norm_num : (0:ℝ) < 1/8).trans_le (h z hz).1)
    refine ⟨β, hβ, hzero, by simpa only [g,dslope_same] using hne β hd, ?_, ?_, ?_⟩
    · intro z hz ez
      change L z = 0 at ez
      have e := sub_smul_dslope_of_zero (f := L) hzero z
      rw [smul_eq_mul, ez] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (hne z hz))
    all_goals
      have h₁ := h 1 (show ‖(1:ℂ)-1‖ ≤ r by rw [sub_self, norm_zero]; exact hr.le)
      have he : (1-β) * ‖g 1‖ = (L 1).re := by
        have e := congrArg norm (sub_smul_dslope_of_zero (f := L) hzero 1)
        simpa only [smul_eq_mul,norm_mul,norm_sub_rev (1:ℂ) (β:ℂ),hdist,hreal,g] using e
    · change (1-β)/(8*D) ≤ (L 1).re * P
      have hv := mul_le_mul_of_nonneg_left h₁.1 (sub_nonneg.mpr hβ.2.le)
      rw [he] at hv
      apply le_trans (le_of_eq _) (mul_le_mul hv hP (inv_nonneg.mpr hD.le)
        (F.incompleteAdjoint_nonneg_at_one E))
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    · apply (F.incompleteAdjointResidue_le_norm E).trans
      rw [show ‖F.incompleteAdjoint E 1‖ = (L 1).re from hreal, ← he, mul_comm]
      exact mul_le_mul_of_nonneg_right h₁.2 (sub_nonneg.mpr hβ.2.le)
  · left
    let Q := Real.exp (K*T^5)
    have hlog : Real.log Q = K*T^5 := Real.log_exp _
    have hbig : (4:ℝ)^5 ≤ K*T^5 := (pow_le_pow_left₀ (by norm_num) hT 5).trans
      (le_mul_of_one_le_left (by positivity) hK)
    have hQ : 142 ≤ Q := by
      have H := Real.add_one_le_exp (K*T^5)
      norm_num at hbig
      linarith
    have hNQ : N^2 ≤ Q := by
      rw [← Real.log_le_log_iff (by positivity : 0 < N^2) (Real.exp_pos _),Real.log_pow,hlog]
      have hT₂ : 2*T ≤ T^5 := by
        have hpow := pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide : 2 ≤ 5)
        nlinarith [mul_nonneg (by linarith : 0 ≤ T-2) hT₀.le]
      apply le_trans _ (hT₂.trans (le_mul_of_one_le_left (by positivity) hK))
      dsimp [T]; norm_num
    have hsub : 1 - r ≤ watkinsPoint Q := by
      rw [watkinsPoint, hlog, one_div]
      apply sub_le_sub_left
      apply inv_anti₀ (by positivity : 0 < K*T^5)
      nlinarith only [mul_pos hK₀ (pow_pos hT₀ 5)]
    have hv := hwat E hQ hNQ (fun x hx ex => hz ⟨x,⟨hsub.trans hx.1,hx.2⟩,ex⟩)
    rw [hlog] at hv
    change (a/K)/(T^5*D) ≤ (L 1).re * P
    apply le_trans (le_of_eq _) (mul_le_mul hv hP (inv_nonneg.mpr hD.le)
      (F.incompleteAdjoint_nonneg_at_one E))
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

end
end AbcLFunctions.TateLevelFrickeForms
