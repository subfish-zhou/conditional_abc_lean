import AbcLFunctions.FourthPowerValue
import AbcLFunctions.ZeroFreeDisc

/-! A fixed disc of continuation for the incomplete fourth symmetric power. -/

namespace AbcLFunctions.TateLevelFrickeForms
open Complex Set Metric
noncomputable section

/-- A polynomial conductor bound on a single circle centered at 2, of any
fixed radius greater than 1, suffices for the full exponent range in (3.7).
The function on the disc must agree with the actual incomplete fourth Euler
product on its part to the right of 1. -/
theorem residue_lower_of_fourth_disc_growth (F : TateLevelFrickeForms) (S : Set RationalCurve)
    {u C b : ℝ} (hu : 0 < u) (hC : 0 < C) (hb : 0 ≤ b)
    (hfourth : ∀ E ∈ S, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (closedBall 2 (Real.exp u)) ∧
      (∀ z ∈ closedBall 2 (Real.exp u), 1 < z.re → G z = F.incompleteFourthPower E z) ∧
      ∀ z ∈ sphere 2 (Real.exp u), ‖G z‖ ≤ C * (curveAlgorithmicConductor E : ℝ)^b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E ∈ S,
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  apply F.residue_lower_of_incompleteFourth_at_one_add S _ hδ
  intro η hη
  let d := η*u / (2*(b+1))
  let θ := d/(u+d)
  have hd : 0 < d := by dsimp [d]; positivity
  have hθ : 0 ≤ θ := by dsimp [θ]; positivity
  have hbudget : b*θ ≤ η/2 := by
    calc
      _ ≤ (b+1)*(d/u) := mul_le_mul (by linarith)
        (div_le_div_of_nonneg_left hd.le hu (by linarith)) hθ (by linarith)
      _ = _ := by dsimp [d]; field_simp
  let ρ := Real.exp (-d)
  have hρ : ρ < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd)
  let A := (1+(1-ρ)⁻¹)^6
  have hA : 0 < A := by dsimp [A]; positivity [sub_pos.mpr hρ]
  refine ⟨A^(1-θ)*C^θ, by positivity, fun E hE => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  have hN : 1 ≤ N :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  obtain ⟨G,hG,he,hbound⟩ := hfourth E hE
  let f (z : ℂ) := G (z+2)
  have hdist (z : ℂ) : dist (z+2) 2 = ‖z‖ := by simp [dist_eq_norm]
  have hR : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have hf : DifferentiableOn ℂ f (closedBall 0 (Real.exp u)) :=
    hG.comp (differentiable_id.add_const (2:ℂ)).differentiableOn
      (fun z hz => by simpa only [mem_closedBall, hdist] using mem_closedBall_zero_iff.mp hz)
  have hi (z : ℂ) (hz : ‖z‖ = ρ) : ‖f z‖ ≤ A := by
    let w := z+2
    have hzre := (abs_le.mp ((abs_re_le_norm z).trans_eq hz)).1
    have hwre : 1-ρ ≤ w.re-1 := by change 1-ρ ≤ z.re+2-1; linarith
    have hw₁ : 1 < w.re := by linarith
    have hw : w ∈ closedBall (2:ℂ) (Real.exp u) := by
      rw [mem_closedBall, hdist, hz]; exact hρ.le.trans hR.le
    change ‖G w‖ ≤ A
    rw [he w hw hw₁]
    apply (F.incompleteFourthPower_norm_le_zeta E hw₁).trans
    have H := norm_real_zeta_add_one_le (sub_pos.mpr hw₁)
    rw [add_sub_cancel] at H
    exact pow_le_pow_left₀ (norm_nonneg _) (H.trans (add_le_add_right
      (inv_anti₀ (sub_pos.mpr hρ) hwre) 1)) 6
  have ho (z : ℂ) (hz : ‖z‖ = Real.exp u) : ‖f z‖ ≤ C*N^b :=
    hbound _ (by rwa [mem_sphere,hdist])
  have hcirc (z : ℂ) (hz : ‖z‖ = 1) :
      ‖f z‖ ≤ A^(1-θ)*C^θ*N^(η/2) := by
    have H := AbcLFunctions.norm_le_three_circles (f := f) (l := -d) (t := 0) (u := u)
      (by linarith) (by linarith) hu.le hf hi ho z (by rwa [Real.exp_zero])
    simp only [sub_neg_eq_add, zero_add] at H
    change ‖f z‖ ≤ A^(1-θ)*(C*N^b)^θ at H
    rw [Real.mul_rpow hC.le (Real.rpow_nonneg hN₀.le _), ← Real.rpow_mul hN₀.le,
      ← mul_assoc] at H
    exact H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN hbudget) (by positivity))
  let h := N^(-η)
  have hh : 0 < h := Real.rpow_pos_of_pos hN₀ _
  have hh₁ : h ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hη.le)
  let z : ℂ := ((h-1:ℝ):ℂ)
  have hz : ‖z‖ ≤ 1 := by
    rw [show ‖z‖ = |h-1| from Complex.norm_real _, abs_of_nonpos (sub_nonpos.mpr hh₁)]
    linarith
  have hw : z+2 = ((1+h:ℝ):ℂ) := by dsimp [z]; push_cast; ring
  change ‖F.incompleteFourthPower E ((1+h:ℝ):ℂ)‖ ≤ _
  rw [← hw, ← he _ (show z+2 ∈ closedBall (2:ℂ) (Real.exp u) by
    rw [mem_closedBall,hdist]; exact hz.trans hR.le) (by rw [hw,ofReal_re]; linarith)]
  change ‖f z‖ ≤ _
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hf.diffContOnCl_ball (closedBall_subset_closedBall hR.le))
  · intro w hmem
    rw [frontier_ball (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hmem
    exact hcirc w (mem_sphere_zero_iff_norm.mp hmem)
  · rw [closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    exact mem_closedBall_zero_iff.mpr hz

end
end AbcLFunctions.TateLevelFrickeForms
