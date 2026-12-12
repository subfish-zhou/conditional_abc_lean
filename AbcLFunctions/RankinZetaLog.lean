import AbcLFunctions.RankinZetaBounds
import PrimeNumberTheoremAnd.ZetaBounds

namespace AbcLFunctions.RankinSelberg
open Complex
noncomputable section

/-- The two bounds quoted in the proof of Proposition 3.5, with the
absolute exponent seven and the conductor cost of the omitted factors. -/
theorem incompleteZeta_log_bounds {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ t : ℝ, t ≠ 0 →
      let z := incompleteZeta (2*N) (1+line (2*t))
      ‖z‖ ≤ C*(N:ℝ)^ε*(|t|⁻¹ + Real.log (3+|t|)) ∧
      ‖z⁻¹‖ ≤ C*(N:ℝ)^ε*Real.log (3+|t|)^7 := by
  obtain ⟨a,ha,b,hb,H⟩ := ZetaUpperBnd
  obtain ⟨a',ha',c,hc,H'⟩ := ZetaInvBnd
  obtain ⟨G,hG,hg⟩ := norm_riemannZeta₁_le_right_halfplane (by norm_num : (0:ℝ)<1)
  obtain ⟨J,hJ,hj⟩ := norm_inv_riemannZeta_one_line
  obtain ⟨D,hD,hd⟩ := deletion_norms hε
  let K := 2*b + 2^7*c + 25*G + 4^14*J
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨D*K,mul_pos hD hK,fun N hN t ht => ?_⟩
  let y := 2*t
  let s := (1:ℂ)+line y
  let L := Real.log (3+|t|)
  have hy : y ≠ 0 := mul_ne_zero (by norm_num) ht
  have haY : |y| = 2*|t| := by simp [y,abs_mul]
  have hs : s.re = 1 := by simp [s]
  have hL : 1 ≤ L := (Real.le_log_iff_exp_le (by positivity)).mpr
    (Real.exp_one_lt_three.le.trans (by linarith [abs_nonneg t]))
  have hs' : (1:ℂ)+(y:ℂ)*I = s := by apply Complex.ext <;> simp [s,mul_re,mul_im]
  have hu : ‖riemannZeta s‖ ≤ K*(|t|⁻¹+L) ∧ ‖(riemannZeta s)⁻¹‖ ≤ K*L^7 := by
    by_cases hy₃ : 3 < |y|
    · have hly : 0 < Real.log |y| := Real.log_pos (by linarith)
      have hlog : Real.log |y| ≤ 2*L := by
        have h := Real.log_le_log (abs_pos.mpr hy)
          (show |y| ≤ (3+|t|)^2 by rw [haY]; nlinarith [sq_nonneg |t|,abs_nonneg t])
        simpa [Real.log_pow,L] using h
      have h := H 1 y hy₃ ⟨by linarith [div_nonneg ha.1.le hly.le],by norm_num⟩
      have h' := H' 1 y hy₃ ⟨by linarith [div_nonneg ha'.1.le (Real.rpow_nonneg hly.le 9)],
        by linarith [div_pos ha'.1 (Real.rpow_pos_of_pos hly 9)]⟩
      push_cast at h h'
      rw [hs'] at h h'
      rw [←inv_eq_one_div,show (7:ℝ)=(7:ℕ) by norm_num,Real.rpow_natCast] at h'
      constructor
      · calc
          _ ≤ b*(2*L) := h.trans (mul_le_mul_of_nonneg_left hlog hb.le)
          _ ≤ K*(|t|⁻¹+L) := by
            rw [←mul_assoc,mul_comm b]
            apply mul_le_mul _ (le_add_of_nonneg_left (by positivity)) (by linarith) hK.le
            dsimp [K]; linarith
      · rw [norm_inv]
        calc
          _ ≤ c*(2*L)^7 := h'.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hly.le hlog _) hc.le)
          _ ≤ K*L^7 := by
            rw [mul_pow,←mul_assoc,mul_comm c]
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            dsimp [K]; linarith
    · have hy₃' := le_of_not_gt hy₃
      have hs₁ : s ≠ 1 := by
        intro eq
        have e := congrArg Complex.im eq
        simp [s,hy] at e
      have hnorm : 1+‖s‖ ≤ 5 := by
        have h := norm_add_le (1:ℂ) (line y)
        rw [norm_one,norm_line] at h
        dsimp [s]; linarith
      have hr := (hg s hs.ge).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hnorm 2) hG)
      have hinv := hj y hy
      have hyinv : |y|⁻¹ ≤ |t|⁻¹ := by
        apply inv_anti₀ (abs_pos.mpr ht)
        rw [haY]; linarith [abs_nonneg t]
      constructor
      · rw [riemannZeta_eq_inv_sub_mul hs₁,norm_mul,norm_inv,
          show s-1=line y by dsimp [s]; ring,norm_line]
        calc
          _ ≤ |t|⁻¹*(G*5^2) := mul_le_mul hyinv hr (norm_nonneg _) (by positivity)
          _ ≤ K*(|t|⁻¹+L) := by
            rw [mul_comm]
            apply mul_le_mul _ (le_add_of_nonneg_right (by linarith)) (by positivity) hK.le
            dsimp [K]; linarith
      · apply hinv.trans
        calc
          _ ≤ J*(4:ℝ)^14 := by gcongr; linarith
          _ ≤ K*L^7 := by
            apply le_trans _ (le_mul_of_one_le_right hK.le (one_le_pow₀ hL))
            dsimp [K]; linarith
  have hdel := hd N hN s hs
  change ‖zetaDeletion (2*N) s * riemannZeta s‖ ≤ _ ∧
    ‖(zetaDeletion (2*N) s * riemannZeta s)⁻¹‖ ≤ _
  rw [norm_mul,mul_inv_rev,norm_mul,mul_comm ‖(riemannZeta s)⁻¹‖]
  constructor
  · exact (mul_le_mul hdel.1 hu.1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
  · exact (mul_le_mul hdel.2 hu.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

end
end AbcLFunctions.RankinSelberg
