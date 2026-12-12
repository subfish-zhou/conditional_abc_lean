import AbcLFunctions.AdjointReflectionExtension

namespace AbcLFunctions
open Complex Set
noncomputable section

/-- The two Gamma quotients and the conductor factor in the adjoint reflection
have polynomial growth throughout the left half of the convexity strip. -/
theorem adjoint_reflection_multiplier_bound {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc (-1/2 : ℝ) (1/2) →
      ‖ε * ((Q / (4 * Real.pi^3) : ℝ) : ℂ) ^ (1/2-s) *
        (adjointGamma (1-s) / adjointGamma s)‖ ≤ C * (1 + |s.im|)^k := by
  obtain ⟨A, hA, i, h₁⟩ := gamma_ratio_bound_on_opposite_height
    (a := 3/2) (A := 5/2) (B := 3/2) (by norm_num)
  obtain ⟨B, hB, j, h₂⟩ := gamma_ratio_bound_on_opposite_height
    (a := 3/4) (A := 5/4) (B := 3/4) (by norm_num)
  let q := Q / (4 * Real.pi^3)
  have hq : 0 < q := by dsimp [q]; positivity
  refine ⟨‖ε‖ * max q 1 * (A * B) * 3^(i+j), by positivity, i+j, fun s hs => ?_⟩
  have hu : (1-s+1).re = 2-s.re := by simp; ring
  have hv : (s+1).re = s.re+1 := by simp
  have hv' : |(s+1).re| ≤ 3/2 := by rw [hv]; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hGa := h₁ (1-s+1) (s+1) (by rw [hu]; linarith [hs.2]) (by rw [hu]; linarith [hs.1])
    hv' (by simp)
  have hGb := h₂ ((1-s+1)/2) ((s+1)/2)
    (by rw [div_ofNat_re, hu]; linarith [hs.2]) (by rw [div_ofNat_re, hu]; linarith [hs.1])
    (by rw [div_ofNat_re, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]; linarith)
    (by simp [div_ofNat_im, neg_div])
  have ht := abs_nonneg s.im
  have hn₁ : 1 + ‖s+1‖ ≤ 3*(1+|s.im|) := by
    have h := norm_le_abs_re_add_abs_im (s+1)
    rw [show (s+1).im = s.im by simp] at h
    linarith
  have hn₂ : 1 + ‖(s+1)/2‖ ≤ 3*(1+|s.im|) := by
    rw [norm_div, norm_ofNat]
    linarith [norm_nonneg (s+1)]
  have hg : ‖adjointGamma (1-s) / adjointGamma s‖ ≤
      A*B * (3*(1+|s.im|))^(i+j) := by
    unfold adjointGamma
    rw [mul_div_mul_comm, norm_mul]
    calc
      _ ≤ (A*(1+‖s+1‖)^i) * (B*(1+‖(s+1)/2‖)^j) := by gcongr
      _ ≤ (A*(3*(1+|s.im|))^i) * (B*(3*(1+|s.im|))^j) := by gcongr
      _ = _ := by rw [pow_add]; ring
  have hqpow : ‖(q : ℂ)^(1/2-s)‖ ≤ max q 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos hq, sub_re, div_ofNat_re, one_re]
    rcases le_total q 1 with h | h
    · exact (Real.rpow_le_one hq.le h (by linarith [hs.2])).trans (le_max_right _ _)
    · exact (Real.rpow_le_self_of_one_le h (by linarith [hs.1])).trans (le_max_left _ _)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ ‖ε‖ * max q 1 * (A*B * (3*(1+|s.im|))^(i+j)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Reflect a polynomial bound on right half-strips and convert the resulting
polynomial estimate into the exponential estimate used for the adjoint data. -/
theorem adjoint_strip_exponential_of_reflection {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) (H : ℂ → ℂ)
    (hFE : ∀ s : ℂ, s.re ∈ Icc (-1/2 : ℝ) (1/2) → H s = adjointReflected Q ε H s)
    (hR : ∀ B : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc (1/2 : ℝ) B →
      1 ≤ |s.im| → ‖H s‖ ≤ C * (1+|s.im|)^k) :
    ∀ B : ℝ, ∃ D T : ℝ, 0 ≤ D ∧ 0 ≤ T ∧ ∀ s : ℂ, s.re ∈ Icc (-1/2 : ℝ) B →
      1 ≤ |s.im| → ‖H s‖ ≤ D * Real.exp (T*|s.im|) := by
  obtain ⟨A, hA, i, ha⟩ := adjoint_reflection_multiplier_bound hQ ε
  intro B
  obtain ⟨C, hC, j, hc⟩ := hR (max B (3/2))
  let D := max C (A*C)
  have hD : 0 ≤ D := le_trans hC (le_max_left _ _)
  refine ⟨D, (i+j : ℕ), hD, by positivity, fun s hs ht => ?_⟩
  have hx : 1 ≤ 1+|s.im| := by linarith [abs_nonneg s.im]
  have hp : ‖H s‖ ≤ D * (1+|s.im|)^(i+j) := by
    by_cases h : 1/2 ≤ s.re
    · exact (hc s ⟨h, hs.2.trans (le_max_left _ _)⟩ ht).trans
        (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ hx (Nat.le_add_left _ _))
          (by positivity) hD)
    · have hleft : s.re ∈ Icc (-1/2 : ℝ) (1/2) := ⟨hs.1, le_of_not_ge h⟩
      have hr : (1-s).re ∈ Icc (1/2 : ℝ) (max B (3/2)) := by
        rw [sub_re, one_re]
        exact ⟨by linarith [hleft.2], le_trans (by linarith [hs.1] : 1-s.re ≤ 3/2) (le_max_right _ _)⟩
      have him : |(1-s).im| = |s.im| := by simp
      have hb := hc (1-s) hr (by rwa [him])
      rw [him] at hb
      rw [hFE s hleft, adjointReflected, norm_mul]
      calc
        _ ≤ (A*(1+|s.im|)^i) * (C*(1+|s.im|)^j) := mul_le_mul (ha s hleft) hb (norm_nonneg _) (by positivity)
        _ = (A*C)*(1+|s.im|)^(i+j) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  exact hp.trans (mul_le_mul_of_nonneg_left (by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp |s.im|) _) hD)

end
end AbcLFunctions
