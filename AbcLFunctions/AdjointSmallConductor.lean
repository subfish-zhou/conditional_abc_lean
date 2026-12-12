import AbcLFunctions.WatkinsQualitative

/-! Bounds for the zeta-times-adjoint function at bounded conductor. -/

namespace AbcLFunctions
open Complex Set

noncomputable section

/-- A nonzero entire solution of the boundary functional equation has nonzero conductor. -/
theorem adjoint_conductor_ne_zero {Q : ℝ} {L : ℂ → ℂ}
    (hL : Differentiable ℂ L) (hFE : AdjointBoundaryFunctionalEquation Q L) (hv : L 1 ≠ 0) : Q ≠ 0 := by
  rintro rfl
  obtain ⟨ε, _, hε⟩ := hFE
  let b : ℂ := ⟨-1/2,0⟩
  have hz (t : ℝ) : L ⟨-1/2,t⟩ = 0 := by
    have h := hε ⟨-1/2,t⟩ rfl
    have hn : (1/2 : ℂ) - ⟨-1/2,t⟩ ≠ 0 := fun he => by
      have hh := congrArg Complex.re he
      norm_num [Complex.sub_re, Complex.div_ofNat_re] at hh
    simpa only [zero_div, Complex.ofReal_zero, Complex.zero_cpow hn, mul_zero, zero_mul] using h
  have hc : b ∈ closure ({z | L z = 0} \ {b}) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    refine ⟨⟨-1/2, r/2⟩, ⟨hz _, ?_⟩, ?_⟩
    · intro he
      have hh := congrArg Complex.im (Set.mem_singleton_iff.mp he)
      change r/2 = 0 at hh
      linarith
    · rw [dist_comm, dist_eq_norm]
      have eq : (⟨-1/2,r/2⟩ : ℂ) - b = (r/2 : ℝ) * Complex.I := by
        apply Complex.ext <;> simp [b, Complex.mul_re, Complex.mul_im]
      rw [eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
  have han : AnalyticOnNhd ℂ L Set.univ := fun z _ => hL.analyticAt z
  exact hv (AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure han isPreconnected_univ (Set.mem_univ b) hc (Set.mem_univ 1))

/-- For bounded conductors the left boundary and the high part of the entire contour
strip admit a common polynomial majorant, uniform in the Euler roots and the curve. -/
theorem zeta_adjoint_small_conductor_strip :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ {Q value : ℝ}, 1 ≤ Q → Q ≤ 142 →
      ∀ D : AdjointLData Q value, ∀ s : ℂ, s.re ∈ Icc (-1/2 : ℝ) 5 →
        (s.re = -1/2 ∨ 1 ≤ |s.im|) → ‖riemannZeta s * D.L s‖ ≤ C * (1+|s.im|)^k := by
  obtain ⟨B,hB,k,h⟩ := adjoint_strip_polynomial_of_functionalEquation
  obtain ⟨Z,hZ,m,hζ⟩ := norm_riemannZeta₁_le_verticalStrip 5
  let V := ‖riemannZeta (5 : ℂ)‖^3
  let T := 142*B + V
  have hV : 0 ≤ V := by positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  refine ⟨(Z * 6^m) * (T * 26^k), by positivity, m+k, ?_⟩
  intro Q value hQ hsmall D s hs hside
  have hr (z : ℂ) (ht : 1 < z.re) := adjoint_norm_le_of_eulerProduct D.root D.local_degree D.local_root_norm
    ht (D.eulerProduct z ht)
  have hright (z : ℂ) (he : z.re = 3/2) : ‖D.L z‖ ≤ ‖riemannZeta (3/2 : ℂ)‖^3 :=
    (hr z (by linarith)).trans_eq (by rw [he]; norm_num)
  have hleft (z : ℂ) (he : z.re = -1/2) : ‖D.L z‖ ≤ T * (1+|z.im|)^k := by
    have hh := h hQ D.L D.entire D.functionalEquation hright (D.strip_exponential _) z (by rw [he]; norm_num)
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left hsmall hB]) (by positivity))
  have hr₅ (z : ℂ) (he : z.re = 5) : ‖D.L z‖ ≤ T * (1+|z.im|)^k := by
    have hh : ‖D.L z‖ ≤ V := (hr z (by linarith)).trans_eq (by rw [he]; rfl)
    exact hh.trans ((le_add_of_nonneg_left (by positivity : 0 ≤ 142*B)).trans
      (le_mul_of_one_le_right hT (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))
  have hL := entire_strip_polynomial_bound D.entire (by norm_num : (-1/2 : ℝ) < 5) hT k hleft hr₅
    (D.strip_exponential _) s hs
  norm_num at hL
  have hdist : 1 ≤ ‖s-1‖ := by
    rcases hside with he | ht
    · have hh := Complex.abs_re_le_norm (s-1)
      norm_num [Complex.sub_re, he] at hh
      linarith
    · exact ht.trans (by simpa using Complex.abs_im_le_norm (s-1))
  have hne : s ≠ 1 := fun he => by norm_num [he] at hdist
  have hsize : 1+‖s‖ ≤ 6*(1+|s.im|) := by
    have hb : |s.re| ≤ 5 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    linarith [Complex.norm_le_abs_re_add_abs_im s, abs_nonneg s.im]
  have hz₁ := hζ s (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩)
  have hz : ‖riemannZeta s‖ ≤ Z * 6^m * (1+|s.im|)^m := by
    rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv]
    calc
      _ ≤ ‖riemannZeta₁ s‖ := mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hdist)
      _ ≤ Z * (6*(1+|s.im|))^m := hz₁.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize _) hZ)
      _ = _ := by rw [mul_pow, mul_assoc]
  rw [norm_mul, pow_add]
  exact (mul_le_mul hz hL (norm_nonneg _) (by positivity)).trans_eq (by ring)

end
end AbcLFunctions
