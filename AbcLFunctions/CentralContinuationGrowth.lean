import AbcLFunctions.CentralStrip
import AbcLFunctions.ContinuationGrowth
import AbcLFunctions.InitialTube

open Set

namespace AbcLFunctions

open Continuation

/-- The polynomial bounds in Lemma 2.1 give central-strip growth after removing
the polar factor. The restriction on the imaginary part makes every factor in
the denominator have norm at least one. -/
theorem DoubleDirichlet.central_growth_of_regularized_growth {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve) {F : ℂ × ℂ → ℂ}
    (hF : TubePolynomialGrowth F univ)
    (hreg : ∀ z, LocalFactors.polarFactor z ≠ 0 →
      F z = LocalFactors.polarFactor z * D.Z E z.1 z.2) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ w : ℂ, w.re ∈ Icc (1 / 2 : ℝ) b →
      1 ≤ |w.im| → ‖D.Z E (1 / 2) w‖ ≤ C * (1 + |w.im|) ^ k := by
  let K : Set (ℝ × ℝ) := ({0} : Set ℝ) ×ˢ Icc 0 (b - 1 / 2)
  have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
  obtain ⟨C, hC, k, hbound⟩ := hF K hK (subset_univ _)
  refine ⟨C * (b + 1) ^ k, by positivity, k, fun w hw ht => ?_⟩
  let z : ℂ × ℂ := (1 / 2, w)
  have hz : z ∈ tube K := by
    change centeredReal z ∈ K
    refine ⟨?_, sub_nonneg.mpr hw.1, sub_le_sub_right hw.2 _⟩
    norm_num [z, centeredReal]
  have h₀ : 1 ≤ ‖w‖ := ht.trans (Complex.abs_im_le_norm _)
  have h₁ : 1 ≤ ‖w - 1‖ := ht.trans (by simpa using Complex.abs_im_le_norm (w - 1))
  have hpolar : 1 ≤ ‖LocalFactors.polarFactor z‖ := by
    change 1 ≤ ‖LocalFactors.polarFactor ((1 / 2 : ℂ), w)‖
    rw [central_polarFactor, norm_mul, norm_pow, norm_pow]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₀) (one_le_pow₀ h₁)
  have hpn : LocalFactors.polarFactor z ≠ 0 :=
    norm_pos_iff.mp (zero_lt_one.trans_le hpolar)
  have hnorm : ‖z‖ ≤ b + |w.im| := by
    apply max_le
    · change ‖(1 / 2 : ℂ)‖ ≤ _
      norm_num [norm_div]
      linarith [abs_nonneg w.im]
    · calc
        ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ b + |w.im| := by rw [abs_of_nonneg (by linarith [hw.1])]; linarith [hw.2]
  have hscale : 1 + ‖z‖ ≤ (b + 1) * (1 + |w.im|) := by
    nlinarith [mul_nonneg (zero_le_one.trans hb.le) (abs_nonneg w.im)]
  calc
    ‖D.Z E (1 / 2) w‖ ≤ ‖F z‖ := by
      rw [hreg z hpn, norm_mul]
      exact le_mul_of_one_le_left (norm_nonneg _) hpolar
    _ ≤ C * (1 + ‖z‖) ^ k := hbound z hz
    _ ≤ C * ((b + 1) * (1 + |w.im|)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hscale _) hC
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Derive the finite-order input to the first-moment argument from a
polynomially bounded regularization on the full tube. -/
theorem DoubleDirichlet.centralFiniteOrder_of_regularized_growth {I : CurveInvariants}
    (D : DoubleDirichlet I) {F : RationalCurve → ℂ × ℂ → ℂ}
    (hF : ∀ E, TubePolynomialGrowth (F E) univ)
    (hreg : ∀ E z, LocalFactors.polarFactor z ≠ 0 →
      F E z = LocalFactors.polarFactor z * D.Z E z.1 z.2) : CentralFiniteOrder D := by
  intro E b hb
  obtain ⟨C, hC, k, h⟩ := D.central_growth_of_regularized_growth E (hF E) (hreg E) hb
  refine ⟨C, k, 1, hC, Nat.cast_nonneg _, fun w hw ht => ?_⟩
  calc
    _ ≤ C * (1 + |w.im|) ^ k := h w hw ht
    _ ≤ C * Real.exp |w.im| ^ k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp |w.im|) _) hC
    _ = _ := by rw [← Real.exp_nat_mul, pow_one]

/-- A polynomially bounded cleared continuation can be used directly in the
constructor for the double Dirichlet series and its finite-order estimate. -/
theorem DoubleDirichlet.clearedExtension_centralFiniteOrder {I : CurveInvariants}
    (P : DirichletInputs I) (F : RationalCurve → ℂ × ℂ → ℂ)
    (hF : ∀ E, Differentiable ℂ (F E))
    (hEq : ∀ E (s w : ℂ), 5 < s.re → 5 < w.re →
      F E (s, w) = LocalFactors.polarFactor (s, w) * ((∑' i, P.term E s w i) / 2))
    (hGrowth : ∀ E, TubePolynomialGrowth (F E) univ) :
    CentralFiniteOrder (DoubleDirichlet.ofClearedExtension P F hF hEq) := by
  refine (DoubleDirichlet.ofClearedExtension P F hF hEq).centralFiniteOrder_of_regularized_growth
    hGrowth (fun E z hz => ?_)
  change F E z = LocalFactors.polarFactor z * (F E z / LocalFactors.polarFactor z)
  field_simp

end AbcLFunctions
