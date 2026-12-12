import AbcLFunctions.GammaRatio
import AbcLFunctions.LocalEulerNonvanishing

open Complex Set
open scoped BigOperators

namespace AbcLFunctions

noncomputable section

/-- On a closed sub-strip of the reflection half-plane, the ratio of the
elliptic Archimedean factors has polynomial growth in height. -/
theorem ellipticGammaFactor_reflection_strip_bound {a b : ℝ} (hb : b < 3 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖ellipticGammaFactor (1 - s) / ellipticGammaFactor s‖ ≤ C * (1 + |s.im|) ^ k := by
  obtain ⟨C, hC, k, hbound⟩ := gamma_ratio_bound_on_opposite_height
    (A := 3 / 2 - a) (B := |a| + |b| + 1 / 2) (show 0 < 3 / 2 - b by linarith)
  let P : ℝ := (2 * Real.pi) ^ (2 * b - 1)
  let W : ℝ := 2 + |a| + |b|
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨P * C * W ^ k, by positivity, k, fun s hs => ?_⟩
  let u : ℂ := 1 - s + 1 / 2
  let v : ℂ := s + 1 / 2
  have hu : u.re = 3 / 2 - s.re := by simp [u]; ring
  have hv : v.re = s.re + 1 / 2 := by simp [v]
  have hure : 3 / 2 - b ≤ u.re := by rw [hu]; linarith [hs.2]
  have hure' : u.re ≤ 3 / 2 - a := by rw [hu]; linarith [hs.1]
  have hvre : |v.re| ≤ |a| + |b| + 1 / 2 := by
    rw [hv]
    exact abs_le.mpr ⟨by linarith [hs.1, neg_abs_le a, abs_nonneg b],
      by linarith [hs.2, le_abs_self b, abs_nonneg a]⟩
  have him : u.im = -v.im := by simp [u, v]
  have hgamma := hbound u v hure hure' hvre him
  have hπ : 0 < (2 * Real.pi : ℝ) := by positivity
  have hπ₁ : 1 ≤ (2 * Real.pi : ℝ) := by linarith [Real.pi_gt_three]
  have hpower : ‖((2 * (Real.pi : ℂ)) ^ (-u))‖ / ‖((2 * (Real.pi : ℂ)) ^ (-v))‖ ≤ P := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      norm_cpow_eq_rpow_re_of_pos hπ, norm_cpow_eq_rpow_re_of_pos hπ, ← Real.rpow_sub hπ,
      neg_re, neg_re, hu, hv]
    exact Real.rpow_le_rpow_of_exponent_le hπ₁ (by linarith [hs.2])
  have hsize : 1 + ‖v‖ ≤ W * (1 + |s.im|) := by
    have hvim : v.im = s.im := by simp [v]
    have hn := Complex.norm_le_abs_re_add_abs_im v
    rw [hvim] at hn
    dsimp only [W]
    nlinarith [abs_nonneg a, abs_nonneg b, abs_nonneg s.im,
      mul_nonneg (abs_nonneg a) (abs_nonneg s.im), mul_nonneg (abs_nonneg b) (abs_nonneg s.im)]
  have hformula (z : ℂ) : ellipticGammaFactor z = (2 * (Real.pi : ℂ)) ^ (-(z + 1 / 2)) *
      Gamma (z + 1 / 2) := by
    rw [ellipticGammaFactor, Gammaℂ_def]
    field_simp
  rw [hformula, hformula]
  change ‖((2 * (Real.pi : ℂ)) ^ (-u) * Gamma u) / ((2 * (Real.pi : ℂ)) ^ (-v) * Gamma v)‖ ≤ _
  rw [norm_div, norm_mul, norm_mul, ← div_mul_div_comm]
  rw [norm_div] at hgamma
  calc
    _ ≤ P * (C * (1 + ‖v‖) ^ k) := mul_le_mul hpower hgamma (by positivity) hP
    _ ≤ P * (C * (W * (1 + |s.im|)) ^ k) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- The actual elliptic reflection multiplier has polynomial growth on
each closed sub-strip of `Re s < 1`, with finite Euler factors retained. -/
theorem rationalIncompleteReflectionFactor_strip_bound (hHasse : FiniteFieldHasseBound)
    (I : CurveInvariants) (E : RationalCurve) (d : ℤ) {Q : ℕ} (hQ : 0 < Q) (ε : ℂ)
    {a b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖rationalIncompleteReflectionFactor I E d Q ε s‖ ≤ C * (1 + |s.im|) ^ k := by
  obtain ⟨G, hG, k, hGamma⟩ := ellipticGammaFactor_reflection_strip_bound (a := a) (hb.trans (by norm_num))
  let M := 2 * I.conductor E
  let V := twistAt E d
  let U := ∏ v ∈ rationalOmittedPlaces M,
    (1 + (rationalPlacePrime v : ℝ) ^ 2 * (rationalPlacePrime v : ℝ) ^ (-(a + 1 / 2)) +
      (rationalPlacePrime v : ℝ) * ((rationalPlacePrime v : ℝ) ^ (-(a + 1 / 2))) ^ 2)
  obtain ⟨L, hL, hLower⟩ := rationalOmittedPolynomialProduct_norm_lower_of_hasse hHasse V M
    (a := 3 / 2 - b) (by linarith)
  let P := (Q : ℝ) ^ (1 / 2 - a)
  have hU : 0 ≤ U := Finset.prod_nonneg fun _ _ => by positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨P * ‖ε‖ * G * (U / L), by positivity, k, fun s hs => ?_⟩
  have hlevel : ‖(Q : ℂ) ^ (1 / 2 - s)‖ ≤ P := by
    rw [norm_natCast_cpow_of_pos hQ, sub_re, div_ofNat_re, one_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ) (sub_le_sub_left hs.1 _)
  have hnum : ‖rationalOmittedPolynomialProduct V M (s + 1 / 2)‖ ≤ U :=
    norm_rationalOmittedPolynomialProduct_le_of_re_lower V M (show a + 1 / 2 ≤ (s + 1 / 2).re by
      simp; linarith [hs.1])
  have hden : L ≤ ‖rationalOmittedPolynomialProduct V M (1 - s + 1 / 2)‖ :=
    hLower _ (by simp; linarith [hs.2])
  have hEuler : ‖rationalOmittedPolynomialProduct V M (s + 1 / 2) /
      rationalOmittedPolynomialProduct V M (1 - s + 1 / 2)‖ ≤ U / L := by
    rw [norm_div]
    exact div_le_div₀ hU hnum hL hden
  simp only [rationalIncompleteReflectionFactor, norm_mul]
  change ‖(Q : ℂ) ^ (1 / 2 - s)‖ * ‖ε‖ * ‖ellipticGammaFactor (1 - s) / ellipticGammaFactor s‖ *
      ‖rationalOmittedPolynomialProduct V M (s + 1 / 2) /
        rationalOmittedPolynomialProduct V M (1 - s + 1 / 2)‖ ≤ _
  calc
    _ ≤ P * ‖ε‖ * (G * (1 + |s.im|) ^ k) * (U / L) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hlevel (norm_nonneg _))
        (hGamma s hs) (norm_nonneg _) (by positivity)) hEuler (norm_nonneg _) (by positivity)
    _ = _ := by ring

end

end AbcLFunctions
