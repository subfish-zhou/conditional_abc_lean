import AbcLFunctions.DirichletCharacterFE
import AbcLFunctions.GammaRatio

open Complex Set
open scoped BigOperators

namespace AbcLFunctions.DirichletSide

variable {q : ℕ}

private theorem shiftedGammaReal_reflection_bound {a b e : ℝ} (hb : b < 1) (he : 0 ≤ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ w : ℂ, w.re ∈ Icc a b →
      ‖Gammaℝ (1 - w + (e : ℂ)) / Gammaℝ (w + (e : ℂ))‖ ≤ C * (1 + ‖w‖) ^ k := by
  obtain ⟨C, hC, k, hbound⟩ := gammaReal_ratio_bound_on_opposite_height
    (A := 1 - a + e) (B := |a| + |b| + e) (show 0 < 1 - b + e by linarith)
  refine ⟨C * (1 + e) ^ k, by positivity, k, fun w hw => ?_⟩
  have hre : 1 - b + e ≤ (1 - w + (e : ℂ)).re := by
    simp only [add_re, sub_re, one_re, ofReal_re]
    linarith [hw.2]
  have hre' : (1 - w + (e : ℂ)).re ≤ 1 - a + e := by
    simp only [add_re, sub_re, one_re, ofReal_re]
    linarith [hw.1]
  have habs : |(w + (e : ℂ)).re| ≤ |a| + |b| + e := by
    rw [add_re, ofReal_re]
    exact abs_le.mpr ⟨by linarith [hw.1, neg_abs_le a, abs_nonneg b],
      by linarith [hw.2, le_abs_self b, abs_nonneg a]⟩
  have him : (1 - w + (e : ℂ)).im = -(w + (e : ℂ)).im := by simp
  have hshift : 1 + ‖w + (e : ℂ)‖ ≤ (1 + e) * (1 + ‖w‖) := by
    have h := norm_add_le w (e : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg he] at h
    nlinarith [norm_nonneg w]
  refine (hbound _ _ hre hre' habs him).trans ?_
  calc
    _ ≤ C * ((1 + e) * (1 + ‖w‖)) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hshift _) hC
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The Archimedean factor has polynomial growth on every closed sub-strip
of the reflection half-plane. -/
theorem gammaRatio_strip_bound (χ : DirichletCharacter ℂ q) {a b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ w : ℂ, w.re ∈ Icc a b →
      ‖gammaRatio χ w‖ ≤ C * (1 + ‖w‖) ^ k := by
  rcases χ.even_or_odd with hEven | hOdd
  · simpa only [gammaRatio, hEven.gammaFactor_def, ofReal_zero, add_zero, div_eq_mul_inv] using
      shiftedGammaReal_reflection_bound (a := a) hb (e := 0) le_rfl
  · simpa only [gammaRatio, hOdd.gammaFactor_def, ofReal_one, div_eq_mul_inv] using
      shiftedGammaReal_reflection_bound (a := a) hb (e := 1) zero_le_one

/-- Only the parity of the character enters the Archimedean factor, so the
strip bounds are uniform in both the character and its level. -/
theorem gammaRatio_uniform_strip_bound (a : ℝ) {b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ k : ℕ, ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℂ),
      w.re ∈ Icc a b → ‖gammaRatio χ w‖ ≤ C * (1 + ‖w‖) ^ k := by
  obtain ⟨C₀, hC₀, k₀, h₀⟩ := shiftedGammaReal_reflection_bound (a := a) hb (e := 0) le_rfl
  obtain ⟨C₁, hC₁, k₁, h₁⟩ := shiftedGammaReal_reflection_bound (a := a) hb (e := 1) zero_le_one
  let C := max 1 (max C₀ C₁)
  let k := max k₀ k₁
  have hbase (w : ℂ) : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨C, le_max_left _ _, k, fun q χ w hw => ?_⟩
  rcases χ.even_or_odd with hEven | hOdd
  · have hg : ‖gammaRatio χ w‖ ≤ C₀ * (1 + ‖w‖) ^ k₀ := by
      simpa only [gammaRatio, hEven.gammaFactor_def, ofReal_zero, add_zero, div_eq_mul_inv]
        using h₀ w hw
    exact hg.trans (mul_le_mul ((le_max_left C₀ C₁).trans (le_max_right 1 _))
      (pow_le_pow_right₀ (hbase w) (le_max_left k₀ k₁)) (by positivity) (by positivity))
  · have hg : ‖gammaRatio χ w‖ ≤ C₁ * (1 + ‖w‖) ^ k₁ := by
      simpa only [gammaRatio, hOdd.gammaFactor_def, ofReal_one, div_eq_mul_inv] using h₁ w hw
    exact hg.trans (mul_le_mul ((le_max_right C₀ C₁).trans (le_max_right 1 _))
      (pow_le_pow_right₀ (hbase w) (le_max_right k₀ k₁)) (by positivity) (by positivity))

/-- The finite deleted Euler product is bounded on any right half-plane. -/
theorem omittedEuler_norm_le_vertical (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {a : ℝ} {w : ℂ} (hw : a ≤ w.re) :
    ‖omittedEuler χ S w‖ ≤ ∏ p ∈ S, (1 + (p : ℝ) ^ (-a)) := by
  rw [omittedEuler, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have hP : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖χ (p : ZMod q) * (p : ℂ) ^ (-w)‖ := norm_sub_le _ _
    _ = 1 + ‖χ (p : ZMod q)‖ * (p : ℝ) ^ (-w.re) := by
      rw [norm_one, norm_mul, norm_natCast_cpow_of_pos (hS p hp).pos, neg_re]
    _ ≤ 1 + 1 * (p : ℝ) ^ (-a) := add_le_add_right (mul_le_mul (χ.norm_le_one _)
      (Real.rpow_le_rpow_of_exponent_le hP (neg_le_neg hw)) (by positivity) zero_le_one) _
    _ = _ := by rw [one_mul]

private theorem omittedEuler_norm_lower_vertical (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {b : ℝ} (hb : b < 1) :
    let L := ∏ p ∈ S, (1 - (p : ℝ) ^ (b - 1))
    0 < L ∧ ∀ w : ℂ, w.re ≤ b → L ≤ ‖omittedEuler χ S (1 - w)‖ := by
  have hpos (p : ℕ) (hp : p ∈ S) : 0 < 1 - (p : ℝ) ^ (b - 1) := by
    apply sub_pos.mpr
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (hS p hp).one_lt) (sub_neg.mpr hb)
  refine ⟨Finset.prod_pos hpos, fun w hw => ?_⟩
  rw [omittedEuler, norm_prod]
  apply Finset.prod_le_prod₀ (fun p hp => (hpos p hp).le)
  intro p hp
  have hP : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
  let u := χ (p : ZMod q) * (p : ℂ) ^ (-(1 - w))
  have hu : ‖u‖ ≤ (p : ℝ) ^ (b - 1) := by
    simp only [u, norm_mul, norm_natCast_cpow_of_pos (hS p hp).pos, neg_re, sub_re, one_re]
    calc
      _ ≤ 1 * (p : ℝ) ^ (b - 1) := mul_le_mul (χ.norm_le_one _)
        (Real.rpow_le_rpow_of_exponent_le hP (by linarith)) (by positivity) zero_le_one
      _ = _ := one_mul _
  change 1 - (p : ℝ) ^ (b - 1) ≤ ‖(1 : ℂ) - u‖
  exact (sub_le_sub_left hu 1).trans (by simpa using norm_sub_norm_le (1 : ℂ) u)

/-- The actual Dirichlet reflection multiplier, including deleted Euler
factors and the conductor power, is polynomially bounded in bounded closed
vertical strips to the left of `Re w = 1`. -/
theorem reflectionMultiplier_strip_bound [NeZero q] (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {Q : ℕ} (hQ : 0 < Q) {a b : ℝ} (hb : b < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ w : ℂ, w.re ∈ Icc a b →
      ‖reflectionMultiplier χ S Q w‖ ≤ C * (1 + |w.im|) ^ k := by
  obtain ⟨G, hG, k, hGamma⟩ := gammaRatio_strip_bound (a := a) χ hb
  let U := ∏ p ∈ S, (1 + (p : ℝ) ^ (-a))
  let L := ∏ p ∈ S, (1 - (p : ℝ) ^ (b - 1))
  let P := (Q : ℝ) ^ (1 / 2 - a)
  let R := ‖DirichletCharacter.rootNumber χ‖
  let W := 1 + |a| + |b|
  have hU : 0 ≤ U := Finset.prod_nonneg fun _ _ => by positivity
  obtain ⟨hL, hLower⟩ := omittedEuler_norm_lower_vertical χ S hS hb
  change 0 < L at hL
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hR : 0 ≤ R := norm_nonneg _
  have hW : 0 ≤ W := by dsimp [W]; positivity
  refine ⟨P * R * G * (U / L) * W ^ k, by positivity, k, fun w hw => ?_⟩
  have hPower : ‖(Q : ℂ) ^ ((1 / 2 : ℂ) - w)‖ ≤ P := by
    rw [norm_natCast_cpow_of_pos hQ, sub_re, div_ofNat_re, one_re]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hQ) (sub_le_sub_left hw.1 _)
  have hEuler : ‖omittedEuler χ S w / omittedEuler χ S (1 - w)‖ ≤ U / L := by
    rw [norm_div]
    exact div_le_div₀ hU (omittedEuler_norm_le_vertical χ S hS hw.1) hL (hLower w hw.2)
  have hsize : 1 + ‖w‖ ≤ W * (1 + |w.im|) := by
    have hre : |w.re| ≤ |a| + |b| := abs_le.mpr
      ⟨by linarith [hw.1, neg_abs_le a, abs_nonneg b], by linarith [hw.2, le_abs_self b, abs_nonneg a]⟩
    dsimp only [W]
    nlinarith [Complex.norm_le_abs_re_add_abs_im w, abs_nonneg w.im, abs_nonneg a, abs_nonneg b]
  simp only [reflectionMultiplier, norm_mul]
  calc
    _ ≤ P * R * (G * (1 + ‖w‖) ^ k) * (U / L) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hPower hR)
        (hGamma w hw) (norm_nonneg _) (by positivity)) hEuler (norm_nonneg _) (by positivity)
    _ ≤ P * R * (G * (W * (1 + |w.im|)) ^ k) * (U / L) := by gcongr
    _ = _ := by rw [mul_pow]; ring

end AbcLFunctions.DirichletSide
