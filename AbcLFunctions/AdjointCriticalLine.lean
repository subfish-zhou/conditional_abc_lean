import AbcLFunctions.EllipticVerticalConvexity
import AbcLFunctions.WatkinsCoefficients
import AbcLFunctions.ZetaVerticalGrowth

/-! Qualitative critical-line convexity for the zeta-times-adjoint function. -/

open Complex Set
open scoped ComplexConjugate

namespace AbcLFunctions

noncomputable section

/-- Normalized symmetric-square Gamma factor, in the convention of Watkins. -/
def adjointGamma (s : ℂ) : ℂ := Gamma (s + 1) * Gamma ((s + 1) / 2)

/-- The solved form of the completed symmetric-square functional equation used
on the left boundary of the convexity strip. -/
def AdjointBoundaryFunctionalEquation (Q : ℝ) (L : ℂ → ℂ) : Prop :=
  ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ, s.re = -1 / 2 →
    L s = ε * ((Q / (4 * Real.pi ^ 3) : ℝ) : ℂ) ^ (1 / 2 - s) *
      (adjointGamma (1 - s) / adjointGamma s) * L (1 - s)

/-- The actual Euler product bounds the adjoint function on each right line
by the cube of the Riemann zeta function at the corresponding real argument. -/
theorem adjoint_norm_le_of_eulerProduct (roots : ℕ → List ℂ)
    (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1) {s v : ℂ} (hs : 1 < s.re)
    (hP : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor roots p s) v) :
    ‖v‖ ≤ ‖riemannZeta (s.re : ℂ)‖ ^ (3 : ℕ) := by
  have hRe : 1 < (s.re : ℂ).re := hs
  have hfactor (p : Nat.Primes) : ‖symmetricSquareEulerFactor roots p s‖ ≤
      ‖(1 - (p : ℂ) ^ (-(s.re : ℂ)))⁻¹‖ ^ (3 : ℕ) := by
    let u : ℝ := (p : ℝ) ^ (-s.re)
    have hu : 0 < u := Real.rpow_pos_of_pos (by exact_mod_cast p.property.pos) _
    have hu₁ : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
    have habs : ‖(p : ℂ) ^ (-s)‖ = u := by
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
    have hU : ‖(1 - (p : ℂ) ^ (-(s.re : ℂ)))⁻¹‖ = (1 - u)⁻¹ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,
        Complex.norm_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hu₁.le))]
    have hbound (r : ℂ) (hr : r ∈ roots p) : ‖(1 - r * (p : ℂ) ^ (-s))⁻¹‖ ≤ (1 - u)⁻¹ := by
      rw [norm_inv]
      apply inv_anti₀ (sub_pos.mpr hu₁)
      calc
        _ ≤ ‖(1 : ℂ)‖ - ‖r * (p : ℂ) ^ (-s)‖ := by
          rw [norm_one, norm_mul, habs]
          exact sub_le_sub_left (mul_le_of_le_one_left hu.le (hroots p p.property r hr)) _
        _ ≤ _ := norm_sub_norm_le _ _
    rw [hU]
    change ‖((roots p).map fun r => (1 - r * (p : ℂ) ^ (-s))⁻¹).prod‖ ≤ _
    rw [show ‖((roots p).map fun r => (1 - r * (p : ℂ) ^ (-s))⁻¹).prod‖ =
      ((roots p).map fun r => ‖(1 - r * (p : ℂ) ^ (-s))⁻¹‖).prod by simp]
    calc
      _ ≤ ((roots p).map fun _ => (1 - u)⁻¹).prod :=
        List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) hbound
      _ = (1 - u)⁻¹ ^ (roots p).length := by simp
      _ ≤ _ := pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨sub_pos.mpr hu₁, by linarith⟩) (hdeg p p.property)
  have hz := Filter.Tendsto.pow (Filter.Tendsto.norm (riemannZeta_eulerProduct_hasProd hRe)) 3
  refine le_of_tendsto_of_tendsto' (Filter.Tendsto.norm hP) hz ?_
  intro S
  simp only [norm_prod, ← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hfactor p)

/-- The stated symmetric-square functional equation and a fixed-curve exponential
strip bound give a conductor-polynomial estimate on the critical line. -/
theorem adjoint_strip_polynomial_of_functionalEquation :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ {Q : ℝ}, 1 ≤ Q → ∀ (L : ℂ → ℂ),
      Differentiable ℂ L → AdjointBoundaryFunctionalEquation Q L →
      (∀ s : ℂ, s.re = 3 / 2 → ‖L s‖ ≤ ‖riemannZeta (3 / 2 : ℂ)‖ ^ (3 : ℕ)) →
      (∃ D T : ℝ, 0 ≤ D ∧ 0 ≤ T ∧ ∀ s : ℂ, s.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
        1 ≤ |s.im| → ‖L s‖ ≤ D * Real.exp (T * |s.im|)) →
      ∀ z : ℂ, z.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) → ‖L z‖ ≤ C * Q * (1 + |z.im|) ^ k := by
  let Z := ‖riemannZeta (3 / 2 : ℂ)‖ ^ (3 : ℕ)
  obtain ⟨C₁, hC₁, k₁, hΓ₁⟩ := gamma_ratio_bound_on_opposite_height
    (a := 5 / 2) (A := 5 / 2) (B := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, k₂, hΓ₂⟩ := gamma_ratio_bound_on_opposite_height
    (a := 5 / 4) (A := 5 / 4) (B := 1 / 4) (by norm_num)
  let k := k₁ + k₂
  let C₀ := Z + (C₁ * C₂) * 2 ^ k * Z
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀, Z]; positivity
  refine ⟨C₀ * 12 ^ k, by positivity, k, ?_⟩
  intro Q hQ L hL hFE hR hG z hz
  have hQ₀ : (0 : ℝ) < Q := zero_lt_one.trans_le hQ
  have hB (s : ℂ) (hs : s.re = -1 / 2) : ‖L s‖ ≤ (C₀ * Q) * (1 + |s.im|) ^ k := by
    obtain ⟨ε, hε, hEq⟩ := hFE
    have hΓa := hΓ₁ (1 - s + 1) (s + 1) (by simp [sub_re, hs]; norm_num)
      (by simp [sub_re, hs]; norm_num) (by simp [hs]; norm_num) (by simp)
    have hΓb := hΓ₂ ((1 - s + 1) / 2) ((s + 1) / 2)
      (by simp [div_ofNat_re, sub_re, hs]; norm_num) (by simp [div_ofNat_re, sub_re, hs]; norm_num)
      (by simp [div_ofNat_re, hs]; norm_num) (by simp [div_ofNat_im, neg_div])
    have hn₁ : 1 + ‖s + 1‖ ≤ 2 * (1 + |s.im|) := by
      have h := norm_le_abs_re_add_abs_im (s + 1)
      simp [hs] at h
      linarith [abs_nonneg s.im]
    have hn₂ : 1 + ‖(s + 1) / 2‖ ≤ 2 * (1 + |s.im|) := by
      rw [norm_div, norm_ofNat]
      linarith [norm_nonneg (s + 1)]
    have hp : (0 : ℝ) < Q / (4 * Real.pi ^ 3) := by positivity
    have hpow : ‖((Q / (4 * Real.pi ^ 3) : ℝ) : ℂ) ^ (1 / 2 - s)‖ ≤ Q := by
      rw [norm_cpow_eq_rpow_re_of_pos hp, sub_re, hs]
      norm_num
      apply div_le_self hQ₀.le
      have hπ : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      linarith [one_le_pow₀ hπ (n := 3)]
    have hLs := hR (1 - s) (by simp [hs]; norm_num)
    have hγ : ‖adjointGamma (1 - s) / adjointGamma s‖ ≤ (C₁ * C₂) * (2 * (1 + |s.im|)) ^ k := by
      unfold adjointGamma
      rw [mul_div_mul_comm, norm_mul]
      calc
        _ ≤ (C₁ * (1 + ‖s + 1‖) ^ k₁) * (C₂ * (1 + ‖(s + 1) / 2‖) ^ k₂) := by gcongr
        _ ≤ (C₁ * (2 * (1 + |s.im|)) ^ k₁) * (C₂ * (2 * (1 + |s.im|)) ^ k₂) := by gcongr
        _ = _ := by dsimp [k]; rw [pow_add]; ring
    rw [hEq s hs, norm_mul, norm_mul, norm_mul, hε, one_mul]
    calc
      _ ≤ Q * ((C₁ * C₂) * (2 * (1 + |s.im|)) ^ k) * Z := by gcongr
      _ = ((C₁ * C₂) * 2 ^ k * Z) * Q * (1 + |s.im|) ^ k := by rw [mul_pow]; ring
      _ ≤ _ := by dsimp [C₀]; gcongr; linarith [show 0 ≤ Z by dsimp [Z]; positivity]
  have hB' (s : ℂ) (hs : s.re = 3 / 2) : ‖L s‖ ≤ (C₀ * Q) * (1 + |s.im|) ^ k := by
    have hCZ : Z ≤ C₀ := by
      dsimp [C₀]
      exact le_add_of_nonneg_right (by dsimp [Z]; positivity)
    exact (hR s hs).trans (hCZ.trans ((le_mul_of_one_le_right hC₀ hQ).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))))
  have h := entire_strip_polynomial_bound hL (a := -1 / 2) (b := 3 / 2) (B := C₀ * Q)
    (by norm_num) (by positivity) k hB hB' hG z hz
  norm_num at h
  simpa only [mul_assoc, mul_left_comm] using h

/-- Restrict the uniform strip estimate to the critical line. -/
theorem adjoint_criticalLine_polynomial_of_functionalEquation :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ {Q : ℝ}, 1 ≤ Q → ∀ (L : ℂ → ℂ),
      Differentiable ℂ L → AdjointBoundaryFunctionalEquation Q L →
      (∀ s : ℂ, s.re = 3 / 2 → ‖L s‖ ≤ ‖riemannZeta (3 / 2 : ℂ)‖ ^ (3 : ℕ)) →
      (∃ D T : ℝ, 0 ≤ D ∧ 0 ≤ T ∧ ∀ s : ℂ, s.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
        1 ≤ |s.im| → ‖L s‖ ≤ D * Real.exp (T * |s.im|)) →
      ∀ t : ℝ, ‖L ⟨1 / 2, t⟩‖ ≤ C * Q * (1 + |t|) ^ k := by
  obtain ⟨C, hC, k, h⟩ := adjoint_strip_polynomial_of_functionalEquation
  exact ⟨C, hC, k, fun {_} hQ L hL hFE hR hG t =>
    h hQ L hL hFE hR hG ⟨1/2,t⟩ (by norm_num)⟩

/-- Multiplying the adjoint critical-line estimate by the actual zeta function
preserves conductor-polynomial growth. -/
theorem zeta_mul_adjoint_criticalLine_polynomial_of_functionalEquation :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ {Q : ℝ}, 1 ≤ Q → ∀ (L : ℂ → ℂ),
      Differentiable ℂ L → AdjointBoundaryFunctionalEquation Q L →
      (∀ s : ℂ, s.re = 3 / 2 → ‖L s‖ ≤ ‖riemannZeta (3 / 2 : ℂ)‖ ^ (3 : ℕ)) →
      (∃ D T : ℝ, 0 ≤ D ∧ 0 ≤ T ∧ ∀ s : ℂ, s.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) →
        1 ≤ |s.im| → ‖L s‖ ≤ D * Real.exp (T * |s.im|)) →
      ∀ t : ℝ, ‖riemannZeta ⟨1 / 2, t⟩ * L ⟨1 / 2, t⟩‖ ≤ C * Q * (1 + |t|) ^ k := by
  obtain ⟨C, hC, k, h⟩ := adjoint_criticalLine_polynomial_of_functionalEquation
  obtain ⟨Z, hZ, hbound⟩ := norm_riemannZeta₁_le_right_halfplane (δ := 1 / 2) (by norm_num)
  refine ⟨8 * Z * C, by positivity, k + 2, ?_⟩
  intro Q hQ L hL hFE hR hG t
  let s : ℂ := ⟨1 / 2, t⟩
  have hs : s ≠ 1 := fun h => by have hh := congrArg Complex.re h; norm_num [s] at hh
  have hsize : 1 + ‖s‖ ≤ 2 * (1 + |t|) := by
    have hh := norm_le_abs_re_add_abs_im s
    norm_num [s] at hh
    linarith [abs_nonneg t]
  have hden : 1 / 2 ≤ ‖s - 1‖ := by
    have hh := abs_re_le_norm (s - 1)
    norm_num [s, sub_re] at hh
    exact hh
  have hz : ‖riemannZeta s‖ ≤ 8 * Z * (1 + |t|) ^ (2 : ℕ) := by
    rw [riemannZeta_eq_inv_sub_mul hs, norm_mul, norm_inv]
    calc
      _ ≤ 2 * (Z * (2 * (1 + |t|)) ^ (2 : ℕ)) := by
        apply mul_le_mul
        · have h' := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hden
          norm_num at h'
          exact h'
        · exact (hbound s (by norm_num [s])).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hsize _) hZ)
        · exact norm_nonneg _
        · norm_num
      _ = _ := by ring
  rw [norm_mul]
  calc
    _ ≤ (8 * Z * (1 + |t|) ^ (2 : ℕ)) * (C * Q * (1 + |t|) ^ k) := by
      exact mul_le_mul hz (h hQ L hL hFE hR hG t) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

end

end AbcLFunctions
