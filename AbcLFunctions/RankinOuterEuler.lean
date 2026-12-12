import AbcLFunctions.DirichletCharacterFE
import AbcLFunctions.EulerBounds

/-! Deleted Euler factors on the left line of (3.18). -/

namespace AbcLFunctions.DirichletSide

open Complex
open scoped BigOperators

/-- One normalized inverse Euler root on the line of real part -3/4.
This applies also to the two inverse roots of an elliptic Euler polynomial. -/
theorem outer_euler_root_bound {p : ℕ} (hp : p.Prime) {α w : ℂ}
    (hα : ‖α‖ ≤ 1) (hw : w.re = -(3/4)) :
    ‖(1-α*(p:ℂ)^(-w)) / (1-α*(p:ℂ)^(-(1-w)))‖ ≤ 4*(p:ℝ)^(3/4:ℝ) := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : 1 ≤ (p:ℝ) := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hn : ‖α*(p:ℂ)^(-w)‖ ≤ (p:ℝ)^(3/4:ℝ) := by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos h₀, neg_re, hw, neg_neg]
    exact mul_le_of_le_one_left (by positivity) hα
  have hd : ‖α*(p:ℂ)^(-(1-w))‖ ≤ 1/2 := by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos h₀, neg_re, sub_re, one_re, hw]
    calc
      _ ≤ (p:ℝ)^(-(1 - -(3/4)):ℝ) := mul_le_of_le_one_left (by positivity) hα
      _ ≤ (p:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by norm_num)
      _ ≤ _ := by rw [Real.rpow_neg_one]; simpa using inv_anti₀ (by norm_num : (0:ℝ)<2) h₂
  have hlow := norm_sub_norm_le (1:ℂ) (α*(p:ℂ)^(-(1-w)))
  rw [norm_one] at hlow
  have hhigh := norm_sub_le (1:ℂ) (α*(p:ℂ)^(-w))
  rw [norm_one] at hhigh
  have hden : 1/2 ≤ ‖1-α*(p:ℂ)^(-(1-w))‖ := by linarith
  have hnum : ‖1-α*(p:ℂ)^(-w)‖ ≤ 2*(p:ℝ)^(3/4:ℝ) := by
    linarith [Real.one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 3/4)]
  rw [norm_div]
  calc
    _ ≤ (2*(p:ℝ)^(3/4:ℝ))/(1/2) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = _ := by ring

/-- The actual degree-one product in the Dirichlet reflection matrix,
uniformly in its character, imaginary height and conductor support. -/
theorem omittedEuler_outer_ratio_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ), 0 < M → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
      (w : ℂ), w.re = -(3/4) →
      ‖omittedEuler χ M.primeFactors w / omittedEuler χ M.primeFactors (1-w)‖
        ≤ K*(M:ℝ)^(3/4+δ) := by
  obtain ⟨c,hc,h⟩ := primeFactorProduct_lower (b := 4) hδ (by norm_num)
  refine ⟨c⁻¹, inv_pos.mpr hc, fun M hM q χ w hw => ?_⟩
  have hM₀ : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hb := h M hM M.primeFactors (fun _ hp => hp) (fun _ => (4:ℝ)⁻¹) (by simp)
  have hc4 : (4:ℝ)^M.primeFactors.card ≤ c⁻¹*(M:ℝ)^δ := by
    rw [Finset.prod_const] at hb
    have hinv := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hM₀ _)) hb
    rw [inv_pow, inv_inv, mul_inv_rev, Real.rpow_neg hM₀.le, inv_inv, mul_comm] at hinv
    exact hinv
  have hp : (∏ p ∈ M.primeFactors, (p:ℝ)) ≤ M := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  have hprod : (∏ p ∈ M.primeFactors, (p:ℝ)^(3/4:ℝ)) ≤ (M:ℝ)^(3/4:ℝ) := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hp (by norm_num)
  rw [omittedEuler, omittedEuler, ← Finset.prod_div_distrib, norm_prod]
  calc
    _ ≤ ∏ p ∈ M.primeFactors, 4*(p:ℝ)^(3/4:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp =>
        outer_euler_root_bound (Nat.prime_of_mem_primeFactors hp) (χ.norm_le_one _) hw)
    _ = (4:ℝ)^M.primeFactors.card * ∏ p ∈ M.primeFactors, (p:ℝ)^(3/4:ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (c⁻¹*(M:ℝ)^δ) * (M:ℝ)^(3/4:ℝ) :=
      mul_le_mul hc4 hprod (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hM₀]; ring

end AbcLFunctions.DirichletSide
