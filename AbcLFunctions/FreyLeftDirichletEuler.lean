import AbcLFunctions.DirichletCharacterFE
import AbcLFunctions.EulerBounds

/-! Deleted Dirichlet Euler factors on the variable left boundary of §4.2. -/

namespace AbcLFunctions.DirichletSide

open Complex
open scoped BigOperators

/-- A normalized inverse Euler root on any line of nonpositive real part. -/
theorem left_euler_root_bound {p : ℕ} (hp : p.Prime) {ρ : ℝ} (hρ : 0 ≤ ρ) {α w : ℂ}
    (hα : ‖α‖ ≤ 1) (hw : w.re = -ρ) :
    ‖(1-α*(p:ℂ)^(-w)) / (1-α*(p:ℂ)^(-(1-w)))‖ ≤ 4*(p:ℝ)^ρ := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : 1 ≤ (p:ℝ) := by linarith
  have h₀ := zero_lt_one.trans_le h₁
  have hn : ‖α*(p:ℂ)^(-w)‖ ≤ (p:ℝ)^ρ := by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos h₀, neg_re, hw, neg_neg]
    exact mul_le_of_le_one_left (by positivity) hα
  have hd : ‖α*(p:ℂ)^(-(1-w))‖ ≤ 1/2 := by
    rw [norm_mul, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos h₀, neg_re, sub_re, one_re, hw]
    calc
      _ ≤ (p:ℝ)^(-(1 - -ρ):ℝ) := mul_le_of_le_one_left (by positivity) hα
      _ ≤ (p:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith)
      _ ≤ _ := by rw [Real.rpow_neg_one]; simpa using inv_anti₀ (by norm_num : (0:ℝ)<2) h₂
  have hlow := norm_sub_norm_le (1:ℂ) (α*(p:ℂ)^(-(1-w)))
  rw [norm_one] at hlow
  have hhigh := norm_sub_le (1:ℂ) (α*(p:ℂ)^(-w))
  rw [norm_one] at hhigh
  have hden : 1/2 ≤ ‖1-α*(p:ℂ)^(-(1-w))‖ := by linarith
  have hnum : ‖1-α*(p:ℂ)^(-w)‖ ≤ 2*(p:ℝ)^ρ := by
    linarith [Real.one_le_rpow h₁ hρ]
  rw [norm_div]
  calc
    _ ≤ (2*(p:ℝ)^ρ)/(1/2) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = _ := by ring

/-- At a prime of the primitive conductor the omitted Euler quotient equals one. -/
theorem dirichlet_ramified_euler_ratio {q p : ℕ} (χ : DirichletCharacter ℂ q)
    (hp : p.Prime) (hq : p ∣ q) (w : ℂ) :
    (1-χ (p : ZMod q)*(p:ℂ)^(-w)) / (1-χ (p : ZMod q)*(p:ℂ)^(-(1-w))) = 1 := by
  have hnu : ¬ IsUnit (p : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
    exact not_not.mpr hq
  simp [χ.map_nonunit hnu]

/-- The actual degree-one product in the Dirichlet reflection matrix,
uniformly in its character, imaginary height and conductor support. -/
theorem omittedEuler_left_ratio_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ρ : ℝ), 0 ≤ ρ → ∀ (M : ℕ), 0 < M → ∀ (q : ℕ) (χ : DirichletCharacter ℂ q)
      (w : ℂ), w.re = -ρ →
      ‖omittedEuler χ M.primeFactors w / omittedEuler χ M.primeFactors (1-w)‖
        ≤ K*(M:ℝ)^(ρ+δ) := by
  obtain ⟨c,hc,h⟩ := primeFactorProduct_lower (b := 4) hδ (by norm_num)
  refine ⟨c⁻¹, inv_pos.mpr hc, fun ρ hρ M hM q χ w hw => ?_⟩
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
  have hprod : (∏ p ∈ M.primeFactors, (p:ℝ)^ρ) ≤ (M:ℝ)^ρ := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hp hρ
  rw [omittedEuler, omittedEuler, ← Finset.prod_div_distrib, norm_prod]
  calc
    _ ≤ ∏ p ∈ M.primeFactors, 4*(p:ℝ)^ρ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp =>
        left_euler_root_bound (Nat.prime_of_mem_primeFactors hp) hρ (χ.norm_le_one _) hw)
    _ = (4:ℝ)^M.primeFactors.card * ∏ p ∈ M.primeFactors, (p:ℝ)^ρ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (c⁻¹*(M:ℝ)^δ) * (M:ℝ)^ρ :=
      mul_le_mul hc4 hprod (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hM₀]; ring

end AbcLFunctions.DirichletSide
