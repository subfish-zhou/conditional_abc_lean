import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The divisor-function majorant used for the total smoothing mass in (3.5). -/

open scoped BigOperators

namespace AbcLFunctions

/-- The divisor function is bounded by every positive power, with a constant
depending only on the exponent. -/
theorem cardDivisors_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  let a : ℝ := 2 ^ δ
  have ha : 1 < a := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (1 : ℝ) < 2) hδ
  have ha_sub : 0 < a - 1 := sub_pos.mpr ha
  let A : ℝ := 1 + (a - 1)⁻¹
  have hA : 1 ≤ A := le_add_of_nonneg_right (inv_nonneg.mpr ha_sub.le)
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hAslope : 1 ≤ A * (a - 1) := calc
    1 = (a - 1)⁻¹ * (a - 1) := (inv_mul_cancel₀ ha_sub.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ha_sub.le
  have hBernoulli (k : ℕ) : (k : ℝ) + 1 ≤ A * a ^ k := calc
    (k : ℝ) + 1 ≤ (k : ℝ) * (A * (a - 1)) + A :=
      add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg k) hAslope) hA
    _ = A * (1 + (k : ℝ) * (a - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_add_mul_sub_le_pow (le_trans (by norm_num) ha.le) k) hApos.le
  obtain ⟨M, hM⟩ := exists_nat_ge ((2 : ℝ) ^ δ⁻¹)
  let t := Finset.range (M + 1)
  let cost (p : ℕ) : ℝ := if p ∈ t then A else 1
  have hcost (p : ℕ) : 1 ≤ cost p := by
    by_cases hp : p ∈ t <;> simp [cost, hp, hA]
  refine ⟨∏ p ∈ t, cost p, Finset.prod_pos (fun p _ => zero_lt_one.trans_le (hcost p)), ?_⟩
  intro n
  by_cases hn : n = 0
  · subst n
    simpa using mul_nonneg (Finset.prod_nonneg (fun p _ => zero_le_one.trans (hcost p)))
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 0) δ)
  have hlocal (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤ cost p * ((p : ℝ) ^ δ) ^ n.factorization p := by
    have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hpt : p ∈ t
    · rw [show cost p = A by simp [cost, hpt]]
      apply (hBernoulli _).trans
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity)
          (Real.rpow_le_rpow (by norm_num) hp₂ hδ.le) _) hApos.le
    · rw [show cost p = 1 by simp [cost, hpt], one_mul]
      have hnat : M ≤ p := (Nat.le_succ M).trans
        (Nat.le_of_not_gt (fun h => hpt (Finset.mem_range.mpr h)))
      have hMp : (M : ℝ) ≤ p := by exact_mod_cast hnat
      have hlarge : (2 : ℝ) ≤ (p : ℝ) ^ δ := calc
        (2 : ℝ) = ((2 : ℝ) ^ δ⁻¹) ^ δ := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), inv_mul_cancel₀ hδ.ne', Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (hM.trans hMp) hδ.le
      calc
        _ ≤ (2 : ℝ) ^ n.factorization p := by
          simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one, add_comm] using
            one_add_mul_sub_le_pow (by norm_num : (-1 : ℝ) ≤ 2) (n.factorization p)
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hlarge _
  have hcost_prod : (∏ p ∈ n.primeFactors, cost p) ≤ ∏ p ∈ t, cost p := by
    calc
      (∏ p ∈ n.primeFactors, cost p) =
          ∏ p ∈ n.primeFactors.filter (· ∈ t), cost p := by
        rw [Finset.prod_filter]
        apply Finset.prod_congr rfl
        intro p _
        by_cases hp : p ∈ t <;> simp [cost, hp]
      _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le₀
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p _ => zero_le_one.trans (hcost p)) (fun p _ _ => hcost p)
  have hpower_prod :
      (∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ n.factorization p) = (n : ℝ) ^ δ := by
    calc
      _ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ δ := by
        apply Finset.prod_congr rfl
        intro p _
        rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p),
          ← Real.rpow_natCast_mul (Nat.cast_nonneg p), mul_comm δ]
      _ = _ := by
        rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
        simp only [← Nat.cast_pow, ← Nat.cast_prod, ← Nat.prod_primeFactors_pow_factorization hn]
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      simp only [Nat.card_divisors hn, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
    _ ≤ ∏ p ∈ n.primeFactors, cost p * ((p : ℝ) ^ δ) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun p _ => by positivity) hlocal
    _ = (∏ p ∈ n.primeFactors, cost p) * (n : ℝ) ^ δ := by
      rw [Finset.prod_mul_distrib, hpower_prod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcost_prod (by positivity)

/-- Absolute convergence of the majorant on the right of (3.5). -/
theorem summable_divisorCard_pow_five_div_sq :
    Summable (fun m : ℕ => ((m.divisors.card : ℝ) ^ (5 : ℕ)) / (m : ℝ) ^ (2 : ℕ)) := by
  obtain ⟨C, _, hC⟩ := cardDivisors_le_rpow (δ := 1 / 10) (by norm_num)
  have hs : Summable (fun m : ℕ => C ^ (5 : ℕ) * (m : ℝ) ^ (-3 / 2 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num : (-3 / 2 : ℝ) < -1)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hs
  by_cases hm : m = 0
  · subst m
    simp
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  calc
    _ ≤ (C * (m : ℝ) ^ (1 / 10 : ℝ)) ^ (5 : ℕ) / (m : ℝ) ^ (2 : ℕ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hC m) _) (by positivity)
    _ = C ^ (5 : ℕ) * ((m : ℝ) ^ (1 / 2 : ℝ) / (m : ℝ) ^ (2 : ℝ)) := by
      rw [mul_pow, mul_div_assoc, ← Real.rpow_mul_natCast hmpos.le, Real.rpow_two]
      norm_num
    _ = _ := by
      rw [← Real.rpow_sub hmpos]
      norm_num

end AbcLFunctions
