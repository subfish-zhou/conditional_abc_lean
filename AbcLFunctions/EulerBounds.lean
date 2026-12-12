import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for omitted Euler factors

A finite set of small primes can be absorbed into a positive constant,
uniform in the conductor. This is the product estimate used in (3.12)
and in the last part of the proof of Lemma 3.3.
-/

open scoped BigOperators

namespace AbcLFunctions

/-- A product over distinct primes dividing a positive integer is bounded below
by a uniform negative power of that integer whenever all its factors are
uniformly bounded below by a positive constant. -/
theorem primeFactorProduct_lower {δ b : ℝ} (hδ : 0 < δ) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 0 < N → ∀ (s : Finset ℕ), s ⊆ N.primeFactors →
      ∀ f : ℕ → ℝ, (∀ p ∈ s, b⁻¹ ≤ f p) →
        C * (N : ℝ) ^ (-δ) ≤ ∏ p ∈ s, f p := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hinvpos : 0 < b⁻¹ := inv_pos.mpr hbpos
  have hinvle : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  obtain ⟨M, hM⟩ := exists_nat_ge (b ^ δ⁻¹)
  let t := Finset.range (M + 1)
  let small (p : ℕ) : ℝ := if p ∈ t then b⁻¹ else 1
  have hsmall_pos (p : ℕ) : 0 < small p := by
    by_cases hp : p ∈ t <;> simp [small, hp, hinvpos]
  have hsmall_le (p : ℕ) : small p ≤ 1 := by
    by_cases hp : p ∈ t <;> simp [small, hp, hinvle]
  refine ⟨∏ p ∈ t, small p, Finset.prod_pos (fun p _ => hsmall_pos p), ?_⟩
  intro N hN s hs f hf
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hfpos (p : ℕ) (hp : p ∈ s) : 0 < f p := hinvpos.trans_le (hf p hp)
  have hpone (p : ℕ) (hp : p ∈ s) : (1 : ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors (hs hp)).one_lt.le
  have hprod_nat : (∏ p ∈ s, p) ≤ N :=
    Nat.le_of_dvd hN ((Finset.prod_dvd_prod_of_subset s N.primeFactors id hs).trans
      (Nat.prod_primeFactors_dvd N))
  have hprod_cast : (∏ p ∈ s, (p : ℝ)) ≤ (N : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprod_nat
  have hprod_pow : (∏ p ∈ s, (p : ℝ) ^ δ) ≤ (N : ℝ) ^ δ := by
    rw [Real.finsetProd_rpow s (fun p => (p : ℝ)) (fun p _ => Nat.cast_nonneg p)]
    exact Real.rpow_le_rpow (Finset.prod_nonneg (fun p _ => Nat.cast_nonneg p)) hprod_cast hδ.le
  have hlocal (p : ℕ) (hp : p ∈ s) : small p ≤ f p * (p : ℝ) ^ δ := by
    by_cases hpt : p ∈ t
    · rw [show small p = b⁻¹ by simp [small, hpt]]
      exact (hf p hp).trans (le_mul_of_one_le_right (hfpos p hp).le
        (Real.one_le_rpow (hpone p hp) hδ.le))
    · have hMp : (M : ℝ) ≤ p := by
        have hn : ¬ p < M + 1 := fun h => hpt (Finset.mem_range.mpr h)
        have h : M ≤ p := (Nat.le_succ M).trans (Nat.le_of_not_gt hn)
        exact_mod_cast h
      have hbp : b ≤ (p : ℝ) ^ δ := calc
        b = (b ^ δ⁻¹) ^ δ := by rw [← Real.rpow_mul hbpos.le, inv_mul_cancel₀ hδ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (hM.trans hMp) hδ.le
      rw [show small p = 1 by simp [small, hpt], ← inv_mul_cancel₀ hbpos.ne']
      exact mul_le_mul (hf p hp) hbp hbpos.le (hfpos p hp).le
  rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hNpos δ)]
  calc
    (∏ p ∈ t, small p) ≤ ∏ p ∈ s.filter (· ∈ t), small p :=
      Finset.prod_le_prod_of_subset_of_le_one₀
        (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun p _ => (hsmall_pos p).le) (fun p _ _ => hsmall_le p)
    _ = ∏ p ∈ s, small p := by
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro p _
      by_cases hp : p ∈ t <;> simp [small, hp]
    _ ≤ ∏ p ∈ s, f p * (p : ℝ) ^ δ :=
      Finset.prod_le_prod₀ (fun p _ => (hsmall_pos p).le) hlocal
    _ = (∏ p ∈ s, f p) * (∏ p ∈ s, (p : ℝ) ^ δ) := Finset.prod_mul_distrib
    _ ≤ (∏ p ∈ s, f p) * (N : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_left hprod_pow (Finset.prod_nonneg (fun p hp => (hfpos p hp).le))

/-- The elementary conductor-uniform lower bound on the right of (3.12). -/
theorem omittedEuler_lower {δ : ℝ} (hδ : 0 < δ) :
    ∃ F : ℝ, 0 < F ∧ ∀ N : ℕ, 0 < N →
      F * (N : ℝ) ^ (-δ) ≤
        (2 / 5 : ℝ) * (∏ p ∈ N.primeFactors.erase 2, (1 + (p : ℝ)⁻¹)⁻¹) := by
  obtain ⟨C, hC, h⟩ := primeFactorProduct_lower (b := 2) hδ (by norm_num)
  refine ⟨(2 / 5 : ℝ) * C, by positivity, ?_⟩
  intro N hN
  have hproduct := h N hN _ (Finset.erase_subset 2 N.primeFactors)
    (fun p => (1 + (p : ℝ)⁻¹)⁻¹) (by
      intro p hp
      have hpone : (1 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).one_lt.le
      have hple : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpone
      apply inv_anti₀ (by positivity : 0 < 1 + (p : ℝ)⁻¹)
      calc
        (1 : ℝ) + (p : ℝ)⁻¹ ≤ 1 + 1 := add_le_add_right hple _
        _ = 2 := by norm_num)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hproduct (by norm_num : (0 : ℝ) ≤ 2 / 5)

/-- The finite Euler factor lower bound in Lemma 3.3, with primes over `2N`. -/
theorem residueEuler_lower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
      C * (N : ℝ) ^ (-δ) ≤
        ∏ p ∈ (2 * N).primeFactors, (1 - (p : ℝ)⁻¹) ^ (4 : ℕ) := by
  obtain ⟨C, hC, h⟩ := primeFactorProduct_lower (b := 16) hδ (by norm_num)
  refine ⟨C * (2 : ℝ) ^ (-δ), by positivity, ?_⟩
  intro N hN
  have htwon : 0 < 2 * N := Nat.mul_pos (by decide) hN
  have hpow := h (2 * N) htwon _ (fun _ hp => hp)
    (fun p => (1 - (p : ℝ)⁻¹) ^ (4 : ℕ)) (by
      intro p hp
      have hptwo : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hptwo
      have hhalf : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := calc
        (1 / 2 : ℝ) = 1 - 2⁻¹ := by norm_num
        _ ≤ _ := sub_le_sub_left hinv _
      calc
        (16 : ℝ)⁻¹ = (1 / 2 : ℝ) ^ (4 : ℕ) := by norm_num
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) hhalf _)
  simpa only [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2)
    (Nat.cast_nonneg N), mul_assoc] using hpow

end AbcLFunctions
