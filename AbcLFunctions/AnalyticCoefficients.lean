import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# The first-moment coefficients

Finite coefficient arguments from §3 of Li–Liu–Zhai, “L-functions and the abc
conjecture”. The coefficient bounds use the central-line sum-of-squares
description (3.3). The divisor identity is an identity of arithmetic functions.
-/

noncomputable section

open scoped BigOperators
open Finset

namespace AbcLFunctions

/-- The complex Hecke coefficient determined by the two Satake parameters. -/
def satakeCoefficient (α β : ℂ) (j : ℕ) : ℂ :=
  ∑ i ∈ range (j + 1), α ^ (j - i) * β ^ i


@[simp] theorem satakeCoefficient_zero (α β : ℂ) : satakeCoefficient α β 0 = 1 := by
  simp [satakeCoefficient]

theorem satakeCoefficient_succ (α β : ℂ) (n : ℕ) :
    satakeCoefficient α β (n + 1) = α * satakeCoefficient α β n + β ^ (n + 1) := by
  unfold satakeCoefficient
  rw [sum_range_succ, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    have hj : n + 1 - i = n - i + 1 := by omega
    rw [hj, pow_succ]
    ring
  · simp

theorem satakeCoefficient_hecke_recurrence (α β : ℂ) (hαβ : α * β = 1) (n : ℕ) :
    satakeCoefficient α β (n + 2) =
      (α + β) * satakeCoefficient α β (n + 1) - satakeCoefficient α β n := by
  calc
    _ = α * satakeCoefficient α β (n + 1) + β ^ (n + 2) :=
      satakeCoefficient_succ α β (n + 1)
    _ = α * satakeCoefficient α β (n + 1) +
        β * (satakeCoefficient α β (n + 1) - α * satakeCoefficient α β n) := by
      rw [satakeCoefficient_succ α β n, add_sub_cancel_left, pow_succ β (n + 1)]
      ring
    _ = (α + β) * satakeCoefficient α β (n + 1) -
        (α * β) * satakeCoefficient α β n := by ring
    _ = _ := by rw [hαβ, one_mul]

theorem norm_satakeCoefficient_le (α β : ℂ) (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1)
    (j : ℕ) : ‖satakeCoefficient α β j‖ ≤ (j : ℝ) + 1 := by
  unfold satakeCoefficient
  calc
    _ ≤ ∑ i ∈ range (j + 1), ‖α ^ (j - i) * β ^ i‖ := norm_sum_le _ _
    _ = _ := by simp [norm_pow, hα, hβ]


theorem satakeCoefficient_swap (α β : ℂ) (n : ℕ) :
    satakeCoefficient β α n = satakeCoefficient α β n := by
  unfold satakeCoefficient
  calc
    (∑ i ∈ range (n + 1), β ^ (n - i) * α ^ i) =
        ∑ i ∈ range (n + 1), β ^ (n - (n - i)) * α ^ (n - i) := by
      symm
      simpa using (sum_range_reflect (fun i => β ^ (n - i) * α ^ i) (n + 1))
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      have hreflect : n - (n - i) = i := by omega
      rw [hreflect, mul_comm]

theorem satakeCoefficient_real (α β : ℂ) (hαβ : α * β = 1) (hα : ‖α‖ = 1)
    (n : ℕ) : ((satakeCoefficient α β n).re : ℂ) = satakeCoefficient α β n := by
  apply Complex.conj_eq_iff_re.mp
  have hprod : α * star α = 1 := by
    change α * (starRingEnd ℂ) α = 1
    rw [Complex.mul_conj', hα]
    norm_num
  have hα0 : α ≠ 0 := by
    intro ha
    simp [ha] at hαβ
  have hβ : star α = β := mul_left_cancel₀ hα0 (hprod.trans hαβ.symm)
  have hback : star β = α := by rw [← hβ, star_star]
  unfold satakeCoefficient
  change (starRingEnd ℂ) _ = _
  simp only [map_sum, map_mul, map_pow, starRingEnd_apply, hβ, hback]
  exact satakeCoefficient_swap α β n

/-- The coefficient indexed by the previous prime power, with λ₋₁ = 0. -/
def previousHecke {R : Type*} [Zero R] (hecke : ℕ → R) : ℕ → R
  | 0 => 0
  | j + 1 => hecke j

/-- The last square in (3.3), with t = γ / √p in the paper. -/
def lastCorrection {R : Type*} [CommRing R] (hecke : ℕ → R) (t : R) (j : ℕ) : R :=
  (hecke j - t * previousHecke hecke j) ^ 2

/-- The partial sum of squares in (3.3). -/
def centralCorrection {R : Type*} [CommRing R] (hecke : ℕ → R) (t : R) (j : ℕ) : R :=
  ∑ i ∈ range (j + 1), lastCorrection hecke t i


/-- Real correction weights agree with complex correction weights for unit Satake parameters. -/
theorem centralCorrection_satake_eq_ofReal (α β : ℂ) (hαβ : α * β = 1)
    (hα : ‖α‖ = 1) (t : ℝ) (j : ℕ) :
    (↑(centralCorrection (fun i => (satakeCoefficient α β i).re) t j) : ℂ) =
      centralCorrection (satakeCoefficient α β) (t : ℂ) j := by
  unfold centralCorrection
  push_cast
  apply sum_congr rfl
  intro i _
  unfold lastCorrection
  push_cast
  have previousCast :
      (↑(previousHecke (fun k => (satakeCoefficient α β k).re) i) : ℂ) =
        previousHecke (satakeCoefficient α β) i := by
    cases i with
    | zero => simp [previousHecke]
    | succ i => exact satakeCoefficient_real α β hαβ hα i
  rw [satakeCoefficient_real α β hαβ hα i, previousCast]

theorem correctionParameter_bound (p γ : ℝ) (hp : 1 ≤ p) (hγ : |γ| ≤ 1) :
    |γ / Real.sqrt p| ≤ 1 := by
  have hs : 1 ≤ Real.sqrt p := by simpa using Real.sqrt_le_sqrt hp
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg p), div_le_iff₀ (by linarith)]
  linarith

theorem lastCorrection_nonneg (hecke : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    0 ≤ lastCorrection hecke t j :=
  sq_nonneg _

theorem lastCorrection_le_centralCorrection (hecke : ℕ → ℝ) (t : ℝ) (j : ℕ) :
    lastCorrection hecke t j ≤ centralCorrection hecke t j := by
  exact single_le_sum (fun i _ => lastCorrection_nonneg hecke t i) (by simp)

theorem centralCorrection_bounds (hecke : ℕ → ℝ) (t : ℝ) (h0 : hecke 0 = 1)
    (hCoeff : ∀ j, |hecke j| ≤ (j : ℝ) + 1) (ht : |t| ≤ 1) (j : ℕ) :
    1 ≤ centralCorrection hecke t j ∧ centralCorrection hecke t j ≤ ((j : ℝ) + 1) ^ 5 := by
  have prev (i : ℕ) : |previousHecke hecke i| ≤ (i : ℝ) := by
    cases i with
    | zero => simp [previousHecke]
    | succ i => simpa [previousHecke, Nat.cast_succ] using hCoeff i
  have localBound (i : ℕ) : |hecke i - t * previousHecke hecke i| ≤ 2 * (i : ℝ) + 1 := by
    calc
      _ ≤ |hecke i| + |t * previousHecke hecke i| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (hecke i) (-(t * previousHecke hecke i))
      _ ≤ ((i : ℝ) + 1) + 1 * (i : ℝ) := by
        rw [abs_mul]
        exact add_le_add (hCoeff i) (mul_le_mul ht (prev i) (abs_nonneg _) (by norm_num))
      _ = _ := by ring
  constructor
  · calc
      1 = lastCorrection hecke t 0 := by simp [lastCorrection, previousHecke, h0]
      _ ≤ _ := single_le_sum (fun i _ => lastCorrection_nonneg hecke t i) (by simp)
  · unfold centralCorrection
    calc
      _ ≤ ∑ _i ∈ range (j + 1), (2 * (j : ℝ) + 1) ^ 2 := by
        apply sum_le_sum
        intro i hi
        have hij : (i : ℝ) ≤ j := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
        have hb : |hecke i - t * previousHecke hecke i| ≤ 2 * (j : ℝ) + 1 := by
          linarith [localBound i]
        rw [lastCorrection, ← sq_abs]
        gcongr
      _ = ((j : ℝ) + 1) * (2 * (j : ℝ) + 1) ^ 2 := by
        simp [sum_const, nsmul_eq_mul]
      _ ≤ ((j : ℝ) + 1) * (((j : ℝ) + 1) ^ 2) ^ 2 := by
        gcongr
        nlinarith [sq_nonneg (j : ℝ)]
      _ = _ := by ring

/-- A product of prime-power coefficients, extended by zero at the integer zero. -/
def primePowerProduct (q : ℕ → ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else n.factorization.prod q, by simp⟩

theorem primePowerProduct_apply (q : ℕ → ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    primePowerProduct q n = ∏ p ∈ n.primeFactors, q p (n.factorization p) := by
  simp [primePowerProduct, hn, Nat.prod_factorization_eq_prod_primeFactors]

theorem primePowerProduct_multiplicative (q : ℕ → ℕ → ℝ) :
    (primePowerProduct q).IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  constructor
  · simp [primePowerProduct]
  · intro m n hm hn hmn
    simp only [primePowerProduct, ArithmeticFunction.coe_mk, hm, hn, mul_ne_zero hm hn,
      ite_false, Nat.factorization_mul_of_coprime hmn]
    exact Finsupp.prod_add_index_of_disjoint ((Nat.disjoint_primeFactors hm hn).2 hmn) _

theorem primePowerProduct_prime_pow (q : ℕ → ℕ → ℝ) (q0 : ∀ p, q p 0 = 1)
    {p : ℕ} (hp : p.Prime) (j : ℕ) : primePowerProduct q (p ^ j) = q p j := by
  rw [primePowerProduct_apply q (pow_ne_zero _ hp.ne_zero)]
  cases j with
  | zero => simp [q0]
  | succ j =>
    simp [Nat.primeFactors_prime_pow j.succ_ne_zero hp, hp.factorization_pow]

/-- The global correction weight P_{d,m}, for fixed d and E. -/
def correctionP (hecke : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : ArithmeticFunction ℝ :=
  primePowerProduct (fun p => centralCorrection (hecke p) (t p))

/-- The global last-square weight Q_{d,m}, for fixed d and E. -/
def correctionQ (hecke : ℕ → ℕ → ℝ) (t : ℕ → ℝ) : ArithmeticFunction ℝ :=
  primePowerProduct (fun p => lastCorrection (hecke p) (t p))

theorem correctionP_divisor_convolution (hecke : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (h0 : ∀ p, hecke p 0 = 1) :
    correctionP hecke t = (↑ArithmeticFunction.zeta : ArithmeticFunction ℝ) * correctionQ hecke t := by
  unfold correctionP correctionQ
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers
    _ (primePowerProduct_multiplicative _) _
    (ArithmeticFunction.isMultiplicative_zeta.natCast.mul
      (primePowerProduct_multiplicative _))).2
  intro p j hp
  have hQ0 (p : ℕ) : lastCorrection (hecke p) (t p) 0 = 1 := by
    simp [lastCorrection, previousHecke, h0 p]
  have hP0 (p : ℕ) : centralCorrection (hecke p) (t p) 0 = 1 := by
    simp [centralCorrection, hQ0]
  rw [ArithmeticFunction.coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp,
    primePowerProduct_prime_pow _ hP0 hp]
  apply sum_congr rfl
  intro i _
  rw [primePowerProduct_prime_pow _ hQ0 hp]

/-- The divisor sum in (3.14) for every integer m. -/
theorem correctionP_eq_sum_divisors (hecke : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (h0 : ∀ p, hecke p 0 = 1) (m : ℕ) :
    correctionP hecke t m = ∑ r ∈ m.divisors, correctionQ hecke t r := by
  rw [correctionP_divisor_convolution hecke t h0, ArithmeticFunction.coe_zeta_mul_apply]

/-- The three inequalities of (3.14) together with the lower bound in (3.2). -/
theorem correction_bounds (hecke : ℕ → ℕ → ℝ) (t : ℕ → ℝ)
    (h0 : ∀ p, p.Prime → hecke p 0 = 1)
    (hCoeff : ∀ p, p.Prime → ∀ j, |hecke p j| ≤ (j : ℝ) + 1)
    (ht : ∀ p, p.Prime → |t p| ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    1 ≤ correctionP hecke t m ∧ 0 ≤ correctionQ hecke t m ∧
      correctionQ hecke t m ≤ correctionP hecke t m ∧
      correctionP hecke t m ≤ (m.divisors.card : ℝ) ^ 5 := by
  rw [correctionP, correctionQ, primePowerProduct_apply _ hm, primePowerProduct_apply _ hm]
  have localBounds (p : ℕ) (hp : p ∈ m.primeFactors) :=
    centralCorrection_bounds (hecke p) (t p) (h0 p (Nat.prime_of_mem_primeFactors hp))
      (hCoeff p (Nat.prime_of_mem_primeFactors hp)) (ht p (Nat.prime_of_mem_primeFactors hp))
      (m.factorization p)
  refine ⟨?_, prod_nonneg fun p _ => lastCorrection_nonneg (hecke p) (t p) _,
    prod_le_prod₀ (fun p _ => lastCorrection_nonneg (hecke p) (t p) _)
      (fun p _ => lastCorrection_le_centralCorrection (hecke p) (t p) _), ?_⟩
  · simpa using (prod_le_prod₀ (s := m.primeFactors) (f := fun _ => (1 : ℝ))
      (g := fun p => centralCorrection (hecke p) (t p) (m.factorization p))
      (fun _ _ => zero_le_one) fun p hp => (localBounds p hp).1)
  · calc
      _ ≤ ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) ^ 5 :=
        prod_le_prod₀ (fun p hp => zero_le_one.trans (localBounds p hp).1)
          (fun p hp => (localBounds p hp).2)
      _ = _ := by rw [Nat.card_divisors hm, Nat.cast_prod, prod_pow]; simp


/-- The weight bounds for unit-modulus Satake parameters and γ of modulus at most one. -/
theorem satakeCorrection_bounds (α β : ℕ → ℂ) (γ : ℕ → ℝ)
    (hα : ∀ p, p.Prime → ‖α p‖ = 1) (hβ : ∀ p, p.Prime → ‖β p‖ = 1)
    (hγ : ∀ p, p.Prime → |γ p| ≤ 1) {m : ℕ} (hm : m ≠ 0) :
    let coefficients := fun p j => (satakeCoefficient (α p) (β p) j).re
    let ratio := fun p => γ p / Real.sqrt (p : ℝ)
    1 ≤ correctionP coefficients ratio m ∧ 0 ≤ correctionQ coefficients ratio m ∧
      correctionQ coefficients ratio m ≤ correctionP coefficients ratio m ∧
      correctionP coefficients ratio m ≤ (m.divisors.card : ℝ) ^ 5 := by
  apply correction_bounds _ _ (fun p _ => by simp) _ _ hm
  · intro p hp j
    exact (Complex.abs_re_le_norm _).trans (norm_satakeCoefficient_le _ _ (hα p hp) (hβ p hp) j)
  · intro p hp
    exact correctionParameter_bound (p : ℝ) (γ p) (by exact_mod_cast hp.one_lt.le) (hγ p hp)

/-- The sign-pairing step in the computation of κ_E in Lemma 3.3.  The
indexing type consists of the two signs and the local square classes. -/
theorem paired_residue_average {C : Type*} [Fintype C] [Nonempty C]
    (pair : Bool × C ≃ Bool × C) (rootNumber : Bool × C → ℝ)
    (hpair : ∀ z, rootNumber (pair z) = -rootNumber z) (A : ℝ) :
    A / (2 * (Fintype.card C : ℝ)) * (∑ z : Bool × C, (1 + rootNumber z)) = A := by
  classical
  have hsum : (∑ z : Bool × C, rootNumber z) = 0 := by
    have hp : (∑ z : Bool × C, rootNumber (pair z)) = ∑ z : Bool × C, rootNumber z :=
      pair.sum_comp rootNumber
    simp only [hpair, sum_neg_distrib] at hp
    linarith
  simp only [sum_add_distrib, hsum, add_zero, sum_const, card_univ, Fintype.card_prod,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul, mul_one]
  apply div_mul_cancel₀
  have hc : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  positivity


section FormalPowerSeries

open PowerSeries

variable {R : Type*} [CommRing R]

/-- The common cubic denominator of the Hecke square and cross-term series. -/
def heckeSquareDenominator (a : R) : R⟦X⟧ :=
  1 - C (a ^ 2 - 1) * X ^ 1 + C (a ^ 2 - 1) * X ^ 2 - X ^ 3

private theorem shiftedHecke_recurrence (hecke : ℕ → R) (a t : R)
    (h0 : hecke 0 = 1) (h1 : hecke 1 = a)
    (h : ∀ n, hecke (n + 2) = a * hecke (n + 1) - hecke n) (n : ℕ) :
    hecke (n + 2) - t * previousHecke hecke (n + 2) =
      a * (hecke (n + 1) - t * previousHecke hecke (n + 1)) -
        (hecke n - t * previousHecke hecke n) := by
  cases n with
  | zero =>
    simp only [previousHecke, h 0, h0, h1]
    ring
  | succ n =>
    simp only [previousHecke]
    rw [h (n + 1), h n]
    ring

private theorem square_recurrence (v : ℕ → R) (a : R)
    (h : ∀ n, v (n + 2) = a * v (n + 1) - v n) (n : ℕ) :
    v (n + 3) ^ 2 - (a ^ 2 - 1) * v (n + 2) ^ 2 +
      (a ^ 2 - 1) * v (n + 1) ^ 2 - v n ^ 2 = 0 := by
  have h3 : v (n + 3) = a * v (n + 2) - v (n + 1) := h (n + 1)
  rw [h3, h n]
  ring

/-- The ordinary generating function of the last squares, stated after
multiplication by the denominator. This is the numerator of (2.2) at u = 1. -/
theorem lastCorrection_powerSeries (hecke : ℕ → R) (a t : R)
    (h0 : hecke 0 = 1) (h1 : hecke 1 = a)
    (h : ∀ n, hecke (n + 2) = a * hecke (n + 1) - hecke n) :
    heckeSquareDenominator a * PowerSeries.mk (lastCorrection hecke t) =
      (1 + X ^ 1) * (1 + C (t ^ 2) * X ^ 1) - C (2 * t * a) * X ^ 1 := by
  have numerator :
      (1 + (X : R⟦X⟧) ^ 1) * (1 + C (t ^ 2) * X ^ 1) - C (2 * t * a) * X ^ 1 =
        1 + C (1 + t ^ 2 - 2 * t * a) * X ^ 1 + C (t ^ 2) * X ^ 2 := by
    simp only [map_add, map_sub, map_one]
    ring
  rw [numerator]
  ext n
  rw [heckeSquareDenominator, sub_mul, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
  simp only [map_add (coeff n), map_sub (coeff n), coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_one,
    coeff_X_pow]
  by_cases hn : n < 3
  · interval_cases n <;> simp [lastCorrection, previousHecke, h 0, h0, h1] <;> ring
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
    have h0k : k + 3 ≠ 0 := by omega
    have h1k : k + 3 ≠ 1 := by omega
    have h2k : k + 3 ≠ 2 := by omega
    have hs1 : k + 3 - 1 = k + 2 := by omega
    have hs2 : k + 3 - 2 = k + 1 := by omega
    have hs3 : k + 3 - 3 = k := by omega
    simp only [ite_eq_right h0k, ite_eq_right h1k, ite_eq_right h2k, ite_eq_left (show 1 ≤ k + 3 by omega),
      ite_eq_left (show 2 ≤ k + 3 by omega), ite_eq_left (show 3 ≤ k + 3 by omega),
      hs1, hs2, hs3, add_zero, mul_zero]
    exact square_recurrence (fun n => hecke n - t * previousHecke hecke n) a
      (shiftedHecke_recurrence hecke a t h0 h1 h) k

/-- Multiplying the generating function of partial sums by 1−X recovers the
generating function of the successive summands. -/
theorem centralCorrection_powerSeries_partial_sum (hecke : ℕ → R) (t : R) :
    (1 - X) * PowerSeries.mk (centralCorrection hecke t) =
      PowerSeries.mk (lastCorrection hecke t) := by
  ext n
  rw [sub_mul, one_mul]
  cases n with
  | zero => simp [centralCorrection]
  | succ n =>
    simp only [map_sub, coeff_mk, coeff_succ_X_mul, centralCorrection]
    rw [sum_range_succ]
    ring

/-- Factorization of the cubic denominator at Satake parameters αβ = 1. -/
theorem heckeSquareDenominator_factor (α β : R) (hαβ : α * β = 1) :
    heckeSquareDenominator (α + β) = (1 - X) * (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) := by
  have h : C α * C β = (1 : R⟦X⟧) := by rw [← map_mul, hαβ, map_one]
  have hsq : (C α : R⟦X⟧) ^ 2 * (C β) ^ 2 = 1 := by rw [← mul_pow, h, one_pow]
  have hsum : ((C α + C β : R⟦X⟧) ^ 2 - 1) = C α ^ 2 + C β ^ 2 + 1 := by
    linear_combination 2 * h
  simp only [heckeSquareDenominator, map_add, map_sub, map_pow, map_one, hsum]
  linear_combination (X ^ 3 - X ^ 2) * hsq

/-- Equation (3.3) with the denominator of (2.2) cleared. -/
theorem centralCorrection_powerSeries (α β : R) (hαβ : α * β = 1)
    (hecke : ℕ → R) (t : R) (h0 : hecke 0 = 1) (h1 : hecke 1 = α + β)
    (h : ∀ n, hecke (n + 2) = (α + β) * hecke (n + 1) - hecke n) :
    ((1 - X) * (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) * (1 - X)) *
        PowerSeries.mk (centralCorrection hecke t) =
      (1 + X) * (1 + C (t ^ 2) * X) - C (2 * t * (α + β)) * X := by
  rw [← heckeSquareDenominator_factor α β hαβ, mul_assoc,
    centralCorrection_powerSeries_partial_sum]
  simpa using lastCorrection_powerSeries hecke (α + β) t h0 h1 h


/-- The correction identity with the actual geometric Satake sum as coefficient. -/
theorem satake_centralCorrection_powerSeries (α β : ℂ) (hαβ : α * β = 1) (t : ℂ) :
    ((1 - X) * (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) * (1 - X)) *
        PowerSeries.mk (centralCorrection (satakeCoefficient α β) t) =
      (1 + X) * (1 + C (t ^ 2) * X) - C (2 * t * (α + β)) * X := by
  apply centralCorrection_powerSeries α β hαβ
  · exact satakeCoefficient_zero α β
  · simp [satakeCoefficient_succ]
  · exact satakeCoefficient_hecke_recurrence α β hαβ

end FormalPowerSeries

end AbcLFunctions

