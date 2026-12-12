/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! The Kronecker symbol and the lemmas used by the half-integral weight multiplier.
Adapted from the TauCeti KroneckerSymbol, GcdSplit and ZModChar modules at
d91980bdc255e6e50506be147ad9bcb88eb9fcc0. -/

public section
namespace Nat

/-- **Coprimality splits at a prime.** Writing `n = p ^ e * n'` with `p ∤ n'`, the number `m` is
coprime to `n` exactly when `p ∣ m` forces `e = 0` and `m` is coprime to `n'`. For `p` not prime
the exponent is `0` and `n' = n`, so the statement holds trivially. -/
theorem coprime_iff_coprime_ordCompl {p m n : ℕ} :
    m.Coprime n ↔ (p ∣ m → n.factorization p = 0) ∧ m.Coprime (ordCompl[p] n) := by
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  rw [Nat.coprime_mul_iff_right]
  refine and_congr_left' ?_
  rcases eq_or_ne (n.factorization p) 0 with he | he
  · simp [he]
  · rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he), Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
    simp [he]


end Nat

namespace ZMod

/-- The character `χ₈` vanishes exactly at the even integers. -/
theorem χ₈_intCast_eq_zero_iff (a : ℤ) : χ₈ a = 0 ↔ 2 ∣ a := by
  rw [χ₈_int_eq_if_mod_eight, Int.dvd_iff_emod_eq_zero]
  split_ifs <;> simp_all

end ZMod

open ZMod

namespace TauCeti

/-! ### Definition and the values at `0`, `-1`, `2` and odd denominators -/

/-- The **Kronecker symbol** `(a / b)`: the extension of the Jacobi symbol `jacobiSym a b` to all
integer denominators `b`, multiplicative in `b` (over nonzero factors, `kroneckerSym_mul_right`)
and with the standard values at `2`, `-1` and `0`: `(a / 2) = χ₈ a`, `(a / -1)` is the sign of
`a` with `(0 / -1) = 1`, and `(a / 0)` is `1` for `a = ±1` and `0` otherwise. For `b ≠ 0` with
`|b| = 2 ^ e * m`, `m` odd, it is `(a / -1)^[b < 0] * χ₈ a ^ e * J(a | m)`. -/
def kroneckerSym (a b : ℤ) : ℤ :=
  if b = 0 then if a = 1 ∨ a = -1 then 1 else 0
  else (if a < 0 ∧ b < 0 then -1 else 1) * χ₈ a ^ padicValNat 2 b.natAbs *
    jacobiSym a (b.natAbs.divMaxPow 2)

/-- `(a / 0)` is `1` for `a = ±1` and `0` otherwise. It is not `jacobiSym a 0 = 1`. -/
@[simp]
theorem kroneckerSym_zero_right (a : ℤ) :
    kroneckerSym a 0 = if a = 1 ∨ a = -1 then 1 else 0 :=
  ite_eq_left rfl

/-- The Kronecker symbol at a nonzero denominator `b`, with `|b| = 2 ^ e * m` and `m` odd. -/
theorem kroneckerSym_of_ne_zero (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    kroneckerSym a b = (if a < 0 ∧ b < 0 then -1 else 1) * χ₈ a ^ b.natAbs.factorization 2 *
      jacobiSym a (ordCompl[2] b.natAbs) := by
  rw [Nat.factorization_def _ Nat.prime_two, ← Nat.padicValNat_def,
    ← Nat.eq_div_of_mul_eq_left (pow_ne_zero _ two_ne_zero)
      (Nat.divMaxPow_mul_pow_padicValNat 2 b.natAbs)]
  exact ite_eq_right hb

/-- At an odd denominator `b`, of either sign, the Kronecker symbol is the Jacobi symbol at `|b|`,
times `-1` when both `a < 0` and `b < 0`. -/
theorem kroneckerSym_of_odd (a : ℤ) {b : ℤ} (hb : Odd b) :
    kroneckerSym a b = (if a < 0 ∧ b < 0 then -1 else 1) * jacobiSym a b.natAbs := by
  have h2 : ¬ 2 ∣ b.natAbs := Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (Int.natAbs_odd.mpr hb))
  rw [kroneckerSym_of_ne_zero a (by rintro rfl; exact Int.not_odd_zero hb),
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr h2),
    Nat.factorization_eq_zero_of_not_dvd h2, pow_zero, mul_one]

/-- At an odd positive denominator the Kronecker symbol is the Jacobi symbol. -/
theorem kroneckerSym_eq_jacobiSym (a : ℤ) {b : ℕ} (hb : Odd b) :
    kroneckerSym a b = jacobiSym a b := by
  rw [kroneckerSym_of_odd a (Int.odd_natCast b |>.mpr hb), Int.natAbs_natCast,
    ite_eq_right (fun h ↦ (Int.natCast_nonneg b).not_gt h.2), one_mul]

/-- At an odd prime the Kronecker symbol is the Legendre symbol. -/
theorem kroneckerSym_eq_legendreSym (a : ℤ) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    kroneckerSym a p = legendreSym p a := by
  rw [kroneckerSym_eq_jacobiSym a ((Fact.out : p.Prime).odd_of_ne_two hp),
    jacobiSym.legendreSym.to_jacobiSym]

/-- `(a / 1) = 1`. -/
@[simp]
theorem kroneckerSym_one_right (a : ℤ) : kroneckerSym a 1 = 1 := by
  simpa using kroneckerSym_eq_jacobiSym a odd_one

/-- `(a / -1)` is `-1` for `a < 0` and `1` otherwise. -/
@[simp]
theorem kroneckerSym_neg_one_right (a : ℤ) :
    kroneckerSym a (-1) = if a < 0 then -1 else 1 := by
  rw [kroneckerSym_of_odd a (by decide), Int.natAbs_neg, Int.natAbs_one, jacobiSym.one_right,
    mul_one]
  simp


/-- The Kronecker symbol `(a / b)` vanishes exactly when `a` and `b` have a common factor, as for
`jacobiSym.eq_zero_iff`. At `b = 0` this says that `(a / 0) ≠ 0` exactly for `a = ±1`. -/
theorem kroneckerSym_eq_zero_iff {a b : ℤ} : kroneckerSym a b = 0 ↔ a.gcd b ≠ 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [kroneckerSym_zero_right, Int.gcd_zero_right, Ne, Int.natAbs_eq_iff, Nat.cast_one]
    split_ifs <;> simp_all
  have hm : ordCompl[2] b.natAbs ≠ 0 := (Nat.ordCompl_pos 2 (Int.natAbs_ne_zero.mpr hb)).ne'
  have hs : (if a < 0 ∧ b < 0 then -1 else 1 : ℤ) ≠ 0 := by split_ifs <;> norm_num
  -- Writing `|b| = 2 ^ e * m` with `m` odd, `a` and `b` have a common factor exactly when `a` is
  -- even and `e ≠ 0`, or `a` and `m` have one.
  rw [kroneckerSym_of_ne_zero a hb, Int.gcd_eq_natAbs_gcd_natAbs, Ne,
    ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_coprime_ordCompl (p := 2)]
  simp only [mul_eq_zero, hs, false_or, pow_eq_zero_iff', χ₈_intCast_eq_zero_iff,
    jacobiSym.eq_zero_iff, Ne, hm, not_false_eq_true, true_and, Int.gcd_eq_natAbs_gcd_natAbs,
    Int.natAbs_natCast, not_and_or, not_imp, Nat.coprime_iff_gcd_eq_one, ← Int.natCast_dvd,
    Nat.cast_ofNat]

/-- `(0 / b)` is `1` for `b = ±1` and `0` otherwise. -/
@[simp]
theorem kroneckerSym_zero_left (b : ℤ) : kroneckerSym 0 b = if b = 1 ∨ b = -1 then 1 else 0 := by
  by_cases hb : b = 1 ∨ b = -1
  · rcases hb with rfl | rfl <;> simp
  · rw [ite_eq_right hb, kroneckerSym_eq_zero_iff, Int.gcd_zero_left]
    omega

/-- The Kronecker symbol takes only the values `0`, `1` and `-1`. -/
theorem kroneckerSym_trichotomy (a b : ℤ) :
    kroneckerSym a b = 0 ∨ kroneckerSym a b = 1 ∨ kroneckerSym a b = -1 := by
  rw [← Int.abs_le_one_iff]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [kroneckerSym_zero_right]
    split_ifs <;> simp
  have hs : |(if a < 0 ∧ b < 0 then -1 else 1 : ℤ)| ≤ 1 := by split_ifs <;> simp
  have h₈ : |(χ₈ a : ℤ)| ≤ 1 := Int.abs_le_one_iff.mpr (isQuadratic_χ₈ a)
  have hJ : |jacobiSym a (ordCompl[2] b.natAbs)| ≤ 1 :=
    Int.abs_le_one_iff.mpr (jacobiSym.trichotomy _ _)
  have hmul (x y : ℤ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans hy
  rw [kroneckerSym_of_ne_zero a hb]
  exact hmul _ _ (hmul _ _ hs (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) h₈)) hJ


end TauCeti
