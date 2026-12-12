import AbcLFunctions.PrimitiveCharacterSieve
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

namespace AbcLFunctions
open Finset Classical
open scoped ComplexConjugate
noncomputable section

/-- Restricting character orthogonality to odd characters subtracts the
congruence with the opposite sign. -/
theorem sum_odd_characters {N : ℕ} [NeZero N] (a : ZMod N) (b : (ZMod N)ˣ) :
    2 * ∑ χ : DirichletCharacter ℂ N with χ.Odd, χ a * conj (χ b) =
      (if (b : ZMod N) = a then (N.totient : ℂ) else 0) -
      (if (b : ZMod N) = -a then (N.totient : ℂ) else 0) := by
  classical
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit a,
    ← DirichletCharacter.sum_char_inv_mul_char_eq ℂ b.isUnit (-a),
    ← sum_sub_distrib, sum_filter, mul_sum]
  apply sum_congr rfl
  intro χ _
  rw [PrimitiveSieve.conj_character_unit, show -a = (-1)*a by ring, map_mul]
  rcases χ.even_or_odd with he | ho
  · rw [ite_eq_right he.not_odd, show χ (-1) = 1 from he]
    ring
  · rw [ite_eq_left ho, show χ (-1) = -1 from ho]
    ring

/-- The middle-third example in §2.2. In this interval, the two
congruences are exactly equality and a sum equal to the modulus. -/
theorem middleThird_odd_character_projection {N n m : ℕ} (hN : 2 < N)
    (hnl : N ≤ 3*n) (hnu : 3*n ≤ 2*N) (hml : N ≤ 3*m) (hmu : 3*m ≤ 2*N)
    (hm : m.Coprime N) :
    (2 / (N.totient : ℂ)) *
      (∑ χ : DirichletCharacter ℂ N with χ.Odd, χ (n : ZMod N)*conj (χ (m : ZMod N))) =
      (if n = m then (1 : ℂ) else 0) - (if n+m = N then (1 : ℂ) else 0) := by
  classical
  let : NeZero N := ⟨by omega⟩
  let b := ZMod.unitOfCoprime m hm
  have hb : (b : ZMod N) = m := ZMod.coe_unitOfCoprime m hm
  have he : ((m : ZMod N) = n) ↔ n = m := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega : m < N),
      Nat.mod_eq_of_lt (by omega : n < N), eq_comm]
  have hop : ((m : ZMod N) = -(n : ZMod N)) ↔ n+m=N := by
    rw [eq_neg_iff_add_eq_zero, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    constructor
    · rintro ⟨k,hk⟩
      by_cases h₀ : k = 0
      · simp [h₀] at hk
        omega
      by_cases h₁ : k = 1
      · simp [h₁] at hk
        omega
      have h := Nat.mul_le_mul_left N (show 2 ≤ k by omega)
      omega
    · intro h
      rw [Nat.add_comm,h]
  have h := sum_odd_characters (n : ZMod N) b
  rw [hb,if_congr he rfl rfl,if_congr hop rfl rfl] at h
  have hφ : (N.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  field_simp [hφ]
  split_ifs at h ⊢ <;> linear_combination h

end
end AbcLFunctions
