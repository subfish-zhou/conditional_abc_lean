import AbcLFunctions.FreyCharacterRamification

namespace AbcLFunctions
open Finset DirichletSide

/-- The reflection modulus contains exactly three factors of two, including
when the original elliptic conductor is even. -/
theorem residueClassModulus_factorization_two (I : CurveInvariants) (E : RationalCurve) :
    (residueClassModulus I E).factorization 2 = 3 := by
  classical
  let S := (I.conductor E).primeFactors.erase 2
  have hcop : Nat.Coprime 2 (∏ q ∈ S, q) := Nat.coprime_prod_right_iff.mpr (fun q hq =>
    (Nat.coprime_primes Nat.prime_two (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2)).mpr
      (Finset.mem_erase.mp hq).1.symm)
  have hn : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).ne_zero)
  change (8*(∏ q ∈ S, q)).factorization 2 = 3
  rw [Nat.factorization_mul (by decide : (8:ℕ) ≠ 0) hn, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (Nat.prime_two.coprime_iff_not_dvd.mp hcop), add_zero]
  exact Nat.factorization_pow_self (n := 3) Nat.prime_two

/-- Every primitive Dirichlet conductor on the square-class reflection modulus
has two-adic exponent at most three. -/
theorem reflection_character_conductor_two_le {I : CurveInvariants} (E : RationalCurve)
    (χ : DirichletCharacter ℂ (residueClassModulus I E)) :
    χ.conductor.factorization 2 ≤ 3 := by
  have H := (Nat.factorization_le_iff_dvd χ.conductor_ne_zero (residueClassModulus_pos I E).ne').mpr
    χ.conductor_dvd_level 2
  simpa only [residueClassModulus_factorization_two] using H

end AbcLFunctions
