import AbcLFunctions.FreyReflectionLevelFactors
import AbcLFunctions.ReflectionTwoCharacter

namespace AbcLFunctions
open DirichletSide
noncomputable section

/-- The auxiliary modulus only uses the odd prime divisors of the curve level. -/
theorem residueClassModulus_dvd_eight_mul (I : CurveInvariants) (E : RationalCurve) :
    residueClassModulus I E ∣ 8 * I.conductor E := by
  apply Nat.mul_dvd_mul_left
  exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.erase_subset ..)).trans
    (Nat.prod_primeFactors_dvd _)

/-- On every surviving Fourier coefficient the two conductor factors together
divide a fixed multiple of the square of the Frey level. -/
theorem frey_reflection_level_mul_conductor_dvd_eleven (F : TateLevelFrickeForms) (t : AbcTriple)
    (ξ χ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
    (C : CurveResidueClasses F.bsdInvariants (freyCurve t))
    (hd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (squareClassDirichletCharacter ξ).conductor →
      ¬ p ∣ (squareClassDirichletCharacter χ).conductor) :
    (F.paperReflectionClasses (freyCurve t)).conductor ξ C * (squareClassDirichletCharacter χ).conductor ∣
      2^11 * curveAlgorithmicConductor (freyCurve t)^2 := by
  let N := curveAlgorithmicConductor (freyCurve t)
  let lastChar := squareClassDirichletCharacter χ
  let Q := (F.paperReflectionClasses (freyCurve t)).conductor ξ C
  have hQ : Q ≠ 0 := ((F.paperReflectionClasses (freyCurve t)).conductor_pos ξ C).ne'
  have hN : N ≠ 0 := curveAlgorithmicConductor_ne_zero _
  have hlevel : lastChar.conductor ∣ 8 * N := lastChar.conductor_dvd_level.trans
    (residueClassModulus_dvd_eight_mul F.bsdInvariants (freyCurve t))
  apply (Nat.factorization_prime_le_iff_dvd (mul_ne_zero hQ lastChar.conductor_ne_zero)
    (mul_ne_zero (by decide) (pow_ne_zero 2 hN))).mp
  intro p hp
  rw [Nat.factorization_mul hQ lastChar.conductor_ne_zero,
    Nat.factorization_mul (by decide : (2:ℕ)^11 ≠ 0) (pow_ne_zero 2 hN),
    Finsupp.add_apply, Finsupp.add_apply]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp₂ : p = 2
  · subst p
    have hv := reflection_character_conductor_two_le (freyCurve t) lastChar
    have he : Q.factorization 2 ≤ 8 := frey_reflection_level_two_le_eight F t ξ C
    simp only [Nat.Prime.factorization_self Nat.prime_two, mul_one]
    omega
  · have he := frey_reflection_level_odd F t ξ C hp hp₂
    change Q.factorization p = (if p ∣ N then (if p ∣ _ then 2 else 1) else 0) at he
    have hp8 : ¬ p ∣ 8 := fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (hp.dvd_of_dvd_pow (show p ∣ 2^3 from h)))
    by_cases h : p ∣ N
    · have hpos := hp.factorization_pos_of_dvd hN h
      rw [ite_eq_left h] at he
      by_cases hr : p ∣ (squareClassDirichletCharacter ξ).conductor
      · have hz : lastChar.conductor.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd (hd p hp hp₂ hr)
        rw [ite_eq_left hr] at he
        omega
      · rw [ite_eq_right hr] at he
        have h1 := character_odd_conductor_exponent_le_one (freyCurve t) lastChar hp hp₂
        omega
    · have hz := Nat.factorization_eq_zero_of_not_dvd
            (show ¬p ∣ lastChar.conductor from fun d => (hp.dvd_mul.mp (d.trans hlevel)).elim hp8 h)
      rw [ite_eq_right h] at he
      omega

theorem frey_reflection_level_mul_conductor_dvd (F : TateLevelFrickeForms) (t : AbcTriple)
    (ξ χ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
    (C : CurveResidueClasses F.bsdInvariants (freyCurve t))
    (hd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (squareClassDirichletCharacter ξ).conductor →
      ¬ p ∣ (squareClassDirichletCharacter χ).conductor) :
    (F.paperReflectionClasses (freyCurve t)).conductor ξ C * (squareClassDirichletCharacter χ).conductor ∣
      2^15 * curveAlgorithmicConductor (freyCurve t)^2 :=
  (frey_reflection_level_mul_conductor_dvd_eleven F t ξ χ C hd).trans
    (mul_dvd_mul_right (by decide : (2:ℕ)^11 ∣ 2^15) _)

end
end AbcLFunctions
