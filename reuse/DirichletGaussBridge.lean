import AbcLFunctions.DirichletCharacterFE
import GaussSign

/-! Gauss's sign theorem applied to the primitive quadratic characters in the
(w)-direction functional equation. -/

namespace AbcLFunctions.DirichletSide

theorem rootNumber_eq_one_of_quadratic_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    DirichletCharacter.rootNumber χ = 1 :=
  DBN.Gen.rootNumber_eq_one_of_real_primitive χ hprim
    (imaginary_part_zero_of_quadratic χ hquad)

theorem kronecker_at_odd_primes_of_quadratic_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hprim : χ.IsPrimitive) (hquad : χ.IsQuadratic) :
    DBN.Gen.Kprop χ :=
  (DBN.Gen.gauss_sign_aux q χ hprim (imaginary_part_zero_of_quadratic χ hquad)).2

theorem reflectionMultiplier_eq_of_quadratic_primitive
    {q q' : ℕ} [NeZero q] [NeZero q'] (χ : DirichletCharacter ℂ q)
    (χ' : DirichletCharacter ℂ q') (hprim : χ.IsPrimitive) (hprim' : χ'.IsPrimitive)
    (hquad : χ.IsQuadratic) (hquad' : χ'.IsQuadratic) (S : Finset ℕ) (Q : ℕ)
    (hparity : χ.Even ↔ χ'.Even)
    (hlocal : ∀ p ∈ S, χ (p : ZMod q) = χ' (p : ZMod q')) (w : ℂ) :
    reflectionMultiplier χ S Q w = reflectionMultiplier χ' S Q w := by
  apply reflectionMultiplier_eq_of_same_data χ χ' S Q hparity _ hlocal w
  rw [rootNumber_eq_one_of_quadratic_primitive χ hprim hquad,
    rootNumber_eq_one_of_quadratic_primitive χ' hprim' hquad']

end AbcLFunctions.DirichletSide

#print axioms DBN.Gen.rootNumber_eq_one_of_real_primitive
#print axioms DBN.Gen.gauss_sign_aux
#print axioms AbcLFunctions.DirichletSide.rootNumber_eq_one_of_quadratic_primitive
#print axioms AbcLFunctions.DirichletSide.reflectionMultiplier_eq_of_quadratic_primitive
