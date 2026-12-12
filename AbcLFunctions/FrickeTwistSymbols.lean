import AbcLFunctions.CoprimeTwistRootNumber
import SquarefreeJacobiChar

namespace AbcLFunctions
open DirichletSide ZMod

private theorem signed_discriminant_cases {D : ℤ} (hD : D % 4 = 1) :
    (D = (D.natAbs : ℤ) ∧ D.natAbs % 4 = 1 ∧ D.sign = 1) ∨
    (D = -(D.natAbs : ℤ) ∧ D.natAbs % 4 = 3 ∧ D.sign = -1) := by
  by_cases h : 0 ≤ D
  · have hh := Int.natAbs_of_nonneg h
    exact Or.inl ⟨hh.symm, by omega, Int.sign_eq_one_of_pos (by omega)⟩
  · have hh := Int.natAbs_of_nonneg (show 0 ≤ -D by omega)
    rw [Int.natAbs_neg] at hh
    exact Or.inr ⟨by omega, by omega, Int.sign_eq_neg_one_of_neg (by omega)⟩

theorem signedJacobi_prime {D : ℤ} (hD : D % 4 = 1) (hs : Squarefree D.natAbs)
    {p : ℕ} (hp : p.Prime) :
    squarefreeJacobiChar D.natAbs (p : ZMod D.natAbs) = (oddDiscriminantLocalSymbol D p : ℂ) := by
  rw [← Int.cast_natCast, squarefreeJacobiChar_intCast hs]
  congr 1
  rcases signed_discriminant_cases hD with ⟨he, hm, _⟩ | ⟨he, hm, _⟩
  · have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hm)
    by_cases h₂ : p = 2
    · subst p
      simp only [oddDiscriminantLocalSymbol, ↓reduceIte, Nat.cast_ofNat, jacobiSym.at_two ho]
      conv_rhs => rw [he, Int.cast_natCast]
    · simp only [oddDiscriminantLocalSymbol, ite_eq_right h₂]
      nth_rw 2 [he]
      exact jacobiSym.quadratic_reciprocity_one_mod_four' (hp.eq_two_or_odd'.resolve_left h₂) hm
  · have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hm)
    by_cases h₂ : p = 2
    · subst p
      simp only [oddDiscriminantLocalSymbol, ↓reduceIte, Nat.cast_ofNat, jacobiSym.at_two ho]
      conv_rhs => rw [he, Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul, map_mul]
      have hχ : χ₈ (-1 : ZMod 8) = 1 := by decide
      rw [hχ, one_mul]
    · have hpo := hp.eq_two_or_odd'.resolve_left h₂
      simp only [oddDiscriminantLocalSymbol, ite_eq_right h₂]
      conv_rhs => rw [he, jacobiSym.neg _ hpo]
      by_cases hm' : p % 4 = 1
      · rw [χ₄_nat_one_mod_four hm', one_mul]
        exact jacobiSym.quadratic_reciprocity_one_mod_four hm' ho
      · have hm'' : p % 4 = 3 := by have := Nat.odd_iff.mp hpo; omega
        rw [χ₄_nat_three_mod_four hm'', neg_one_mul]
        exact jacobiSym.quadratic_reciprocity_three_mod_four hm'' hm

theorem signedJacobi_neg_level {D : ℤ} (hD : D % 4 = 1) (hs : Squarefree D.natAbs)
    {N : ℕ} (hN : N ≠ 0) :
    squarefreeJacobiChar D.natAbs (-(N : ZMod D.natAbs)) = (D.sign : ℂ) *
      ∏ p ∈ N.primeFactors, (oddDiscriminantLocalSymbol D p : ℂ) ^ N.factorization p := by
  have hsg : squarefreeJacobiChar D.natAbs (-1) = (D.sign : ℂ) := by
    rw [← Int.cast_one (R := ZMod D.natAbs), ← Int.cast_neg, squarefreeJacobiChar_intCast hs]
    congr 1
    rcases signed_discriminant_cases hD with ⟨_, hm, he⟩ | ⟨_, hm, he⟩
    · rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hm)), χ₄_nat_one_mod_four hm, he]
    · rw [jacobiSym.at_neg_one (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hm)), χ₄_nat_three_mod_four hm, he]
  rw [neg_eq_neg_one_mul, map_mul, hsg]
  congr 1
  conv_lhs => arg 2; rw [Nat.prod_primeFactors_pow_factorization hN]
  push_cast
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [map_pow, signedJacobi_prime hD hs (Nat.prime_of_mem_primeFactors hp)]

end AbcLFunctions
