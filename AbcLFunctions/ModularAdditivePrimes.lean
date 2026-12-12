import AbcLFunctions.ModularNewformAttachment
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Vanishing

/-! A Tate conductor divisible by the square of a prime forces the local
coefficient to vanish on both the elliptic-curve and the newform side. -/

namespace AbcLFunctions

open HeckeRing.GL2 UpperHalfPlane WeierstrassCurve

local instance (E : RationalCurve) : NeZero (curveAlgorithmicConductor E) :=
  ⟨curveAlgorithmicConductor_ne_zero E⟩

/-- The Euler polynomial is one at primes whose Tate conductor exponent is at least two. -/
theorem rationalLFunction_prime_eq_zero_of_sq_dvd (E : RationalCurve) {p : ℕ} (hp : p.Prime)
    (hsq : p ^ 2 ∣ curveAlgorithmicConductor E) : E.val.LFunction p = 0 := by
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
  let _ : E.val.IsElliptic := E.property
  have htwo := (hp.pow_dvd_iff_le_factorization (curveAlgorithmicConductor_ne_zero E)).mp hsq
  rw [curveAlgorithmicConductor_factorization E hp, ← rationalPlace_algorithmicOggExponent_eq E v] at htwo
  have hadd := (two_le_algorithmicOggExponent_iff _).mp htwo
  rw [rationalLFunction_prime]
  unfold rationalPlacePolynomial localPolynomial
  rw [ite_eq_right (fun h => hadd.badReduction.ne h.goodReduction),
    ite_eq_right (fun h => hadd.additiveReduction.ne h.toHasMultiplicativeReduction.multiplicativeReduction),
    ite_eq_right (fun h => hadd.additiveReduction.ne h.multiplicativeReduction)]
  simp [Polynomial.coeff_one]

/-- At a square divisor of the level, a trivial-character newform has zero prime coefficient. -/
theorem newform_primeCoefficient_zero_of_sq_dvd {M : ℕ} [NeZero M]
    (f : Newform M 2) (hχ : f.χ = 1) {p : ℕ} (hp : p.Prime) (hsq : p ^ 2 ∣ M) :
    (qExpansion 1 f.toCuspForm).coeff p = 0 := by
  have hd := Nat.div_dvd_of_dvd ((dvd_pow_self p two_ne_zero).trans hsq)
  have hfactor : f.dirichletLift.FactorsThrough (M / p) := by
    refine ⟨hd, 1, ?_⟩
    simp [Newform.dirichletLift_def, hχ]
    ext u
    simp
  exact f.qExpansion_coeff_prime_eq_zero_of_sq_dvd hp hsq hfactor

/-- Every trivial-character newform at the Tate level already matches at additive primes. -/
theorem additivePrimeCoefficientMatching (E : RationalCurve)
    (f : Newform (curveAlgorithmicConductor E) 2) (hχ : f.χ = 1) {p : ℕ} (hp : p.Prime)
    (hsq : p ^ 2 ∣ curveAlgorithmicConductor E) :
    (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ) := by
  rw [newform_primeCoefficient_zero_of_sq_dvd f hχ hp hsq,
    rationalLFunction_prime_eq_zero_of_sq_dvd E hp hsq, Int.cast_zero]

/-- Complete a newform's prime coefficient matching using its good and multiplicative primes. -/
theorem allPrimeCoefficientMatching (E : RationalCurve)
    (f : Newform (curveAlgorithmicConductor E) 2) (hχ : f.χ = 1)
    (h : ∀ p, p.Prime → ¬ p ^ 2 ∣ curveAlgorithmicConductor E →
      (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ)) :
    ∀ p, p.Prime → (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ) := by
  intro p hp
  by_cases hsq : p ^ 2 ∣ curveAlgorithmicConductor E
  · exact additivePrimeCoefficientMatching E f hχ hp hsq
  · exact h p hp hsq

/-- Supply the all-prime interface from the newform and the remaining nonadditive comparisons. -/
theorem newformsAtAllPrimesOfNonadditive
    (hMod : ∀ E : RationalCurve, ∃ f : Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ∀ p, p.Prime → ¬ p ^ 2 ∣ curveAlgorithmicConductor E →
        (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ)) :
    ∀ E : RationalCurve, ∃ f : Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ∀ p, p.Prime →
        (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ) := by
  intro E
  obtain ⟨f, hχ, hp⟩ := hMod E
  exact ⟨f, hχ, allPrimeCoefficientMatching E f hχ hp⟩

end AbcLFunctions
