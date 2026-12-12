import AbcLFunctions.ModularResidualAttachment
import AbcLFunctions.ModularEigenformDescent

namespace AbcLFunctions

open Filter HeckeRing.GL2 UpperHalfPlane

/-- The three coefficient fields of FLT normalized eigenforms used for descent. -/
structure GammaZeroNormalizedData (N : ℕ) where
  form : CuspForm (CongruenceSubgroup.Gamma0 N) 2
  qCoeff_one : (qExpansion 1 form).coeff 1 = 1
  qCoeff_mul_of_coprime : ∀ m n : ℕ, m.Coprime n →
    (qExpansion 1 form).coeff (m * n) =
      (qExpansion 1 form).coeff m * (qExpansion 1 form).coeff n
  qCoeff_prime_pow_of_not_dvd : ∀ p r : ℕ, p.Prime → ¬ p ∣ N →
    (qExpansion 1 form).coeff (p ^ (r + 2)) =
      (qExpansion 1 form).coeff p * (qExpansion 1 form).coeff (p ^ (r + 1)) -
        p * (qExpansion 1 form).coeff (p ^ r)

/-- At fixed ambient level, residual Γ₀ eigenforms in arbitrarily large
characteristics give a single characteristic-zero newform at a divisor level
matching every specified prime outside the ambient level. -/
theorem exists_newform_of_residual_gammaZero_coefficients {N : ℕ} [NeZero N]
    (a : ℕ → ℤ) (S : Set ℕ) (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ N)
    (h : ∃ᶠ ℓ : ℕ in atTop, ∃ d : GammaZeroNormalizedData N, ℓ.Prime ∧
      ∃ I : Ideal (integralClosure ℤ ℂ), I ≠ ⊤ ∧
        (ℓ : integralClosure ℤ ℂ) ∈ I ∧
        ∀ p ∈ S, p < ℓ →
          ResidualCoefficientEq I ((qExpansion 1 d.form).coeff p) (a p)) :
    ∃ M : ℕ, ∃ (_ : NeZero M) (_ : M ∣ N) (g : Newform M 2),
      g.χ = 1 ∧ ∀ p ∈ S,
        (qExpansion 1 g.toCuspForm).coeff p = (a p : ℂ) := by
  have hdiv : ∃ᶠ ℓ : ℕ in atTop, ∃ M ∈ N.divisors, ∃ (_ : NeZero M) (g : Newform M 2),
      g.χ = 1 ∧ ℓ.Prime ∧ ∃ I : Ideal (integralClosure ℤ ℂ), I ≠ ⊤ ∧
        (ℓ : integralClosure ℤ ℂ) ∈ I ∧ ∀ p ∈ S, p < ℓ →
          ResidualCoefficientEq I ((qExpansion 1 g.toCuspForm).coeff p) (a p) := by
    apply h.mono
    rintro ℓ ⟨d, hℓ, I, hI, hℓI, hcoeff⟩
    obtain ⟨M, hM, hd, g, hχ, hg⟩ :=
      exists_newform_of_gammaZero_coefficient_relations d.form d.qCoeff_one
        d.qCoeff_mul_of_coprime d.qCoeff_prime_pow_of_not_dvd
    refine ⟨M, Nat.mem_divisors.mpr ⟨hd, NeZero.ne N⟩, hM, g, hχ, hℓ, I, hI, hℓI, ?_⟩
    intro p hp hpl
    rw [hg p (hS p hp).1 (hS p hp).2]
    exact hcoeff p hp hpl
  obtain ⟨M, hM, hm⟩ := N.divisors.frequently_exists.mp hdiv
  have hd := (Nat.mem_divisors.mp hM).1
  let hM₀ : NeZero M := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne N) hd⟩
  obtain ⟨g, hχ, hg⟩ := @exists_newform_of_residual_coefficients M hM₀ a S
    (hm.mono (fun _ ⟨_, hg⟩ => hg))
  exact ⟨M, inferInstance, hd, g, hχ, hg⟩

end AbcLFunctions
