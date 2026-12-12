import AbcLFunctions.ModularAdditivePrimes
import AbcLFunctions.FreyConductorExact
import AbcLFunctions.OddConductorBounds
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner

/-! Recover the level of a candidate newform from its prime and prime-square
coefficients at good and multiplicative primes, and detect additive primes. -/

namespace AbcLFunctions

open HeckeRing.GL2 UpperHalfPlane WeierstrassCurve

variable {M p : ℕ} [NeZero M]

/-- The two Fourier coefficients used to compare the local Euler polynomials. -/
def PrimeSquareCoefficientsMatch (E : RationalCurve) (f : Newform M 2) (p : ℕ) : Prop :=
  (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ) ∧
    (qExpansion 1 f.toCuspForm).coeff (p ^ 2) = (E.val.LFunction (p ^ 2) : ℂ)

/-- The quadratic term of the Euler polynomial detects divisibility of the level. -/
theorem newform_prime_dvd_level_iff (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (hp : p.Prime) (h : PrimeSquareCoefficientsMatch E f p) :
    p ∣ M ↔ p ∣ curveAlgorithmicConductor E := by
  have hf := newform_primePower_recurrence f hχ hp 0
  simp only [zero_add, pow_zero, pow_one, f.isNorm, mul_one, h.1, h.2,
    rationalLFunction_prime_square E hp, Int.cast_sub, Int.cast_pow, Int.cast_ite,
    Int.cast_zero, Int.cast_natCast, ← sq] at hf
  have hc := sub_right_inj.mp hf
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hm : p ∣ M <;> by_cases he : p ∣ curveAlgorithmicConductor E <;>
    simp_all

/-- Even at an unknown level, matching the first two coefficients at every
prime implies equality of the complete Fourier and elliptic expansions. -/
theorem newform_coeff_eq_of_prime_square_matching (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (h : ∀ p, p.Prime → PrimeSquareCoefficientsMatch E f p) :
    ∀ n, (qExpansion 1 f.toCuspForm).coeff n = (E.val.LFunction n : ℂ) :=
  newform_coeff_eq_of_prime_support E f hχ (fun p hp => (h p hp).1)
    (fun p hp => newform_prime_dvd_level_iff E f hχ hp (h p hp))

/-- At conductor exponent one the elliptic Euler polynomial is either
`1 - X` or `1 + X`. In particular its linear coefficient is nonzero. -/
theorem rationalLFunction_prime_ne_zero_of_factorization_one (E : RationalCurve)
    (hp : p.Prime) (he : (curveAlgorithmicConductor E).factorization p = 1) :
    E.val.LFunction p ≠ 0 := by
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
  let _ : E.val.IsElliptic := E.property
  rw [curveAlgorithmicConductor_factorization E hp, ← rationalPlace_algorithmicOggExponent_eq E v] at he
  have hm := (algorithmicOggExponent_eq_one_iff _).mp he
  rw [rationalLFunction_prime]
  unfold rationalPlacePolynomial localPolynomial
  rw [ite_eq_right (fun h => hm.badReduction.ne h.goodReduction)]
  split_ifs <;> simp_all [Polynomial.coeff_one]

/-- Knowing the first two coefficients determines whether the local exponent
is at least two. At an exactly dividing prime the Atkin–Lehner eigenvalue
forces a nonzero Fourier coefficient. -/
theorem newform_prime_sq_dvd_level_iff (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (hp : p.Prime) (h : PrimeSquareCoefficientsMatch E f p) :
    p ^ 2 ∣ M ↔ p ^ 2 ∣ curveAlgorithmicConductor E := by
  have hdiv := newform_prime_dvd_level_iff E f hχ hp h
  have hN := curveAlgorithmicConductor_ne_zero E
  constructor
  · intro hm
    by_contra he
    have hd := hdiv.mp ((dvd_pow_self p two_ne_zero).trans hm)
    have hpos := hp.factorization_pos_of_dvd hN hd
    rw [hp.pow_dvd_iff_le_factorization hN] at he
    have hne := rationalLFunction_prime_ne_zero_of_factorization_one E hp (by omega)
    have hzero := newform_primeCoefficient_zero_of_sq_dvd f hχ hp hm
    rw [h.1, Int.cast_eq_zero] at hzero
    exact hne hzero
  · intro he
    by_contra hm
    have hd := hdiv.mpr ((dvd_pow_self p two_ne_zero).trans he)
    have hex := TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hd hm
    have hcomp : f.χ = (1 : (ZMod (M / p))ˣ →* ℂˣ).comp
        (ZMod.unitsMap (Nat.div_dvd_of_dvd hex.dvd)) := by rw [hχ]; rfl
    have hne := f.qExpansion_coeff_prime_ne_zero_of_isExactDivisor hp hex hcomp
    apply hne
    rw [h.1, rationalLFunction_prime_eq_zero_of_sq_dvd E hp he, Int.cast_zero]

/-- The truncated level exponents agree at every matched prime. This separates
good, multiplicative and additive reduction at the candidate level. -/
theorem newform_level_factorization_min_two (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (hp : p.Prime) (h : PrimeSquareCoefficientsMatch E f p) :
    min (M.factorization p) 2 = min ((curveAlgorithmicConductor E).factorization p) 2 := by
  have hM := NeZero.ne M
  have hN := curveAlgorithmicConductor_ne_zero E
  have h₁ := newform_prime_dvd_level_iff E f hχ hp h
  have h₂ := newform_prime_sq_dvd_level_iff E f hχ hp h
  rw [hp.dvd_iff_one_le_factorization hM, hp.dvd_iff_one_le_factorization hN] at h₁
  rw [hp.pow_dvd_iff_le_factorization hM, hp.pow_dvd_iff_le_factorization hN] at h₂
  omega

/-- Outside additive reduction, the level exponent is completely determined. -/
theorem newform_level_factorization_eq_of_le_one (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (hp : p.Prime) (h : PrimeSquareCoefficientsMatch E f p)
    (he : (curveAlgorithmicConductor E).factorization p ≤ 1) :
    M.factorization p = (curveAlgorithmicConductor E).factorization p := by
  have ht := newform_level_factorization_min_two E f hχ hp h
  omega

/-- For the untwisted Frey curve the level at every odd prime is exactly the
exponent of its Tate conductor, including the prime three. -/
theorem newform_frey_level_factorization_odd (t : AbcTriple) (f : Newform M 2)
    (hχ : f.χ = 1) (hp : p.Prime) (hp₂ : p ≠ 2) (h : PrimeSquareCoefficientsMatch (freyCurve t) f p) :
    M.factorization p = if p ∣ t.a * t.b * t.c then 1 else 0 := by
  have he := freyCurve_algorithmicConductor_factorization_odd t hp hp₂
  exact (newform_level_factorization_eq_of_le_one _ f hχ hp h (by rw [he]; split <;> decide)).trans he

/-- With squarefree elliptic conductor the coefficients at primes and their
squares determine the full level, without a bound on the candidate level. -/
theorem newform_level_eq_of_squarefree_conductor (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (h : ∀ p, p.Prime → PrimeSquareCoefficientsMatch E f p)
    (hs : Squarefree (curveAlgorithmicConductor E)) : M = curveAlgorithmicConductor E := by
  apply Nat.factorization_inj (NeZero.ne M) (curveAlgorithmicConductor_ne_zero E)
  ext p
  by_cases hp : p.Prime
  · exact newform_level_factorization_eq_of_le_one E f hχ hp (h p hp)
      ((Nat.squarefree_iff_factorization_le_one (curveAlgorithmicConductor_ne_zero E)).mp hs p)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

omit [NeZero M] in
/-- The squarefree, discriminant-supported level used for a semistable integral
model in the FLT project equals the norm of its algorithmic conductor. -/
theorem semistableModel_level_eq_algorithmicConductor (W : WeierstrassCurve ℤ)
    [(W.baseChange ℚ).IsElliptic] (hs : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ W.Δ → ¬ (p : ℤ) ∣ W.c₄)
    (hM : Squarefree M) (hDiv : ∀ p : ℕ, p.Prime → (p ∣ M ↔ (p : ℤ) ∣ W.Δ)) :
    M = Ideal.absNorm ((W.baseChange ℚ).algorithmicConductor ℤ) := by
  have hc : IsCoprime W.Δ W.c₄ := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    change W.Δ.natAbs.Coprime W.c₄.natAbs
    exact Nat.coprime_of_dvd fun p hp hΔ hc₄ => hs p hp (Int.natCast_dvd.mpr hΔ) (Int.natCast_dvd.mpr hc₄)
  have hmin := isGlobalMinimal_baseChange_of_isCoprime (K := ℚ) W hc
  let E : RationalCurve := ⟨W.baseChange ℚ, inferInstance⟩
  change M = curveAlgorithmicConductor E
  have hN := curveAlgorithmicConductor_ne_zero E
  apply Nat.factorization_inj hM.ne_zero hN
  ext p
  by_cases hp : p.Prime
  · have hd : p ∣ M ↔ p ∣ curveAlgorithmicConductor E :=
      (hDiv p hp).trans (hmin.dvd_absNorm_algorithmicConductor_iff rfl hp).symm
    have hs₂ : ¬ p ^ 2 ∣ curveAlgorithmicConductor E := by
      intro h
      obtain ⟨hΔ, hc₄⟩ := (hmin.sq_dvd_absNorm_algorithmicConductor_iff rfl hp).mp h
      exact hs p hp hΔ hc₄
    rw [hp.dvd_iff_one_le_factorization hM.ne_zero, hp.dvd_iff_one_le_factorization hN] at hd
    rw [hp.pow_dvd_iff_le_factorization hN] at hs₂
    have hm := (Nat.squarefree_iff_factorization_le_one hM.ne_zero).mp hM p
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- A candidate of level dividing the elliptic conductor has the exact
exponent whenever the elliptic exponent is at most two. -/
theorem newform_level_factorization_eq_of_dvd_of_le_two (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (hp : p.Prime) (h : PrimeSquareCoefficientsMatch E f p)
    (hd : M ∣ curveAlgorithmicConductor E) (he : (curveAlgorithmicConductor E).factorization p ≤ 2) :
    M.factorization p = (curveAlgorithmicConductor E).factorization p := by
  have hle := (Nat.factorization_le_iff_dvd (NeZero.ne M) (curveAlgorithmicConductor_ne_zero E)).mpr hd p
  have ht := newform_level_factorization_min_two E f hχ hp h
  omega

/-- At a candidate level dividing the Tate conductor all primes above three
have the exact exponent, including additive primes. -/
theorem newform_level_factorization_eq_above_three_of_dvd (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (hp : p.Prime) (hgt : 3 < p) (h : PrimeSquareCoefficientsMatch E f p)
    (hd : M ∣ curveAlgorithmicConductor E) :
    M.factorization p = (curveAlgorithmicConductor E).factorization p :=
  newform_level_factorization_eq_of_dvd_of_le_two E f hχ hp h hd
    (curveAlgorithmicConductor_tame_le_two E hp (by omega) (by omega))

/-- For a level dividing the Tate conductor, the only missing lower bounds
are at 2 and 3 when their Tate exponents exceed two. -/
theorem newform_level_eq_of_dvd_of_wild_exponents (E : RationalCurve) (f : Newform M 2)
    (hχ : f.χ = 1) (h : ∀ p, p.Prime → PrimeSquareCoefficientsMatch E f p)
    (hd : M ∣ curveAlgorithmicConductor E)
    (hw : ∀ p ∈ ({2, 3} : Finset ℕ), p ^ 3 ∣ curveAlgorithmicConductor E →
      (curveAlgorithmicConductor E).factorization p ≤ M.factorization p) :
    M = curveAlgorithmicConductor E := by
  have hN := curveAlgorithmicConductor_ne_zero E
  apply Nat.factorization_inj (NeZero.ne M) hN
  ext p
  by_cases hp : p.Prime
  · by_cases ht : (curveAlgorithmicConductor E).factorization p ≤ 2
    · exact newform_level_factorization_eq_of_dvd_of_le_two E f hχ hp (h p hp) hd ht
    · have hs : p ∈ ({2, 3} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hlarge
        exact ht (curveAlgorithmicConductor_tame_le_two E hp hlarge.1 hlarge.2)
      exact le_antisymm ((Nat.factorization_le_iff_dvd (NeZero.ne M) hN).mpr hd p)
        (hw p hs ((hp.pow_dvd_iff_le_factorization hN).mpr (by omega)))
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Assemble the paper's exact-level, all-coefficient modularity interface from
a matching newform at a divisor level with the remaining wild lower bounds. -/
theorem conductorLevelModularity_of_dvd_of_wild_exponents
    (h : ∀ E : RationalCurve, ∃ (M : ℕ) (_ : NeZero M) (f : Newform M 2),
      f.χ = 1 ∧ (∀ p, p.Prime → PrimeSquareCoefficientsMatch E f p) ∧
      M ∣ curveAlgorithmicConductor E ∧
      ∀ p ∈ ({2, 3} : Finset ℕ), p ^ 3 ∣ curveAlgorithmicConductor E →
        (curveAlgorithmicConductor E).factorization p ≤ M.factorization p) :
    ConductorLevelModularity := by
  intro W hW
  let E : RationalCurve := ⟨W, hW⟩
  obtain ⟨M, hM, f, hχ, hm, hd, hw⟩ := h E
  have hlevel := newform_level_eq_of_dvd_of_wild_exponents E f hχ hm hd hw
  have hcoeff := newform_coeff_eq_of_prime_square_matching E f hχ hm
  subst M
  exact ⟨hM, f, hχ, hcoeff⟩

end AbcLFunctions
