import AbcLFunctions.ActualAdjointConductor

/-! Assembly of the adjoint conductor from local integral Artin exponents. -/
namespace AbcLFunctions
noncomputable section

/-- Local ramification actions computing the elliptic and symmetric-square exponents.
Both exponents refer to the same action and filtration at each prime. -/
structure CurveArtinConductors (E : RationalCurve) where
  localAction : Nat.Primes → AdjointLocalArtinAction
  elliptic_eq : ∀ p : Nat.Primes, ((curveAlgorithmicConductor E).factorization p : ℝ) =
    (localAction p).ellipticExponent
  adjoint_integral : ∀ p, ∃ n : ℕ, (n : ℝ) = (localAction p).adjointExponent

namespace CurveArtinConductors
variable {E : RationalCurve} (A : CurveArtinConductors E)

def exponent (p : ℕ) : ℕ :=
  if hp : p.Prime then (A.adjoint_integral ⟨p,hp⟩).choose else 0

theorem exponent_eq (p : Nat.Primes) : (A.exponent p : ℝ) = (A.localAction p).adjointExponent := by
  rw [exponent, dite_eq_left p.property]
  exact (A.adjoint_integral p).choose_spec

theorem exponent_le (p : ℕ) : A.exponent p ≤ 2*(curveAlgorithmicConductor E).factorization p := by
  by_cases hp : p.Prime
  · let v : Nat.Primes := ⟨p,hp⟩
    have h := (A.localAction v).adjointExponent_le
    rw [← A.exponent_eq v, ← A.elliptic_eq v] at h
    exact_mod_cast h
  · simp [exponent,hp]

def exponents : ℕ →₀ ℕ :=
  Finsupp.onFinset (curveAlgorithmicConductor E).primeFactors A.exponent fun p hp => by
    exact Finsupp.mem_support_iff.mpr (fun (h : (curveAlgorithmicConductor E).factorization p = 0) => hp (by have hb := A.exponent_le p; rw [h,mul_zero] at hb; exact Nat.eq_zero_of_le_zero hb))

/-- The product of the prime powers in the integral adjoint Artin conductor. -/
def conductor : ℕ := A.exponents.prod (· ^ ·)

theorem conductor_ne_zero : A.conductor ≠ 0 := by
  unfold conductor Finsupp.prod
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime : p.Prime := by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hp) (by change A.exponent p = 0; simp [exponent,h])
  exact pow_ne_zero _ hprime.ne_zero

theorem conductor_factorization : A.conductor.factorization = A.exponents :=
  Nat.factorization_prod_pow_eq_self (fun p hp => by
    by_contra h
    exact (Finsupp.mem_support_iff.mp hp) (by change A.exponent p = 0; simp [exponent,h]))

theorem conductor_dvd_square : A.conductor ∣ curveAlgorithmicConductor E ^ 2 :=
  actual_adjointConductor_dvd_square E A.conductor_ne_zero A.localAction A.elliptic_eq
    (fun p => by rw [A.conductor_factorization]; exact A.exponent_eq p)

theorem conductor_le_square : A.conductor ≤ curveAlgorithmicConductor E ^ 2 :=
  Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)) _) A.conductor_dvd_square

end CurveArtinConductors
end
end AbcLFunctions
