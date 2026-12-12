import AbcLFunctions.AdjointConductorUpper
import AbcLFunctions.FreyConductorPadic

/-! Compare the two conductor exponents using a common local ramification action. -/

namespace AbcLFunctions

/-- A two-dimensional action and its common finite Artin-conductor sum. -/
structure AdjointLocalArtinAction where
  coefficients : Type
  coefficientField : Field coefficients
  group : Type
  groupInstance : Group group
  index : Type
  action : letI := coefficientField
    letI := groupInstance
    group →* Matrix (Fin 2) (Fin 2) coefficients
  layers : Finset index
  ramification : letI := groupInstance
    index → Subgroup group
  weight : index → ℝ
  weight_nonneg : ∀ i ∈ layers, 0 ≤ weight i

noncomputable def AdjointLocalArtinAction.ellipticExponent (A : AdjointLocalArtinAction) : ℝ :=
  letI := A.coefficientField
  letI := A.groupInstance
  weightedArtinDefect (binaryRepresentation A.action) A.layers A.ramification A.weight

noncomputable def AdjointLocalArtinAction.adjointExponent (A : AdjointLocalArtinAction) : ℝ :=
  letI := A.coefficientField
  letI := A.groupInstance
  weightedArtinDefect (binarySymmetricSquareRepresentation A.action) A.layers A.ramification A.weight

theorem AdjointLocalArtinAction.adjointExponent_le (A : AdjointLocalArtinAction) :
    A.adjointExponent ≤ 2 * A.ellipticExponent :=
  letI := A.coefficientField
  letI := A.groupInstance
  binarySymmetricSquare_weightedArtinDefect_le A.action A.layers A.ramification A.weight A.weight_nonneg

/-- When the two conductors are computed from the same local actions, the
verified fixed-space comparison gives divisibility by the squared elliptic conductor. -/
theorem actual_adjointConductor_dvd_square (E : RationalCurve) {Q : ℕ} (hQ : Q ≠ 0)
    (A : Nat.Primes → AdjointLocalArtinAction)
    (hN : ∀ p : Nat.Primes, ((curveAlgorithmicConductor E).factorization p : ℝ) = (A p).ellipticExponent)
    (hAdj : ∀ p : Nat.Primes, (Q.factorization p : ℝ) = (A p).adjointExponent) :
    Q ∣ (curveAlgorithmicConductor E) ^ 2 := by
  apply adjointConductor_dvd_square_of_local_exponents (curveAlgorithmicConductor_ne_zero E) hQ
  intro p hp
  let v : Nat.Primes := ⟨p, hp⟩
  have h := (A v).adjointExponent_le
  rw [← hAdj v, ← hN v] at h
  exact_mod_cast h

/-- The Frey conductor upper bound from the common local Artin formulas. -/
theorem frey_adjointConductor_le_square (t : AbcTriple) {Q : ℕ} (hQ : Q ≠ 0)
    (A : Nat.Primes → AdjointLocalArtinAction)
    (hN : ∀ p : Nat.Primes, ((curveAlgorithmicConductor (freyCurve t)).factorization p : ℝ) =
      (A p).ellipticExponent)
    (hAdj : ∀ p : Nat.Primes, (Q.factorization p : ℝ) = (A p).adjointExponent) :
    Q ≤ (curveAlgorithmicConductor (freyCurve t)) ^ 2 :=
  Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) _)
    (actual_adjointConductor_dvd_square (freyCurve t) hQ A hN hAdj)

end AbcLFunctions
