import AbcLFunctions.FreyResidueLower
import AbcLFunctions.ModularAdditivePrimes
import AbcLFunctions.AdjointReflectionSign
import AbcLFunctions.WatkinsActualFourthRoots

/-! Theorem 1.3 with conductor estimates confined to the nonintegral-j Frey family. -/
namespace AbcLFunctions
open Set
noncomputable section

/-- Local data for the adjoint reflection, before its sign is recovered. -/
structure AdjointReflectionInput (I : CurveInvariants) (E : RationalCurve)
    (identity : ℕ → AdjointRamifiedFactors I E → ℂ → Prop) where
  artin : CurveArtinConductors E
  ramified : AdjointRamifiedFactors I E
  epsilon : ℂ
  reflection : identity artin.conductor ramified epsilon

abbrev FreyAdjointReflection (F : TateLevelFrickeForms) (t : AbcTriple) :=
  AdjointReflectionInput F.bsdInvariants (freyCurve t)
    (AdjointFiniteMultiplierIdentity (F := F) (E := freyCurve t) (F.paperReflectionClasses (freyCurve t)))

def FreyAdjointReflection.symmetricSquare {F : TateLevelFrickeForms} {t : AbcTriple}
    (A : FreyAdjointReflection F t) : CurveSymmetricSquareInput F F.paperSectors (freyCurve t) := by
  let hQ := Nat.pos_of_ne_zero A.artin.conductor_ne_zero
  let h := adjointOverlapReflection_of_finiteMultiplier (F := F) F.paperSectors
    (F.paperReflectionClasses (freyCurve t)) hQ A.ramified A.epsilon A.reflection
  exact ⟨A.artin,A.ramified,A.epsilon,h.norm_eq_one hQ,h⟩

/-- The fourth power uses the known five unramified roots. Its analytic
conductor is compared with the local Artin exponents of the same action. -/
structure FourthPowerAtConductor (analyticInput : ℕ → Type) (action : Nat.Primes → AdjointLocalArtinAction) where
  conductor : ℕ
  analytic : analyticInput conductor
  two_ne_zero : ∀ p, letI := (action p).coefficientField
    (2 : (action p).coefficients) ≠ 0
  quartic_exponent : ∀ p : Nat.Primes, (conductor.factorization p : ℝ) =
    (action p).symmetricPowerExponent 4

abbrev FreyFourthPowerInput {F : TateLevelFrickeForms} {t : AbcTriple} (A : FreyAdjointReflection F t) :=
  FourthPowerAtConductor (CurveWatkinsRightInput A.symmetricSquare) A.artin.localAction

def FreyFourthPowerInput.fourthPowerData {F : TateLevelFrickeForms} {t : AbcTriple}
    {A : FreyAdjointReflection F t} (H : FreyFourthPowerInput A) (hQ : 142 ≤ A.artin.conductor) :
    WatkinsFourthPowerData A.artin.conductor A.symmetricSquare.adjointData.L :=
  CurveFourthPowerInput.fourthPowerData (A := A.artin)
    ⟨H.analytic.toEulerInputs,H.conductor,H.analytic.toEulerInputs_conductor,H.two_ne_zero,H.quartic_exponent⟩ hQ

private theorem frey_incompleteAdjoint_lower (F : TateLevelFrickeForms)
    (A : ∀ t : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}, FreyAdjointReflection F t.val)
    (H₄ : ∀ t, 142 ≤ (A t).artin.conductor → FreyFourthPowerInput (A t)) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple, ¬ IsIntegral ℤ (freyJ t) →
      c * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t) := by
  let T := {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}
  let N (t : T) := curveAlgorithmicConductor (freyCurve t.val)
  let Q (t : T) := (A t).artin.conductor
  let V (t : T) := ((A t).symmetricSquare.continuation 1).re
  let L (t : T) : AdjointLData (Q t : ℝ) (V t) := (A t).symmetricSquare.adjointData
  let R : SymmetricSquareLocalData N (fun t => F.incompleteAdjointResidue (freyCurve t.val)) :=
    { adjConductor := Q, adjValue := V, inverseRoots := fun t => (L t).root
      adjConductor_le := fun t => (A t).artin.conductor_le_square
      adjValue_pos := fun t => (L t).value_pos
      watkinsBound := by
        obtain ⟨c,hc,h⟩ := adjoint_log_lower_of_functionalEquation
        refine ⟨c,hc,fun t ht => h (by exact_mod_cast ht) (L t).value_pos ⟨L t,?_⟩⟩
        intro x hx
        exact (L t).watkins_product_nonzero (by exact_mod_cast ht) hx
          (((H₄ t ht).fourthPowerData ht).nonzero_on_interval (L t).entire (by exact_mod_cast ht) hx)
      local_degree := fun t p hp => (L t).local_degree p (Nat.prime_of_mem_primeFactors hp)
      local_unit := fun t p hp => (L t).local_root_norm p (Nat.prime_of_mem_primeFactors hp)
      residue_eq := fun t => F.incompleteAdjointResidue_eq _ (L t)
        (fun _ _ hp => (A t).symmetricSquare.adjointData_root hp) }
  obtain ⟨c,hc,h⟩ := small_adjoint_uniform_lower
  have hsmall : ∃ b : ℝ, 0 < b ∧ ∀ t, R.adjConductor t < 142 → b ≤ R.adjValue t := by
    refine ⟨c,hc,fun t ht => h ?_ ?_ (L t)⟩
    · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (A t).artin.conductor_ne_zero
    · exact_mod_cast (show Q t < 142 from ht).le
  intro δ hδ
  obtain ⟨b,hb,hbound⟩ := R.uniform_lower_of_small_bound hsmall (fun t => Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) δ hδ
  exact ⟨b,hb,fun t ht => hbound ⟨t,ht⟩⟩

local instance (E : RationalCurve) : NeZero (curveAlgorithmicConductor E) :=
  ⟨curveAlgorithmicConductor_ne_zero E⟩

/-- Li–Liu–Zhai Theorem 1.3 from modularity at nonadditive primes and symmetric
power data only on the nonintegral-j Frey family. -/
theorem theorem1_3_of_frey_symmetric_powers
    (hMod : ∀ E : RationalCurve, ∃ f : HeckeRing.GL2.Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ∀ p, p.Prime → ¬ p^2 ∣ curveAlgorithmicConductor E →
        (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ)) :
    let F := TateLevelFrickeForms.ofNewformsAtPrimes (newformsAtAllPrimesOfNonadditive hMod)
    ∀ A : ∀ t : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}, FreyAdjointReflection F t.val,
      (∀ t, 142 ≤ (A t).artin.conductor → FreyFourthPowerInput (A t)) →
      F.Hypothesis11 → Hypothesis12 F.paperDoubleDirichlet → AbcConjecture := by
  intro F A H₄
  exact theorem1_3_of_incompleteAdjoint_lower F (frey_incompleteAdjoint_lower F A H₄)

end
end AbcLFunctions
