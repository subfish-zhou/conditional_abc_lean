import AbcLFunctions.ModularNewformAttachment
import AbcLFunctions.AdjointFiniteMultiplier
import AbcLFunctions.FourthPowerCoordinates
import AbcLFunctions.AuxiliaryRootNumber
import AbcLFunctions.FrickeTwistTheorem
import AbcLFunctions.WatkinsFourthPower
import AbcLFunctions.WatkinsZeroFree
import AbcLFunctions.CoprimeTwistRootNumber
import AbcLFunctions.CharacterFamilyClassData
import AbcLFunctions.SectorCharacterAssembly

/-! Theorem 1.3 for the continuation built from the two actual character reflections. -/

namespace AbcLFunctions
open DirichletSide Set
noncomputable section

/-- Use the arithmetic conductor, the omitted Euler factors and the coprime-twist
root number formula to identify the first reflection for all auxiliary characters. -/
def LocalTwistClassData.ellipticClassData {F : TateLevelFrickeForms}
    (T : LocalTwistClassData F.bsdFrickeForms) (E : RationalCurve) :
    EllipticReflectionClassData F.bsdFrickeForms E := by
  let I := F.bsdInvariants
  let L (ξ : ProjectionChar (CurveResidueClasses I E)) (C : CurveResidueClasses I E) :=
    exists_characterAuxiliaryTwist_conductor_level (I := I) E (F.conductor_dvd_twice E) (squareClassDirichletCharacter ξ) C
  refine { representative := fun ξ C => characterAuxiliaryTwistRepresentative (I := I) E (squareClassDirichletCharacter ξ) C
           conductor := fun ξ C => (L ξ C).choose
           conductor_pos := fun ξ C => (L ξ C).choose_spec.1
           identification := ?_ }
  intro ξ r
  have h := (L ξ (curveColumnClass (I := I) (E := E) r)).choose_spec.2 r.val r.property rfl
  let χ := squareClassDirichletCharacter ξ
  have hκ : Squarefree (characterTwistParameter χ).natAbs := by
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have hm := auxiliaryTwist_residueClassModulus_dvd F E hκ (characterTwistParameter_abs_dvd_two_conductor (I := I) E χ)
  exact ⟨h.1, T.characterAuxiliary_eigenvalue E χ hm r.property, h.2⟩

/-- Signed sector continuations determined by the actual row and column Dirichlet series. -/
def LocalTwistClassData.sectorContinuations {F : TateLevelFrickeForms}
    (T : LocalTwistClassData F.bsdFrickeForms) : ActualSectorContinuations F.bsdInvariants := by
  let h (E : RationalCurve) := exists_curveCharacterContinuation_of_classData (I := F.bsdInvariants) F.bsdFrickeForms
    finiteFieldHasseBound curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E
    (F.conductor_dvd_twice E) (T.ellipticClassData (F := F) E)
  exact actualSectorsOfCharacterContinuation F.conductor_dvd_twice (fun E => (h E).choose)
    (fun E => (h E).choose_spec.1) (fun E => (h E).choose_spec.2.1) (fun E => (h E).choose_spec.2.2)

/-- Li–Liu–Zhai (1.2), constructed from the curve and the actual modular forms.
Its values away from the polar divisors are unique by analytic continuation. -/
def LocalTwistClassData.doubleDirichlet {F : TateLevelFrickeForms}
    (T : LocalTwistClassData F.bsdFrickeForms) : DoubleDirichlet F.bsdInvariants :=
  (T.sectorContinuations (F := F)).doubleDirichlet F.conductor_dvd_twice

/-- Theorem 1.3 after construction of the two-variable continuation, class reflections,
central residue, and its uniform conductor lower bounds. -/
theorem theorem1_3_of_modular_and_adjoint_data
    (F : TateLevelFrickeForms) (hTwist : CoprimeNormalizedFrickeTwist F)
    (Q : RationalCurve → ℕ) (V : RationalCurve → ℝ)
    (A : ∀ E, AdjointLData (Q E : ℝ) (V E))
    (roots : ∀ E p, p.Prime → p.Coprime (2 * F.bsdInvariants.conductor E) →
      (A E).root p = [1, F.bsdInvariants.dirichletInputs.alpha E p ^ 2, F.bsdInvariants.dirichletInputs.beta E p ^ 2])
    (conductor_le : ∀ t, Q (freyCurve t) ≤ (curveAlgorithmicConductor (freyCurve t)) ^ 2)
    (zeroFree : ∀ t, 142 ≤ Q (freyCurve t) → ∀ x ∈ Ico (watkinsPoint (Q (freyCurve t) : ℝ)) 1,
      (A (freyCurve t)).L (x : ℂ) ≠ 0)
    (hBSD : F.Hypothesis11)
    (hLindelof : Hypothesis12 (LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F hTwist).doubleDirichlet) :
    AbcConjecture := by
  let T := LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F hTwist
  exact theorem1_3_of_analytic_data F (T.sectorContinuations (F := F)) T Q V A roots conductor_le
    (fun t ht x hx => (A (freyCurve t)).watkins_product_nonzero (by exact_mod_cast ht) hx (zeroFree t ht x hx))
    hBSD hLindelof

/-- Signed sector continuations of the curve's two-variable Dirichlet series. -/
def TateLevelFrickeForms.paperSectors (F : TateLevelFrickeForms) : ActualSectorContinuations F.bsdInvariants :=
  (LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist).sectorContinuations

/-- The actual continued double series, after computing the coprime twist root numbers. -/
def TateLevelFrickeForms.paperDoubleDirichlet (F : TateLevelFrickeForms) : DoubleDirichlet F.bsdInvariants :=
  F.paperSectors.doubleDirichlet F.conductor_dvd_twice

/-- The Frey triple with integral j-invariant uses the proven positivity at one. -/
theorem theorem1_3_of_modularity_adjoint_and_frey_interval
    (F : TateLevelFrickeForms)
    (Q : RationalCurve → ℕ) (V : RationalCurve → ℝ)
    (A : ∀ E, AdjointLData (Q E : ℝ) (V E))
    (roots : ∀ E p, p.Prime → p.Coprime (2 * F.bsdInvariants.conductor E) →
      (A E).root p = [1, F.bsdInvariants.dirichletInputs.alpha E p ^ 2, F.bsdInvariants.dirichletInputs.beta E p ^ 2])
    (conductor_le : ∀ t, Q (freyCurve t) ≤ (curveAlgorithmicConductor (freyCurve t)) ^ 2)
    (zeroFree : ∀ t, ¬ IsIntegral ℤ (freyJ t) → 142 ≤ Q (freyCurve t) →
      ∀ x ∈ Ico (watkinsPoint (Q (freyCurve t) : ℝ)) 1, (A (freyCurve t)).L (x : ℂ) ≠ 0)
    (hBSD : F.Hypothesis11) (hLindelof : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  let T := LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist
  exact theorem1_3_of_analytic_data_away_from_integral_j F (T.sectorContinuations (F := F)) T Q V A
    roots conductor_le (fun t hi hQ x hx => (A (freyCurve t)).watkins_product_nonzero
      (by exact_mod_cast hQ) hx (zeroFree t hi hQ x hx)) hBSD hLindelof

/-- The auxiliary fourth-power completion and Euler sign suffice for the Frey zero-free
interval. No twist signs, zero multisets, or zero-free intervals are supplied. -/
theorem theorem1_3_of_modularity_adjoint_and_fourth_power
    (F : TateLevelFrickeForms)
    (Q : RationalCurve → ℕ) (V : RationalCurve → ℝ)
    (A : ∀ E, AdjointLData (Q E : ℝ) (V E))
    (roots : ∀ E p, p.Prime → p.Coprime (2 * F.bsdInvariants.conductor E) →
      (A E).root p = [1, F.bsdInvariants.dirichletInputs.alpha E p ^ 2, F.bsdInvariants.dirichletInputs.beta E p ^ 2])
    (conductor_le : ∀ t, Q (freyCurve t) ≤ (curveAlgorithmicConductor (freyCurve t)) ^ 2)
    (fourthPower : ∀ t, ¬ IsIntegral ℤ (freyJ t) → 142 ≤ Q (freyCurve t) →
      WatkinsFourthPowerData (Q (freyCurve t)) (A (freyCurve t)).L)
    (hBSD : F.Hypothesis11) (hLindelof : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture :=
  theorem1_3_of_modularity_adjoint_and_frey_interval F Q V A roots conductor_le
    (fun t hi hQ _ hx => (fourthPower t hi hQ).nonzero_on_interval (A (freyCurve t)).entire
      (by exact_mod_cast hQ) hx) hBSD hLindelof

/-- Local Artin formulas for the two conductors and the Euler and completion
data of the fourth power on a Frey curve. -/
structure CurveFourthPowerInput {Q : ℕ} {V : ℝ} (D : AdjointLData (Q : ℝ) V)
    (ramification : Nat.Primes → AdjointLocalArtinAction) where
  analytic : WatkinsFourthPowerEulerInputs D
  conductor : ℕ
  conductor_eq : analytic.conductor = (conductor : ℝ)
  two_ne_zero : ∀ p, letI := (ramification p).coefficientField
    (2 : (ramification p).coefficients) ≠ 0
  quartic_exponent : ∀ p : Nat.Primes, (conductor.factorization p : ℝ) = (ramification p).symmetricPowerExponent 4

def CurveFourthPowerInput.fourthPowerData {E : RationalCurve} {A : CurveArtinConductors E}
    {V : ℝ} {D : AdjointLData (A.conductor : ℝ) V} (H : CurveFourthPowerInput D A.localAction)
    (hQ : 142 ≤ A.conductor) : WatkinsFourthPowerData A.conductor D.L :=
  (H.analytic.ofAdjointArtinConductors A.conductor_ne_zero H.conductor_eq A.localAction H.two_ne_zero
    (fun p => by rw [A.conductor_factorization]; exact A.exponent_eq p)
    H.quartic_exponent).toFourthPowerData (by exact_mod_cast hQ)

local instance (E : RationalCurve) : NeZero (curveAlgorithmicConductor E) :=
  ⟨curveAlgorithmicConductor_ne_zero E⟩

/-- The paper's implication using conductor-level modularity at primes, the
local Artin and Euler data and scalar adjoint reflection, and the non-CM
symmetric-fourth-power completion. -/
theorem theorem1_3_of_newforms_and_overlap_reflection
    (hMod : ∀ E : RationalCurve, ∃ f : HeckeRing.GL2.Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ∀ p, p.Prime → (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ)) :
    let F := TateLevelFrickeForms.ofNewformsAtPrimes hMod
    ∀ A : ∀ E, CurveSymmetricSquareInput F F.paperSectors E,
      (∀ t, ¬ IsIntegral ℤ (freyJ t) → 142 ≤ (A (freyCurve t)).artin.conductor →
        CurveFourthPowerInput (A (freyCurve t)).adjointData (A (freyCurve t)).artin.localAction) →
      F.Hypothesis11 → Hypothesis12 F.paperDoubleDirichlet → AbcConjecture := by
  intro F A H₄ hBSD hLindelof
  exact theorem1_3_of_modularity_adjoint_and_fourth_power F
    (fun E => (A E).artin.conductor) (fun E => ((A E).continuation 1).re) (fun E => (A E).adjointData)
    (fun E _ _ hp => (A E).adjointData_root hp) (fun t => (A (freyCurve t)).artin.conductor_le_square)
    (fun t hi hQ => CurveFourthPowerInput.fourthPowerData (A := (A (freyCurve t)).artin) (H₄ t hi hQ) hQ) hBSD hLindelof

/-- The arithmetic matrix reflection on the residue axis at the Tate conductor. -/
def TateLevelFrickeForms.paperReflectionClasses (F : TateLevelFrickeForms) (E : RationalCurve) :
    EllipticReflectionClassData F.bsdFrickeForms E :=
  (LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist).ellipticClassData E

/-- The omitted local factors and the finite matrix comparison in the normalized adjoint variable. -/
abbrev CurveAdjointMultiplierInput (F : TateLevelFrickeForms) (E : RationalCurve) :=
  SymmetricSquareReflectionData F.bsdInvariants E (AdjointFiniteMultiplierIdentity
    (F := F) (F.paperReflectionClasses E))

def CurveAdjointMultiplierInput.symmetricSquare {F : TateLevelFrickeForms} {E : RationalCurve}
    (A : CurveAdjointMultiplierInput F E) : CurveSymmetricSquareInput F F.paperSectors E where
  artin := A.artin
  ramified := A.ramified
  epsilon := A.epsilon
  epsilon_norm := A.epsilon_norm
  reflection := adjointOverlapReflection_of_finiteMultiplier (F := F) F.paperSectors (F.paperReflectionClasses E)
    (Nat.pos_of_ne_zero A.artin.conductor_ne_zero) A.ramified A.epsilon A.reflection

/-- Theorem 1.3 from conductor-level modularity, the local comparison for the
finite residue matrix and the fourth-power data for the large nonintegral-j Frey curves. -/
theorem theorem1_3_of_newforms_and_symmetric_powers
    (hMod : ∀ E : RationalCurve, ∃ f : HeckeRing.GL2.Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ∀ p, p.Prime → (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ)) :
    let F := TateLevelFrickeForms.ofNewformsAtPrimes hMod
    ∀ A : ∀ E, CurveAdjointMultiplierInput F E,
      (∀ t, ¬ IsIntegral ℤ (freyJ t) → 142 ≤ (A (freyCurve t)).artin.conductor →
        CurveFourthPowerInput (A (freyCurve t)).symmetricSquare.adjointData (A (freyCurve t)).artin.localAction) →
      F.Hypothesis11 → Hypothesis12 F.paperDoubleDirichlet → AbcConjecture := by
  intro F A H₄ hBSD hLindelof
  exact theorem1_3_of_newforms_and_overlap_reflection hMod (fun E => (A E).symmetricSquare) H₄ hBSD hLindelof

end
end AbcLFunctions
