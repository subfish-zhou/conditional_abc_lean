import AbcLFunctions.FreyIntegralJ
import AbcLFunctions.GeometricMain
import AbcLFunctions.SectorFirstReflection
import AbcLFunctions.SectorRepresentatives
import AbcLFunctions.SectorConductorRatio
import AbcLFunctions.AdjointAxisAssembly
import AbcLFunctions.AdjointSmallLower
import AbcLFunctions.AdjointPositivity

/-! Theorem 1.3 with the actual residue and the bounded-conductor estimate assembled. -/

namespace AbcLFunctions
open Set
noncomputable section

theorem TateLevelFrickeForms.conductor_dvd_twice (F : TateLevelFrickeForms) (E : RationalCurve) :
    curveAlgorithmicConductor E ∣ 2 * F.bsdInvariants.conductor E :=
  dvd_mul_left _ _

/-- The first reflection on the continuations of the actual sign and square-class projections. -/
structure ActualSectorReflection {I : CurveInvariants} (S : ActualSectorContinuations I) where
  factor : ∀ E, CurveResidueSector I E → ℂ → ℂ
  continuous : ∀ E C, ContinuousAt (factor E C) (1/2 : ℂ)
  baseRootNumber : RationalCurve → ℤˣ → ℝ
  localCharacter : ∀ E, CurveResidueClasses I E → ℕ → ℝ
  center : ∀ E C, factor E C (1/2) =
    (rootNumberByClass ((2 * I.conductor E).primeFactors)
      (integerUnitSquareClass (residueClassModulus I E))
      (modFourSquareClassChar (four_dvd_residueClassModulus I E)) (baseRootNumber E)
      (residueTwistConductor I E) (localCharacter E) C : ℂ)
  equation : ∀ E C (z : ℂ × ℂ), 0 < z.1.re → z.1.re < 1 → LocalFactors.polarFactor z ≠ 0 →
    S.sector E C z.1 z.2 = factor E C z.1 * S.sector E C (LocalFactors.reflectA z).1 (LocalFactors.reflectA z).2

/-- The coprime-twist root-number formula, expressed on the actual signed indices. -/
structure LocalTwistClassData {I : CurveInvariants} (F : RationalFrickeForms I) where
  baseRootNumber : RationalCurve → ℤˣ → ℝ
  character : ∀ E, CurveResidueClasses I E → ℕ → ℝ
  rootNumber : ∀ E (i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j}),
    -F.eigenvalue (twistAt E i.val.1) =
      (rootNumberByClass ((2 * I.conductor E).primeFactors)
        (integerUnitSquareClass (residueClassModulus I E))
        (modFourSquareClassChar (four_dvd_residueClassModulus I E)) (baseRootNumber E)
        (residueTwistConductor I E) (character E) (ellipticColumnSector E i) : ℂ)

def LocalTwistClassData.reflection {I : CurveInvariants} {F : RationalFrickeForms I} (T : LocalTwistClassData F)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E)
    (ratio : ∀ E (i j : {a : ℤ × ℕ // SeriesIndex (I.conductor E) a}),
      ellipticColumnSector E i = ellipticColumnSector E j →
      I.conductor (twistAt E i.val.1) * j.val.1.natAbs^2 =
        I.conductor (twistAt E j.val.1) * i.val.1.natAbs^2)
    (S : ActualSectorContinuations I) : ActualSectorReflection S := by
  let r := @sectorRepresentative I
  have levels (E : RationalCurve) (C : CurveResidueSector I E) :=
    exists_sector_conductor_level E C (fun i j hi hj => ratio E i j (hi.trans hj.symm))
  let Q (E : RationalCurve) (C : CurveResidueSector I E) := (levels E C).choose
  let ε (E : RationalCurve) (C : CurveResidueSector I E) := -F.eigenvalue (twistAt E (r E C).val.1)
  refine { factor := fun E C => rationalIncompleteReflectionFactor I E (r E C).val.1 (Q E C) (ε E C)
           continuous := fun E C => rationalIncompleteReflectionFactor_continuousAt_center _ _ _ _ _
             (levels E C).choose_spec.1.ne' finiteFieldHasseBound
           baseRootNumber := T.baseRootNumber
           localCharacter := T.character
           center := ?_
           equation := ?_ }
  · intro E C
    rw [rationalIncompleteReflectionFactor_center _ _ _ _ _ finiteFieldHasseBound]
    exact (T.rootNumber E (r E C)).trans (by rw [show ellipticColumnSector E (r E C) = C from sectorRepresentative_sector E C])
  · intro E C
    apply S.reflectA F hdiv finiteFieldHasseBound
    intro i hi
    have eqc := hi.trans (sectorRepresentative_sector E C).symm
    refine ⟨(levels E C).choose_spec.2 i hi, neg_injective ?_, rationalOmittedPolynomialProduct_twistAt_eq_of_sector_eq E eqc⟩
    rw [T.rootNumber E i, T.rootNumber E (r E C), eqc]

def TateLevelFrickeForms.bsdFrickeForms (F : TateLevelFrickeForms) : RationalFrickeForms F.bsdInvariants :=
  F.toRationalFrickeForms _ _ _

/-- Given the modular forms, the actual sector continuations and first reflection,
and normalized adjoint functions, the remaining quantitative adjoint inputs are
an upper conductor bound and a real zero-free interval for large Frey conductors. -/
theorem theorem1_3_of_analytic_data_away_from_integral_j
    (F : TateLevelFrickeForms) (S : ActualSectorContinuations F.bsdInvariants)
    (classes : LocalTwistClassData F.bsdFrickeForms)
    (Q : RationalCurve → ℕ) (V : RationalCurve → ℝ)
    (A : ∀ E, AdjointLData (Q E : ℝ) (V E))
    (roots : ∀ E p, p.Prime → p.Coprime (2 * F.bsdInvariants.conductor E) →
      (A E).root p = [1, F.bsdInvariants.dirichletInputs.alpha E p ^ 2, F.bsdInvariants.dirichletInputs.beta E p ^ 2])
    (conductor_le : ∀ t, Q (freyCurve t) ≤ (curveAlgorithmicConductor (freyCurve t)) ^ 2)
    (zeroFree : ∀ t, ¬ IsIntegral ℤ (freyJ t) → 142 ≤ Q (freyCurve t) → ∀ x ∈ Ico (watkinsPoint (Q (freyCurve t) : ℝ)) 1,
      (riemannZeta (x : ℂ) * (A (freyCurve t)).L (x : ℂ)).re ≠ 0)
    (hBSD : F.Hypothesis11) (hLindelof : Hypothesis12 (S.doubleDirichlet F.conductor_dvd_twice)) : AbcConjecture := by
  let T := classes.reflection curveAlgorithmicConductor_dvd_leastIntegralDiscriminant
    (fun E _ _ he => twistAt_algorithmicConductor_mul_sq_eq_of_sector_eq E (F.conductor_dvd_twice E) he) S
  let I := F.bsdInvariants
  let D := S.doubleDirichlet F.conductor_dvd_twice
  let ρ (E : RationalCurve) := adjointCentralResidue (I.conductor E) (A E)
  have hρ (E : RationalCurve) : CentralResidueClassData D E (ρ E : ℂ) := by
    have hB := (S.right E).choose_spec
    exact CentralResidueClassData.ofAdjointSectors D E (F.conductor_dvd_twice E) (S.sector E)
      (fun C => ⟨S.cleared E C, S.entire E C, S.cleared_eq E C⟩) hB (A E) (roots E)
      (T.factor E) (T.continuous E) (T.baseRootNumber E) (T.localCharacter E) (T.center E) (T.equation E)
  let M : FirstMomentInputs D := FirstMomentInputs.ofFrickeForms (F.toRationalFrickeForms _ _ _)
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant ρ hρ (S.centralFiniteOrder F.conductor_dvd_twice)
  let R : SymmetricSquareLocalData (fun t => I.conductor (freyCurve t)) (fun t => ρ (freyCurve t)) :=
    { adjConductor := fun t => Q (freyCurve t)
      adjValue := fun t => V (freyCurve t)
      inverseRoots := fun t => (A (freyCurve t)).root
      adjConductor_le := conductor_le
      adjValue_pos := fun t => (A (freyCurve t)).value_pos
      watkinsBound := by
        obtain ⟨c,hc,h⟩ := adjoint_log_lower_of_functionalEquation
        apply frey_log_lower_of_nonintegral_j (fun t => Q (freyCurve t)) (fun t => V (freyCurve t))
          (fun t => (A (freyCurve t)).value_pos) hc
        exact fun t hi ht => h (by exact_mod_cast ht) (A (freyCurve t)).value_pos
          ⟨A (freyCurve t), zeroFree t hi ht⟩
      local_degree := fun t p hp => (A (freyCurve t)).local_degree p (Nat.prime_of_mem_primeFactors hp)
      local_unit := fun t p hp => (A (freyCurve t)).local_root_norm p (Nat.prime_of_mem_primeFactors hp)
      residue_eq := fun _ => rfl }
  have hsmall : ∃ c : ℝ, 0 < c ∧ ∀ t, R.adjConductor t < 142 → c ≤ R.adjValue t := by
    obtain ⟨c,hc,h⟩ := small_adjoint_uniform_lower
    refine ⟨c,hc, fun t ht => ?_⟩
    let E := freyCurve t
    have hv : (A E).L 1 ≠ 0 := by
      rw [(A E).centralValue]
      exact Complex.ofReal_ne_zero.mpr (A E).value_pos.ne'
    have hQ := adjoint_conductor_ne_zero (A E).entire (A E).functionalEquation hv
    have hn : Q E ≠ 0 := fun he => hQ (by rw [he]; simp)
    exact h (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
      (by exact_mod_cast (show Q E < 142 from ht).le) (A E)
  have ht := theorem3_1_for_family_with_loss_of_residue_lower M freyCurve
    (R.uniform_lower_of_small_bound hsmall (fun t => I.conductor_pos (freyCurve t))) hLindelof
  exact (freyArithmetic I).theorem_4_1 (F.freyEstimates _ _ _).toArithmetic
      (freyTwistBounds_of_smallTwists (F.bsdInvariants_hypothesis11 hBSD) 0 ht)

/-- The original all-Frey interval formulation. -/
theorem theorem1_3_of_analytic_data
    (F : TateLevelFrickeForms) (S : ActualSectorContinuations F.bsdInvariants)
    (classes : LocalTwistClassData F.bsdFrickeForms)
    (Q : RationalCurve → ℕ) (V : RationalCurve → ℝ)
    (A : ∀ E, AdjointLData (Q E : ℝ) (V E))
    (roots : ∀ E p, p.Prime → p.Coprime (2 * F.bsdInvariants.conductor E) →
      (A E).root p = [1, F.bsdInvariants.dirichletInputs.alpha E p ^ 2, F.bsdInvariants.dirichletInputs.beta E p ^ 2])
    (conductor_le : ∀ t, Q (freyCurve t) ≤ (curveAlgorithmicConductor (freyCurve t)) ^ 2)
    (zeroFree : ∀ t, 142 ≤ Q (freyCurve t) → ∀ x ∈ Ico (watkinsPoint (Q (freyCurve t) : ℝ)) 1,
      (riemannZeta (x : ℂ) * (A (freyCurve t)).L (x : ℂ)).re ≠ 0)
    (hBSD : F.Hypothesis11) (hLindelof : Hypothesis12 (S.doubleDirichlet F.conductor_dvd_twice)) : AbcConjecture :=
  theorem1_3_of_analytic_data_away_from_integral_j F S classes Q V A roots conductor_le
    (fun t _ => zeroFree t) hBSD hLindelof

end
end AbcLFunctions
