import AbcLFunctions.ResidueFormula

/-! The classwise input for (3.7) at the actual finite local-class modulus. -/

open Classical Filter
open scoped BigOperators Topology

namespace AbcLFunctions

/-- The modulus of the local unit square-class group in §2.2. -/
def residueClassModulus (I : CurveInvariants) (E : RationalCurve) : ℕ :=
  8 * ∏ p ∈ (I.conductor E).primeFactors.erase 2, p

theorem residueClassModulus_pos (I : CurveInvariants) (E : RationalCurve) :
    0 < residueClassModulus I E := by
  unfold residueClassModulus
  exact Nat.mul_pos (by decide)
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos)

instance residueClassModulus_neZero (I : CurveInvariants) (E : RationalCurve) :
    NeZero (residueClassModulus I E) := ⟨(residueClassModulus_pos I E).ne'⟩

theorem four_dvd_residueClassModulus (I : CurveInvariants) (E : RationalCurve) :
    4 ∣ residueClassModulus I E := by
  unfold residueClassModulus
  exact dvd_mul_of_dvd_left (by decide : 4 ∣ 8) _

abbrev CurveResidueClasses (I : CurveInvariants) (E : RationalCurve) :=
  ModUnitSquareClass (residueClassModulus I E)

noncomputable instance curveResidueClasses_fintype (I : CurveInvariants) (E : RationalCurve) :
    Fintype (CurveResidueClasses I E) := by
  letI : Finite (CurveResidueClasses I E) :=
    Finite.of_surjective (modUnitClass (residueClassModulus I E))
      (QuotientGroup.mk'_surjective (modUnitSquares (residueClassModulus I E)))
  exact Fintype.ofFinite _

abbrev CurveResidueSector (I : CurveInvariants) (E : RationalCurve) :=
  Bool × CurveResidueClasses I E

/-- The conductor used in the coprime-twist root-number formula. At the two integer units
the curve F in §3.2 is E or its twist by −1. -/
def residueTwistConductor (I : CurveInvariants) (E : RationalCurve) (s : ℤˣ) : ℕ :=
  if s = 1 then I.conductor E else I.conductor (quadraticTwist E (-1 : ℤ) (by norm_num))

/-- The classwise equations needed for the residue calculation. The conductor, bad-prime
set, class group, sign pairing and modulo-four character are fixed by the curve and modulus. -/
structure CentralResidueClassData {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (ρ : ℂ) where
  sector : CurveResidueSector I E → ℂ → ℂ → ℂ
  dirichletAxis : ℂ → ℂ
  reflectionFactor : CurveResidueSector I E → ℂ → ℂ
  baseRootNumber : ℤˣ → ℝ
  localCharacter : CurveResidueClasses I E → ℕ → ℝ
  sector_average : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ),
    D.Z E (1 / 2) w = (∑ z : CurveResidueSector I E, sector z (1 / 2) w) / 2
  dirichletAxis_continuous : ContinuousAt dirichletAxis (1 / 2 : ℂ)
  reflectionFactor_continuous : ∀ z, ContinuousAt (reflectionFactor z) (1 / 2 : ℂ)
  dirichletAxis_center : dirichletAxis (1 / 2) = ρ
  rootNumber_formula : ∀ z, reflectionFactor z (1 / 2) =
    (rootNumberByClass ((2 * I.conductor E).primeFactors)
      (integerUnitSquareClass (residueClassModulus I E))
      (modFourSquareClassChar (four_dvd_residueClassModulus I E)) baseRootNumber
      (residueTwistConductor I E) localCharacter z : ℂ)
  sector_cleared : ∀ z, ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧
    ∀ p, LocalFactors.polarFactor p ≠ 0 →
      H p = LocalFactors.polarFactor p * sector z p.1 p.2
  sector_reflection : ∀ z p, 0 < p.1.re → p.1.re < 1 → LocalFactors.polarFactor p ≠ 0 →
    sector z p.1 p.2 =
      reflectionFactor z p.1 * sector z (LocalFactors.reflectA p).1 (LocalFactors.reflectA p).2
  dirichletAxis_residue : ∀ z s, ‖2 * s - 1‖ < (1 / 2 : ℝ) → s ≠ 1 / 2 →
    Tendsto (fun w : ℂ => (w - 1) * sector z s w) (𝓝[≠] (1 : ℂ))
      (𝓝 (dirichletAxis s / (Fintype.card (CurveResidueClasses I E) : ℂ)))

set_option maxHeartbeats 400000 in
/-- The central residue follows by the explicit sign/class average. The sector average need
only agree with Z on a punctured neighborhood of the residue point. -/
theorem CentralResidueClassData.tendsto {I : CurveInvariants} {D : DoubleDirichlet I}
    {E : RationalCurve} {ρ : ℂ} (C : CentralResidueClassData D E ρ) :
    Tendsto (fun w : ℂ => (w - 1) * D.Z E (1 / 2) w) (𝓝[≠] (1 : ℂ)) (𝓝 ρ) := by
  obtain ⟨sector, A, B, epsilon, chi, hAvg, hA, hB, hρ, hRoot, hCleared, hReflect, hAxis⟩ := C
  have h := @central_residue_signClass_average_on_strip (CurveResidueClasses I E)
    inferInstance (curveResidueClasses_fintype I E)
    ((2 * I.conductor E).primeFactors)
    (integerUnitSquareClass (residueClassModulus I E))
    (modFourSquareClassChar (four_dvd_residueClassModulus I E))
    (modFourSquareClassChar_negOne (four_dvd_residueClassModulus I E))
    epsilon (residueTwistConductor I E) chi sector A B hA hB hRoot
    hCleared hReflect hAxis
  rw [hρ] at h
  refine h.congr' ?_
  filter_upwards [hAvg] with w hw
  rw [hw]

end AbcLFunctions
