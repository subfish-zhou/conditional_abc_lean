import AbcLFunctions.Curves
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.NumberTheory.LocalField.WildInertia.Basic
import TauCeti.NumberTheory.LocalField.Herbrand.AbsoluteFiltration
import Mathlib.NumberTheory.Padics.LocalField

noncomputable section

namespace AbcLFunctions
open TauCeti TauCeti.LocalFieldsRamification

/-- The actual three-division field of a Frey curve over the dyadic field,
viewed in its algebraic closure. -/
def freyThreeDivisionLocalField (t : AbcTriple) :
    FiniteGaloisIntermediateField ℚ_[2] (AlgebraicClosure ℚ_[2]) := by
  let E := (freyCurve t).val.baseChange ℚ_[2]
  haveI : (freyCurve t).val.IsElliptic := (freyCurve t).property
  let T := E.divisionField 3
  let e := IntermediateField.liftAlgEquiv T
  exact { toIntermediateField := IntermediateField.lift T
          finiteDimensional := e.toLinearEquiv.finiteDimensional
          isGalois := IsGalois.of_algEquiv e }

/-- In the standard valuation-theoretic filtration the full first ramification
group of the geometric three-division field is the restriction of wild inertia. -/
theorem freyThreeDivision_wild_image (t : AbcTriple) :
    (wildInertiaSubgroup ℚ_[2]).map
      (AlgEquiv.restrictNormalHom (freyThreeDivisionLocalField t).toIntermediateField) =
        finiteGaloisLowerRamificationGroup ℚ_[2] (freyThreeDivisionLocalField t) 1 := by
  let L := (freyThreeDivisionLocalField t).toIntermediateField
  let := finiteIntermediateFieldValuativeRel ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  let := finiteIntermediateFieldTopology ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_valuativeExtension ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  exact map_wildInertiaSubgroup_restrictNormalHom L

/-- Each element in any positive lower layer lifts to absolute wild inertia
with exactly the specified action on the three-division field. -/
theorem freyThreeDivision_positive_layer_lifts (t : AbcTriple) (j : ℤ) (hj : 1 ≤ j)
    {σ : (freyThreeDivisionLocalField t) ≃ₐ[ℚ_[2]] (freyThreeDivisionLocalField t)}
    (hσ : σ ∈ finiteGaloisLowerRamificationGroup ℚ_[2] (freyThreeDivisionLocalField t) j) :
    ∃ g ∈ wildInertiaSubgroup ℚ_[2],
      g.restrictNormal (freyThreeDivisionLocalField t).toIntermediateField = σ := by
  let L := (freyThreeDivisionLocalField t).toIntermediateField
  let := finiteIntermediateFieldValuativeRel ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  let := finiteIntermediateFieldTopology ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_valuativeExtension ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  exact exists_mem_wildInertiaSubgroup_restrictNormal_eq L
    (lowerRamificationGroup_antitone ℚ_[2] L hj hσ)

#print axioms freyThreeDivision_wild_image
#print axioms freyThreeDivision_positive_layer_lifts

/-- The standard upper-numbered parameter at integer lower depth on the actual
three-division field. -/
def freyThreeDivisionHerbrand (t : AbcTriple) (j : ℕ) : RamificationIndexDomain := by
  let L := (freyThreeDivisionLocalField t).toIntermediateField
  letI := finiteIntermediateFieldValuativeRel ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  letI := finiteIntermediateFieldTopology ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  haveI := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  haveI := finiteIntermediateField_valuativeExtension ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  exact herbrand ℚ_[2] L ⟨j, (show (-1 : ℝ) ≤ 0 by norm_num).trans (Nat.cast_nonneg j)⟩

/-- Restricting the absolute upper group at φ(j) gives exactly the actual
finite lower group at j, for every depth j. -/
theorem freyThreeDivision_upper_image (t : AbcTriple) (j : ℕ) :
    (localAbsoluteUpperRamificationGroup ℚ_[2] (freyThreeDivisionHerbrand t j)).map
      (AlgEquiv.restrictNormalHom (freyThreeDivisionLocalField t).toIntermediateField) =
      finiteGaloisLowerRamificationGroup ℚ_[2] (freyThreeDivisionLocalField t) j := by
  let L := (freyThreeDivisionLocalField t).toIntermediateField
  let := finiteIntermediateFieldValuativeRel ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  let := finiteIntermediateFieldTopology ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_valuativeExtension ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  rw [map_restrictNormalHom_localAbsoluteUpperRamificationGroup L]
  change upperRamificationGroup ℚ_[2] L (herbrand ℚ_[2] L ⟨j, _⟩) =
    lowerRamificationGroup ℚ_[2] L j
  rw [upperRamificationGroup_herbrand,lowerRamificationGroupReal_def]
  simp

/-- In upper numbering one step of the lower filtration has precisely the
Swan weight |G_(j+1)|/|G_0|. -/
theorem freyThreeDivision_herbrand_width (t : AbcTriple) (j : ℕ) :
    (freyThreeDivisionHerbrand t (j+1) : ℝ) - (freyThreeDivisionHerbrand t j : ℝ) =
      (Nat.card (finiteGaloisLowerRamificationGroup ℚ_[2] (freyThreeDivisionLocalField t)
        (j+1 : ℕ)) : ℝ) /
        Nat.card (finiteGaloisLowerRamificationGroup ℚ_[2] (freyThreeDivisionLocalField t) 0) := by
  let L := (freyThreeDivisionLocalField t).toIntermediateField
  let := finiteIntermediateFieldValuativeRel ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  let := finiteIntermediateFieldTopology ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_isNonarchimedeanLocalField ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  have := finiteIntermediateField_valuativeExtension ℚ_[2] (AlgebraicClosure ℚ_[2]) L
  change (herbrand ℚ_[2] L ⟨((j+1 : ℕ) : ℝ),_⟩ : ℝ) -
      (herbrand ℚ_[2] L ⟨(j : ℝ),_⟩ : ℝ) =
    (Nat.card (lowerRamificationGroup ℚ_[2] L (j+1 : ℕ)) : ℝ) /
      Nat.card (lowerRamificationGroup ℚ_[2] L 0)
  rw [coe_herbrand_of_mem_Icc ℚ_[2] L j (by simp) (by simp),
    coe_herbrand_of_coe_eq_natCast ℚ_[2] L j rfl]
  push_cast
  ring

#print axioms freyThreeDivision_upper_image
#print axioms freyThreeDivision_herbrand_width

end AbcLFunctions
