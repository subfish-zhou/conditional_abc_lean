import AbcLFunctions.FreyEffectiveEndpoints
import AbcLFunctions.FreyRankinEquivalence
import AbcLFunctions.RankinWideEquivalence

namespace AbcLFunctions
open RankinSelberg
noncomputable section

/-- Only the Frey subfamily of the scalar Lindelöf hypothesis enters
Theorem 1.3. The residue input is restricted to sufficiently large conductors. -/
theorem theorem1_3_of_frey_lindelof_eventual (F : TateLevelFrickeForms)
    (lower : F.EventualFreyResidueLower) (hBSD : F.Hypothesis11)
    (hL : FreyLindelofBound F.paperDoubleDirichlet 0) : AbcConjecture := by
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  have h := abc_with_frey_conductor_loss M (F.frey_residue_lower_of_eventual lower)
    (F.freyEstimates _ _ _) (F.bsdInvariants_hypothesis11 hBSD) (le_refl 0) hL
  simpa only [AbcConjecture, mul_zero, add_zero] using h

/-- The Rankin--Selberg formulation after Proposition 3.5, restricted to the
Frey curves used in the proof. -/
theorem abc_of_frey_rankin_eventual (F : TateLevelFrickeForms)
    (lower : F.EventualFreyResidueLower) (hBSD : F.Hypothesis11)
    (hR : LineBound (fun t : AbcTriple => (curveAlgorithmicConductor (freyCurve t) : ℝ))
      (fun t z => actualRankinContinuation F.paperDoubleDirichlet (freyCurve t) (1/2+z)) 0) :
    AbcConjecture := by
  have hZ := (F.frey_proposition3_5 (id : AbcTriple → AbcTriple)).mpr hR
  apply theorem1_3_of_frey_lindelof_eventual F lower hBSD
  intro δ hδ
  obtain ⟨C,A,hC,hA,h⟩ := hZ δ hδ
  refine ⟨C,hC,A,hA,fun t y => ?_⟩
  have he : (1/2:ℂ) + line y = criticalLine y := by
    apply Complex.ext <;> simp [criticalLine]
  have hcond : F.bsdInvariants.conductor (freyCurve t) = curveAlgorithmicConductor (freyCurve t) := rfl
  simpa only [id_eq, he, zero_add, hcond] using h t y

/-- Hypotheses 1.1 and 3.4 in the final sentence of §3.5, with the
remaining literature inputs explicit. -/
theorem abc_of_hypothesis11_and_34 (F : TateLevelFrickeForms)
    (lower : F.EventualFreyResidueLower) (hBSD : F.Hypothesis11)
    (hR : Hypothesis34 F.paperDoubleDirichlet) : AbcConjecture := by
  apply abc_of_frey_rankin_eventual F lower hBSD
  intro δ hδ
  obtain ⟨C,hC,A,hA,h⟩ := hR δ hδ
  refine ⟨C,A,hC,hA,fun t y => ?_⟩
  have he : (1/2:ℂ) + line y = criticalLine y := by
    apply Complex.ext <;> simp [criticalLine]
  have hcond : F.bsdInvariants.conductor (freyCurve t) = curveAlgorithmicConductor (freyCurve t) := rfl
  simpa only [he, zero_add, hcond] using h (freyCurve t) y

end
end AbcLFunctions

