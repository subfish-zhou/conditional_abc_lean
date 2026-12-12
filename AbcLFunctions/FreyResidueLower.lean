import AbcLFunctions.IncompleteAdjointResidue
import AbcLFunctions.IncompleteAdjointPositivity

/-! The Frey-family endpoint of the first moment argument. -/
namespace AbcLFunctions
open Set
noncomputable section

theorem TateLevelFrickeForms.incompleteAdjointResidue_pos (F : TateLevelFrickeForms) (E : RationalCurve) :
    0 < F.incompleteAdjointResidue E := by
  apply mul_pos
  · exact incompleteAdjoint_one_pos F.paperDoubleDirichlet E (F.conductor_dvd_twice E)
      (F.incompleteAdjoint E) (F.incompleteAdjoint_analytic E) (fun _ hs => F.incompleteAdjoint_hasProd E hs)
  · apply Finset.prod_pos
    intro p hp
    have h : 1 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

/-- With the modular forms fixed, the only estimate needed beyond 1.1 and 1.2
is the subpower lower bound on the explicit incomplete adjoint residue for c > 2. -/
theorem theorem1_3_of_incompleteAdjoint_lower (F : TateLevelFrickeForms)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple, ¬ IsIntegral ℤ (freyJ t) →
      c * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t))
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  let I := F.bsdInvariants
  let D := F.paperDoubleDirichlet
  let M : FirstMomentInputs D := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  apply (freyArithmetic I).theorem_4_1 (F.freyEstimates _ _ _).toArithmetic
  apply freyTwistBounds_of_smallTwists (F.bsdInvariants_hypothesis11 hBSD) 0
  apply theorem3_1_for_family_with_loss_of_residue_lower M freyCurve _ hLin
  intro δ hδ
  obtain ⟨c,hc,h⟩ := lower δ hδ
  let v := F.incompleteAdjointResidue (freyCurve smallestAbcTriple)
  have hv : 0 < v := F.incompleteAdjointResidue_pos _
  refine ⟨min c v, lt_min hc hv, fun t => ?_⟩
  change min c v * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t)
  by_cases hi : IsIntegral ℤ (freyJ t)
  · obtain rfl := (freyJ_integral_iff t).mp hi
    have hN : 1 ≤ (curveAlgorithmicConductor (freyCurve smallestAbcTriple) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero _)
    exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hv))
      (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hδ.le))).trans (min_le_right c v)
  · exact (mul_le_mul_of_nonneg_right (min_le_left c v) (by positivity)).trans (h t hi)

end
end AbcLFunctions
