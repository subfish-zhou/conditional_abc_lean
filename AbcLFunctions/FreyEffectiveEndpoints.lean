import AbcLFunctions.FreyChandeeBoundary
import AbcLFunctions.FreyChandeeConductor
import AbcLFunctions.SturmResidue

namespace AbcLFunctions
noncomputable section

/-- The lower estimate needed from Watkins on the unbounded, nonintegral-j Frey family. -/
def TateLevelFrickeForms.EventualFreyResidueLower (F : TateLevelFrickeForms) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (B : ℕ) (c : ℝ), 0 < c ∧ ∀ t : AbcTriple,
    ¬ IsIntegral ℤ (freyJ t) → B < curveAlgorithmicConductor (freyCurve t) →
    c*(curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t)

/-- Bounded levels and the unique integral-j triple extend the eventual estimate to every Frey curve. -/
theorem TateLevelFrickeForms.frey_residue_lower_of_eventual (F : TateLevelFrickeForms)
    (h : F.EventualFreyResidueLower) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c*(curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t) := by
  intro δ hδ
  obtain ⟨B,c,hc,hl⟩ := h δ hδ
  let n := curveAlgorithmicConductor (freyCurve smallestAbcTriple)
  obtain ⟨b,hb,hsmall⟩ := F.residue_lower_bounded_by_sturm (max B n)
  refine ⟨min b c,lt_min hb hc,fun t => ?_⟩
  let N := curveAlgorithmicConductor (freyCurve t)
  change min b c*(N:ℝ)^(-δ) ≤ _
  by_cases hN : N ≤ max B n
  · have h₁ : 1 ≤ (N:ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero (freyCurve t))
    apply (mul_le_of_le_one_right (lt_min hb hc).le
      (Real.rpow_le_one_of_one_le_of_nonpos h₁ (neg_nonpos.mpr hδ.le))).trans
    exact (min_le_left ..).trans (hsmall _ hN)
  · have hN' := lt_of_not_ge hN
    have hnon : ¬IsIntegral ℤ (freyJ t) := by
      intro hi
      have he : N = n := congrArg (fun t => curveAlgorithmicConductor (freyCurve t)) ((freyJ_integral_iff t).mp hi)
      have hcontra : max B n < n := hN'.trans_eq he
      exact (not_lt_of_ge (le_max_right B n)) hcontra
    exact (mul_le_mul_of_nonneg_right (min_le_right b c) (by positivity)).trans
      (hl t hnon ((le_max_left B n).trans_lt hN'))

/-- The non-GRH arithmetic endpoint of §4.2 with a lower bound only beyond a conductor threshold. -/
theorem TateLevelFrickeForms.paper_eleven_fourths_of_eventual_residue (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) (hBSD : F.Hypothesis11) (h : F.EventualFreyResidueLower) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
      (t.c : ℝ) ≤ C*(t.rad : ℝ)^(11/4+ε) :=
  F.paper_eleven_fourths_of_large_sieve HB hBSD (F.frey_residue_lower_of_eventual h)

/-- The critical exponent 1/2, using the actual conductor of each quadratic twist. -/
theorem TateLevelFrickeForms.paper_frey_half_of_twist_conductor_subpower (F : TateLevelFrickeForms)
    (hL : F.FreyTwistConductorSubpower) : FreyLindelofBound F.paperDoubleDirichlet (1/2) :=
  F.paper_frey_half_of_chandee (F.frey_chandee_of_conductor_subpower hL)

/-- The second arithmetic endpoint of §4.2 with the twist-conductor bound and the eventual residue estimate. -/
theorem TateLevelFrickeForms.paper_two_of_eventual_residue (F : TateLevelFrickeForms)
    (hL : F.FreyTwistConductorSubpower) (hBSD : F.Hypothesis11) (h : F.EventualFreyResidueLower) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
      (t.c : ℝ) ≤ C*(t.rad : ℝ)^(2+ε) :=
  F.paper_two_of_chandee (F.frey_chandee_of_conductor_subpower hL) hBSD (F.frey_residue_lower_of_eventual h)

end
end AbcLFunctions
