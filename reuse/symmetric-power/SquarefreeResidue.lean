import Mathlib
import AbcLFunctions.FourthPowerValue
import AbcLFunctions.KodairaTwistResidue
import AbcLFunctions.SquarefreeTwistResidue
import AbcLFunctions.FreySemistableResidue
import AbcLFunctions.FreyFourthPowerReduction
import AbcLFunctions.ModularNewformAttachment
import ImportNativeSlice

#import_native_fourth

namespace AbcLFunctions.TateLevelFrickeForms
noncomputable section

/-- An independently supplied modularity proof can be used by the residue argument. -/
theorem residue_lower_squarefree_of_modularity (F : TateLevelFrickeForms)
    (M : ConductorLevelModularity) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, Squarefree (curveAlgorithmicConductor E) →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  obtain ⟨K,hK,H⟩ := PaperLibPinned.squarefreeNewform_fourth_data
  apply F.residue_lower_of_fourth_logDeriv {E | Squarefree (curveAlgorithmicConductor E)} hK _ hδ
  intro E hE
  let _ : E.val.IsElliptic := E.property
  obtain ⟨hN,f,hχ,hq⟩ := M E.val
  let _ : NeZero (curveAlgorithmicConductor E) := hN
  let P := F.bsdInvariants.dirichletInputs
  obtain ⟨R,G,hd,hn,hgood,hprod,hlog⟩ := H _ hE f hχ (P.alpha E) (P.beta E)
    (fun p hp hc => ⟨(P.satake_trace E p hp hc).trans (hq p).symm,P.satake_product E p hp hc⟩)
  refine ⟨R,G,hd,hn,?_,hprod,hlog⟩
  intro p hc z
  have hc' : (p:ℕ).Coprime (2*F.bsdInvariants.conductor E) := hc
  simpa only [symmetricSquareEulerFactor,actualFourthPowerRoots,ite_eq_left hc',P] using
    hgood p hc ((p:ℂ)^(-z))

private theorem publishedModularity : ConductorLevelModularity :=
  fun E _ => PaperLibPinned.WeierstrassCurve.isModular_at_conductor E

/-- The full range of exponents on the unbounded family of squarefree conductors. -/
theorem residue_lower_squarefree (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, Squarefree (curveAlgorithmicConductor E) →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E :=
  F.residue_lower_squarefree_of_modularity publishedModularity hδ

#check residue_lower_squarefree
#print axioms residue_lower_squarefree

/-- The same estimate includes the nonsquarefree levels that acquire
a squarefree conductor after the simultaneous I₀* twist. -/
theorem residue_lower_squarefree_iStarZeroTwist (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      Squarefree (curveAlgorithmicConductor (twistAt E (iStarZeroTwist E : ℤ))) →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E :=
  F.residue_lower_of_iStarZeroTwist_family {G | Squarefree (curveAlgorithmicConductor G)}
    (fun _ hη => F.residue_lower_squarefree hη) hδ

#check residue_lower_squarefree_iStarZeroTwist
#print axioms residue_lower_squarefree_iStarZeroTwist

/-- Uniformity under all twists, with the modularity input supplied separately. -/
theorem residue_lower_with_squarefree_conductor_twist_of_modularity (F : TateLevelFrickeForms)
    (M : ConductorLevelModularity) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      (∃ d : ℤ, d ≠ 0 ∧ Squarefree d.natAbs ∧
        Squarefree (curveAlgorithmicConductor (twistAt E d))) →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  obtain ⟨c,hc,H⟩ := F.residue_lower_of_squarefree_twist
    (fun _ hη => F.residue_lower_squarefree_of_modularity M hη) hδ
  exact ⟨c,hc,fun E ⟨d,hd,hs,hG⟩ => H E d hd hs hG⟩

/-- Lemma 3.3 on all curves with a squarefree-conductor quadratic twist. -/
theorem residue_lower_with_squarefree_conductor_twist (F : TateLevelFrickeForms) {δ : ℝ}
    (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      (∃ d : ℤ, d ≠ 0 ∧ Squarefree d.natAbs ∧ Squarefree (curveAlgorithmicConductor (twistAt E d))) →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E :=
  F.residue_lower_with_squarefree_conductor_twist_of_modularity publishedModularity hδ

#check residue_lower_with_squarefree_conductor_twist
#print axioms residue_lower_with_squarefree_conductor_twist

/-- Lemma 3.3 for all Frey triples whose primitive product is divisible by
sixteen. The constants work uniformly as the odd part of the level varies. -/
theorem residue_lower_frey_of_sixteen_dvd_of_modularity (F : TateLevelFrickeForms)
    (M : ConductorLevelModularity) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple, 16 ∣ t.a*t.b*t.c →
      c*(curveAlgorithmicConductor (freyCurve t):ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t) := by
  obtain ⟨c,hc,H⟩ := F.residue_lower_with_squarefree_conductor_twist_of_modularity M hδ
  refine ⟨c,hc,fun t ht => ?_⟩
  obtain ⟨d,hs,hN⟩ := frey_exists_squarefree_conductor_sign t ht
  apply H (freyCurve t) ⟨d,?_,?_,hN⟩
  · rcases hs with rfl | rfl <;> decide
  · rcases hs with rfl | rfl <;> change Squarefree (1:ℕ) <;> simp

theorem residue_lower_frey_of_sixteen_dvd (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple, 16 ∣ t.a*t.b*t.c →
      c*(curveAlgorithmicConductor (freyCurve t):ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t) :=
  F.residue_lower_frey_of_sixteen_dvd_of_modularity publishedModularity hδ

/-- Theorem 1.3 from the paper's two hypotheses at a given modular
attachment, using the fourth-power triples. -/
private theorem abc_of_forms_and_modularity (F : TateLevelFrickeForms) (M : ConductorLevelModularity)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  apply theorem1_3_of_fourthPower_residues F _ hBSD hLin
  intro δ hδ
  obtain ⟨c,hc,H⟩ := F.residue_lower_frey_of_sixteen_dvd_of_modularity M hδ
  exact ⟨c,hc,fun t => H t.fourthPower t.sixteen_dvd_fourthPower⟩

theorem theorem1_3_via_squarefree_twists (F : TateLevelFrickeForms)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture :=
  abc_of_forms_and_modularity F publishedModularity hBSD hLin

/-- The interface for an independent proof of exact conductor-level modularity. -/
theorem theorem1_3_of_exact_modularity (M : ConductorLevelModularity) :
    let F := ofConductorLevelModularity M
    F.Hypothesis11 → Hypothesis12 F.paperDoubleDirichlet → AbcConjecture :=
  abc_of_forms_and_modularity _ M

/-- The concrete attachment obtained by applying the existing project conversion
to PaperLib's published theorem. -/
def squarefreeArgumentForms : TateLevelFrickeForms := ofConductorLevelModularity publishedModularity

/-- The two stated paper hypotheses for the concrete elliptic family imply abc. -/
theorem paper_theorem1_3_from_hypotheses (hBSD : squarefreeArgumentForms.Hypothesis11)
    (hLin : Hypothesis12 squarefreeArgumentForms.paperDoubleDirichlet) : AbcConjecture :=
  theorem1_3_of_exact_modularity publishedModularity hBSD hLin

#check residue_lower_frey_of_sixteen_dvd
#print axioms residue_lower_frey_of_sixteen_dvd
#check theorem1_3_via_squarefree_twists
#print axioms theorem1_3_via_squarefree_twists
#check residue_lower_with_squarefree_conductor_twist_of_modularity
#print axioms residue_lower_with_squarefree_conductor_twist_of_modularity
#check theorem1_3_of_exact_modularity
#print axioms theorem1_3_of_exact_modularity
#check paper_theorem1_3_from_hypotheses
#print axioms paper_theorem1_3_from_hypotheses
end
end AbcLFunctions.TateLevelFrickeForms
