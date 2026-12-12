import Mathlib
import AbcLFunctions.MartinWatkinsEuler
import ImportNativeSlice

#import_native_fricke

namespace AbcLFunctions.PaperLibBridge
open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section

private theorem exists_fricke (E : RationalCurve) :
    ∃ (g : Gamma0WeightTwo (curveAlgorithmicConductor E)) (sign : ℂ),
      (∀ n, (qExpansion 1 g).coeff n = (E.val.LFunction n : ℂ)) ∧
      let _ : NeZero (curveAlgorithmicConductor E) := ⟨curveAlgorithmicConductor_ne_zero E⟩
      (g : ℍ → ℂ) ∣[(2 : ℤ)] TauCeti.frickeGL ℝ (curveAlgorithmicConductor E) = sign • (g : ℍ → ℂ) := by
  let : E.val.IsElliptic := E.property
  obtain ⟨_, g, sign, hq, hF⟩ := PaperLibPinned.nativeFrickeAtConductor E.val
  exact ⟨g, sign, hq, hF⟩

def forms : TateLevelFrickeForms := by
  choose g sign hq hF using exists_fricke
  exact ⟨g, sign, hq, hF⟩

theorem paper_theorem3_1 (hW : WatkinsLowerAboveThree forms)
    (hLin : Hypothesis12 forms.paperDoubleDirichlet) :
    HasUniformTwistBounds curveAlgorithmicConductor
      (fun E d => forms.bsdInvariants.centralValue (twistAt E d)) :=
  theorem3_1_of_watkins_above_three forms hW hLin

theorem paper_theorem1_3 (hW : WatkinsLowerAboveThree forms) (hBSD : forms.Hypothesis11)
    (hLin : Hypothesis12 forms.paperDoubleDirichlet) : AbcConjecture :=
  theorem1_3_of_watkins_above_three forms hW hBSD hLin

#check paper_theorem1_3
#print axioms forms
#print axioms paper_theorem3_1
#print axioms paper_theorem1_3
end
end AbcLFunctions.PaperLibBridge
