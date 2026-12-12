import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

open HeckeRing.GL2 UpperHalfPlane CongruenceSubgroup TauCeti Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm

/-- Conductor-level modularity in terms of a Gamma-zero form and its slash action. -/
theorem nativeFrickeAtConductor (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    let N := Ideal.absNorm (E.algorithmicConductor ℤ)
    ∃ (_ : NeZero N) (g : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (sign : ℂ),
      (∀ n, (qExpansion 1 g).coeff n = (E.LFunction n : ℂ)) ∧
      (g : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ N = sign • (g : ℍ → ℂ) := by
  let N := Ideal.absNorm (E.algorithmicConductor ℤ)
  obtain ⟨hN, f, hχ, hq⟩ := WeierstrassCurve.isModular_at_conductor E
  let g := cuspFormCharSpaceOneEquiv N 2 ⟨f.toCuspForm, hχ ▸ f.mem_charSpace⟩
  refine ⟨hN, g, f.frickeSign hχ, hq, ?_⟩
  have h := congrArg
    (fun u : CuspForm ((Gamma1 N).map (mapGL ℝ)) 2 => (u : ℍ → ℂ))
    (f.normalizedFrickeOperatorCusp_eq_frickeSign_smul hχ)
  change (f.toCuspForm : ℍ → ℂ) ∣[(2:ℤ)] frickeGL ℝ N = f.frickeSign hχ • (f.toCuspForm : ℍ → ℂ)
  simpa only [coe_normalizedFrickeOperatorCusp, atkinLehnerNormalizer_def, sub_self,
    zpow_zero, one_smul, FunLike.coe_smul] using h

#print axioms nativeFrickeAtConductor
