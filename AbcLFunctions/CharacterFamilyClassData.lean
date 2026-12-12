import AbcLFunctions.CharacterFamilyContinuation
import AbcLFunctions.CharacterFirstMatrix
import AbcLFunctions.SectorCharacterAssembly

/-! Instantiate the curve continuation with the first reflection of the actual columns. -/

namespace AbcLFunctions.DirichletSide

open Set Continuation

noncomputable section

local instance characterFamilyClassFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

set_option maxHeartbeats 1000000 in
/-- The actual columns and rows admit the entire regularization of Lemma 2.1
given the arithmetic identifications for the first reflection of each class. -/
theorem exists_curveCharacterContinuation_of_classData {I : CurveInvariants} (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (D : EllipticReflectionClassData F E) :
    ∃ H : ℂ × ℂ → CurveCharacterVector I E, Differentiable ℂ H ∧ TubePolynomialGrowth H univ ∧
      ∀ s w : ℂ, 17 < s.re → 17 < w.re →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w := by
  have hg : TubePolynomialGrowth (fun z => sReflectionMatrixCLM (D.entry z.1)) Reflection.a.allowed := by
    refine Reflection.a.matrixGrowth_of_coordinate_bounds (E := CurveCharacterVector I E)
      (M := fun s => sReflectionMatrixCLM (D.entry s)) ?_
    intro K hK hKU
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, 0, fun _ hz => (notMem_empty _ hz).elim⟩
    obtain ⟨a, ha⟩ := hK.bddBelow
    have hb : sSup K < 3 / 4 := hKU (hK.sSup_mem hne)
    obtain ⟨C,hC,k,h⟩ := D.matrix_strip_bound hHasse (a := a) hb
    exact ⟨C,hC,k, fun w hw => h w ⟨ha hw, le_csSup hK.bddAbove hw⟩⟩
  obtain ⟨B,hB⟩ := D.vector_reflect_on_tube hHasse hdiv (A := 21) (by norm_num)
  exact exists_curveCharacterContinuation F hdiv E hN (curveCharacterEllipticVector E)
    (curveCharacterEllipticVector_eq_tsum_nat E) (fun s => sReflectionMatrixCLM (D.entry s))
    (D.matrix_analytic hHasse) hg ⟨B, fun z hz₀ hz₁ hzA hzB =>
      hB z (by linarith) (by linarith) hzA hzB⟩

end
end AbcLFunctions.DirichletSide
