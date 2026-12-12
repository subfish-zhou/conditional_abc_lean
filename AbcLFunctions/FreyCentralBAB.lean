import AbcLFunctions.FreyCharacterRightContinuation
import AbcLFunctions.RankinReflectionBounds

namespace AbcLFunctions
open DirichletSide Continuation Set
noncomputable section

local instance {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

/-- The actual regularization chosen by the paper construction satisfies the
three-reflection identity on the central slice. -/
theorem TateLevelFrickeForms.paper_central_bab (F : TateLevelFrickeForms) (E : RationalCurve)
    (w : ℂ) (hw : w.re < 3/4) :
    let H := F.paperCharacterRegularization E
    let A := fun (ψ : ProjectionChar (CurveResidueClasses F.bsdInvariants E)) (C : CurveResidueClasses F.bsdInvariants E) =>
      jacobiReflectionEntry (2*F.bsdInvariants.conductor E).primeFactors ψ C w
    H (1/2,w) = wReflectionMatrix A (sReflectionMatrix ((F.paperReflectionClasses E).entry w)
      (wReflectionMatrix A (H (1/2,1-w)))) := by
  let I := F.bsdInvariants
  let D := F.paperReflectionClasses E
  let H := F.paperCharacterRegularization E
  have hg : TubePolynomialGrowth (fun z => sReflectionMatrixCLM (D.entry z.1)) Reflection.a.allowed := by
    refine Reflection.a.matrixGrowth_of_coordinate_bounds (E := CurveCharacterVector I E)
      (M := fun s => sReflectionMatrixCLM (D.entry s)) ?_
    intro K hK hKU
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, 0, fun _ hz => (notMem_empty _ hz).elim⟩
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨C,hC,k,h⟩ := D.matrix_strip_bound finiteFieldHasseBound (a := a) (hKU (hK.sSup_mem hne))
    exact ⟨C,hC,k,fun x hx => h x ⟨ha hx,le_csSup hK.bddAbove hx⟩⟩
  obtain ⟨B,hb⟩ := D.vector_reflect_on_tube finiteFieldHasseBound
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant (A := 21) (by norm_num)
  obtain ⟨J,hJ,_,hr,hA,hB,_⟩ := exists_curveCharacterContinuation_with_reflections F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E (F.conductor_dvd_twice E)
    (curveCharacterEllipticVector E) (curveCharacterEllipticVector_eq_tsum_nat E)
    (fun s => sReflectionMatrixCLM (D.entry s)) (D.matrix_analytic finiteFieldHasseBound) hg
    ⟨B, fun z hz₀ hz₁ hzA hzB => hb z (by linarith) (by linarith) hzA hzB⟩
  have hH := (exists_curveCharacterContinuation_of_classData F.bsdFrickeForms finiteFieldHasseBound
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E (F.conductor_dvd_twice E) D).choose_spec
  have heq : H = J := by
    funext z ψ ξ
    have h₁ : Differentiable ℂ (fun z => H z ψ ξ) :=
      differentiable_pi.mp (differentiable_pi.mp hH.1 ψ) ξ
    have h₂ : Differentiable ℂ (fun z => J z ψ ξ) :=
      differentiable_pi.mp (differentiable_pi.mp hJ ψ) ξ
    have eqRight (s u : ℂ) (hs : 17 < s.re) (hu : 17 < u.re) : H (s,u) ψ ξ = J (s,u) ψ ξ :=
      congrArg (fun v : CurveCharacterVector I E => v ψ ξ) ((hH.2.2 s u hs hu).trans (hr s u hs hu).symm)
    have eqW (s : ℂ) (hs : 17 < s.re) : (fun u => H (s,u) ψ ξ) = (fun u => J (s,u) ψ ξ) :=
      entire_eq_of_eq_rightHalfPlane (h₁.comp (by fun_prop)) (h₂.comp (by fun_prop)) 17 (eqRight s · hs)
    have eqS : (fun s => H (s,z.2) ψ ξ) = (fun s => J (s,z.2) ψ ξ) :=
      entire_eq_of_eq_rightHalfPlane (h₁.comp (by fun_prop)) (h₂.comp (by fun_prop)) 17
        (fun s hs => congrFun (eqW s hs) z.2)
    exact congrFun eqS z.1
  have eq := central_bab_reflection J (fun s v => sReflectionMatrixCLM (D.entry s) v)
    (fun u v => curveWReflectionCLM E u v) hA hB w hw
  rw [← heq] at eq
  simpa only [curveWReflectionCLM, wReflectionMatrixCLM_apply, sReflectionMatrixCLM_apply] using eq

private theorem normalize_three {G : Type*} [CommGroup G] [Fintype G]
    (A B : ProjectionChar G → G → ℂ) (u v : ProjectionChar G → ProjectionChar G → ℂ)
    (c : ℂ) (h : u = wReflectionMatrix A (sReflectionMatrix B (wReflectionMatrix A v))) :
    (fun ψ ξ => u ψ ξ / c) = wReflectionMatrix A (sReflectionMatrix B
      (wReflectionMatrix A (fun ψ ξ => v ψ ξ / c))) := by
  let T := (wReflectionMatrixCLM A).comp ((sReflectionMatrixCLM B).comp (wReflectionMatrixCLM A))
  have ht (x) : T x = wReflectionMatrix A (sReflectionMatrix B (wReflectionMatrix A x)) := by
    simp only [T, ContinuousLinearMap.comp_apply, wReflectionMatrixCLM_apply, sReflectionMatrixCLM_apply]
  have hn (x : ProjectionChar G → ProjectionChar G → ℂ) :
      (fun ψ ξ => x ψ ξ / c) = c⁻¹ • x := by
    funext ψ ξ
    exact div_eq_inv_mul .. 
  rw [hn, hn, ← ht, map_smul, ht, h]

/-- The normalized rows in the three-reflection identity carry the same
polar factor at both ends of the central slice. -/
theorem TateLevelFrickeForms.paper_normalized_central_bab (F : TateLevelFrickeForms) (E : RationalCurve)
    (w : ℂ) (hw : w.re < 3/4) :
    let H := F.paperCharacterRegularization E
    let A := fun (ψ : ProjectionChar (CurveResidueClasses F.bsdInvariants E)) (C : CurveResidueClasses F.bsdInvariants E) =>
      jacobiReflectionEntry (2*F.bsdInvariants.conductor E).primeFactors ψ C w
    (fun ψ ξ => H (1/2,w) ψ ξ / LocalFactors.polarFactor (1/2,w)) =
      wReflectionMatrix A (sReflectionMatrix ((F.paperReflectionClasses E).entry w)
        (wReflectionMatrix A (fun ψ ξ => H (1/2,1-w) ψ ξ / LocalFactors.polarFactor (1/2,1-w)))) := by
  have hp : LocalFactors.polarFactor (1/2,1-w) = LocalFactors.polarFactor (1/2,w) := by
    unfold LocalFactors.polarFactor LocalFactors.polarCoordinate
    dsimp
    ring
  dsimp only
  rw [hp]
  exact normalize_three _ _ _ _ _ (F.paper_central_bab E w hw)

end
end AbcLFunctions
