import AbcLFunctions.LocalSquareClassEuler
import AbcLFunctions.ModularNewformAttachment
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence

/-! Transfer conductor-level newforms from global minimal integral models to rational equations. -/

namespace AbcLFunctions

open HeckeRing.GL2 UpperHalfPlane WeierstrassCurve

/-- A rational variable change preserves the entire arithmetic function,
including the Euler coefficients at primes dividing the discriminant. -/
theorem rationalLFunction_variableChange (W : WeierstrassCurve ℚ) [W.IsElliptic]
    (C : VariableChange ℚ) : (C • W).LFunction = W.LFunction := by
  let E : RationalCurve := ⟨W, inferInstance⟩
  let G : RationalCurve := ⟨C • W, inferInstance⟩
  change G.val.LFunction = E.val.LFunction
  rw [rationalLFunction_eulerProduct G, rationalLFunction_eulerProduct E]
  have hpoly (v : RationalEulerPlace) : rationalPlacePolynomial G v = rationalPlacePolynomial E v := by
    unfold rationalPlacePolynomial
    dsimp only [G, E]
    rw [← baseChange_smul_baseChange, localPolynomial_smul_of_elliptic]
  simp_rw [hpoly]

/-- It suffices to construct the attached newform for globally minimal integer
equations. Level transport uses invariance of the Tate conductor, while
coefficient transport uses the local Euler polynomial at every finite place. -/
theorem conductorLevelModularity_iff_global_minimal_models :
    ConductorLevelModularity ↔
      ∀ (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic],
        IsGlobalMinimal ℤ (W.baseChange ℚ) →
        ∃ (_ : NeZero (Ideal.absNorm ((W.baseChange ℚ).algorithmicConductor ℤ)))
          (f : Newform (Ideal.absNorm ((W.baseChange ℚ).algorithmicConductor ℤ)) 2),
          f.χ = 1 ∧ ∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = ((W.baseChange ℚ).LFunction n : ℂ) := by
  constructor
  · exact fun h W _ _ => h (W.baseChange ℚ)
  · intro h E hE
    obtain ⟨C, hmin⟩ := exists_isGlobalMinimal_smul ℤ E
    let _ : IsIntegral ℤ (C • E) := hmin.isIntegral
    let W := (C • E).integralModel ℤ
    have heq : W.baseChange ℚ = C • E := baseChange_integralModel_eq ℤ _
    let _ : (W.baseChange ℚ).IsElliptic := heq ▸ inferInstanceAs ((C • E).IsElliptic)
    have hminW : IsGlobalMinimal ℤ (W.baseChange ℚ) := by simpa only [heq] using hmin
    have hW := h W hminW
    have hlevel : (W.baseChange ℚ).algorithmicConductor ℤ = E.algorithmicConductor ℤ := by
      calc
        _ = (C • E).algorithmicConductor ℤ := by congr 1
        _ = _ := algorithmicConductor_smul ℤ C E
    rw [hlevel, heq, rationalLFunction_variableChange] at hW
    exact hW

end AbcLFunctions
