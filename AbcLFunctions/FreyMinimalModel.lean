import AbcLFunctions.FreyPeriod
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.GlobalExistence
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-! The global minimal discriminant and period used in the BSD reduction. -/

namespace AbcLFunctions

open WeierstrassCurve

theorem leastIntegralDiscriminant_eq_absNorm_minimalDiscriminantIdeal (E : RationalCurve) :
    letI : E.val.IsElliptic := E.property
    leastIntegralDiscriminant E = (minimalDiscriminantIdeal ℤ E.val).absNorm := by
  let _ : E.val.IsElliptic := E.property
  obtain ⟨C, hC⟩ := exists_isGlobalMinimal_smul ℤ E.val
  let _ : IsIntegral ℤ (C • E.val) := hC.isIntegral
  let V := (C • E.val).integralModel ℤ
  have hV : C • E.val = V.baseChange ℚ := (baseChange_integralModel_eq ℤ _).symm
  have hΔ : algebraMap ℤ ℚ V.Δ = (C • E.val).Δ := by rw [hV, baseChange, map_Δ]
  have hI : minimalDiscriminantIdeal ℤ E.val = Ideal.span {V.Δ} :=
    (minimalDiscriminantIdeal_smul ℤ C E.val).symm.trans
      (minimalDiscriminantIdeal_eq_span_of_isGlobalMinimal hC hΔ)
  rw [hI, Ideal.absNorm_span_singleton, Algebra.norm_self]
  refine Nat.le_antisymm (leastIntegralDiscriminant_le E V C hV) ?_
  obtain ⟨U, D, hD, hU⟩ := leastIntegralDiscriminant_mem E
  have hdiv := minimalDiscriminantIdeal_dvd_span_of_smul_eq_baseChange (O := ℤ) hD
  rw [hI, Ideal.span_singleton_dvd_span_singleton_iff_dvd] at hdiv
  exact Nat.le_of_dvd (leastIntegralDiscriminant_pos E) (hU ▸ Int.natAbs_dvd_natAbs.mpr hdiv)

/-- An integral equation with the least absolute discriminant is minimal at every prime. -/
theorem isGlobalMinimal_of_leastIntegralDiscriminant (E : RationalCurve)
    (V : WeierstrassCurve ℤ) (C : VariableChange ℚ) (hC : C • E.val = V.baseChange ℚ)
    (hΔ : V.Δ.natAbs = leastIntegralDiscriminant E) :
    letI : (V.baseChange ℚ).IsElliptic := by
      let _ : E.val.IsElliptic := E.property
      exact hC ▸ inferInstanceAs ((C • E.val).IsElliptic)
    IsGlobalMinimal ℤ (V.baseChange ℚ) := by
  let _ : E.val.IsElliptic := E.property
  let _ : (V.baseChange ℚ).IsElliptic := hC ▸ inferInstanceAs ((C • E.val).IsElliptic)
  apply (isGlobalMinimal_iff_minimalDiscriminantIdeal_eq_span
    (W := V.baseChange ℚ) (d := V.Δ) (by rw [baseChange, map_Δ])).mpr
  have heq : (⟨V.baseChange ℚ, inferInstance⟩ : RationalCurve) =
      ⟨C • E.val, inferInstance⟩ := Subtype.ext hC.symm
  have hI := congrArg (fun F : RationalCurve =>
    letI : F.val.IsElliptic := F.property
    minimalDiscriminantIdeal ℤ F.val) heq
  change minimalDiscriminantIdeal ℤ (V.baseChange ℚ) = minimalDiscriminantIdeal ℤ (C • E.val) at hI
  rw [hI, minimalDiscriminantIdeal_smul]
  apply_fun Ideal.absNorm using fun I J h => by
    rw [← Int.ideal_span_absNorm_eq_self I, ← Int.ideal_span_absNorm_eq_self J, h]
  rw [Ideal.absNorm_span_singleton, Algebra.norm_self]
  change (minimalDiscriminantIdeal ℤ E.val).absNorm = V.Δ.natAbs
  rw [hΔ, leastIntegralDiscriminant_eq_absNorm_minimalDiscriminantIdeal]

/-- Any two globally minimal integral equations related over the rationals have the same real
period integral. -/
theorem differentialPeriodIntegral_eq_of_isGlobalMinimal {V U : WeierstrassCurve ℤ}
    [(V.baseChange ℚ).IsElliptic] [(U.baseChange ℚ).IsElliptic]
    (hV : IsGlobalMinimal ℤ (V.baseChange ℚ)) (hU : IsGlobalMinimal ℤ (U.baseChange ℚ))
    (C : VariableChange ℚ) (hC : C • V.baseChange ℚ = U.baseChange ℚ) :
    differentialPeriodIntegral (V.baseChange ℝ) = differentialPeriodIntegral (U.baseChange ℝ) := by
  obtain ⟨D, rfl⟩ := hV.exists_baseChange_eq_of_smul_eq hU C hC
  have hR : D.baseChange ℝ • V.baseChange ℝ = U.baseChange ℝ := by
    have heq := congrArg (fun W : WeierstrassCurve ℚ => W.baseChange ℝ) hC
    simpa only [baseChange, VariableChange.baseChange, map_variableChange, map_map,
      VariableChange.map_map, ← IsScalarTower.algebraMap_eq] using heq
  rw [← hR, differentialPeriodIntegral_smul]
  have hu : |((D.baseChange ℝ).u : ℝ)| = 1 := by
    rcases Int.units_eq_one_or D.u with h | h <;> norm_num [VariableChange.baseChange, h]
  rw [hu, one_mul]

/-- The period appearing in `Hypothesis11` is the invariant differential integral of any
globally minimal integral model of the same rational curve. -/
theorem minimalDifferentialPeriod_eq_of_isGlobalMinimal (E : RationalCurve)
    (V : WeierstrassCurve ℤ) [(V.baseChange ℚ).IsElliptic]
    (C : VariableChange ℚ) (hC : C • E.val = V.baseChange ℚ)
    (hV : IsGlobalMinimal ℤ (V.baseChange ℚ)) :
    minimalDifferentialPeriod E = differentialPeriodIntegral (V.baseChange ℝ) := by
  let _ : E.val.IsElliptic := E.property
  let U := leastDiscriminantIntegralModel E
  obtain ⟨D, hD, hΔ⟩ := leastDiscriminantIntegralModel_spec E
  have hDU : D • E.val = U.baseChange ℚ := hD
  let _ : (U.baseChange ℚ).IsElliptic := hDU ▸ inferInstanceAs ((D • E.val).IsElliptic)
  apply differentialPeriodIntegral_eq_of_isGlobalMinimal
    (isGlobalMinimal_of_leastIntegralDiscriminant E U D hDU hΔ) hV (C * D⁻¹)
  rw [mul_smul, ← hDU, inv_smul_smul, hC]

end AbcLFunctions
