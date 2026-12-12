import AbcLFunctions.ModularCoefficientMatching

namespace AbcLFunctions
open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm MatrixGroups

/-- The elliptic coefficient sequence determines both the attached modular form
and its Fricke eigenvalue, even when the attachment is supplied by choice. -/
theorem TateLevelFrickeForms.unique (F G : TateLevelFrickeForms) : F = G := by
  have hform (E : RationalCurve) : F.form E = G.form E := by
    have hq : qExpansion 1 (F.form E) = qExpansion 1 (G.form E) :=
      PowerSeries.ext fun n => (F.coeff_eq E n).trans (G.coeff_eq E n).symm
    have hM := ModularForm.qExpansion_injective (k := 2) (Γ := Gamma0 (curveAlgorithmicConductor E))
      (by norm_num : (0 : ℝ) < 1) (by simp) (a₁ := ((F.form E) : ModularForm (Gamma0 (curveAlgorithmicConductor E)) 2))
      (a₂ := ((G.form E) : ModularForm (Gamma0 (curveAlgorithmicConductor E)) 2)) hq
    exact CuspForm.ext (fun z => congrArg (fun f => f z) hM)
  have hsign (E : RationalCurve) : F.eigenvalue E = G.eigenvalue E := by
    have h₁ := F.coeff_eq E 1
    rw [rationalLFunction_coeff_one, Int.cast_one] at h₁
    have hne : ∃ z : ℍ, F.form E z ≠ 0 := by
      by_contra! h
      have he : (F.form E : ℍ → ℂ) = 0 := funext h
      change (qExpansion 1 (F.form E : ℍ → ℂ)).coeff 1 = 1 at h₁
      rw [he, qExpansion_zero, map_zero] at h₁
      exact zero_ne_one h₁
    obtain ⟨z, hz⟩ := hne
    have hG := G.fricke_eq E
    rw [← hform E] at hG
    have h := congrFun ((F.fricke_eq E).symm.trans hG) z
    exact mul_right_cancel₀ hz h
  cases F
  cases G
  congr <;> funext E
  · exact hform E
  · exact hsign E

end AbcLFunctions

