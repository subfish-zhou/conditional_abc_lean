import AbcLFunctions.FrickeTwistMatrix
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation

/-! The Gauss sum of rational translates is a cusp form on a common arithmetic
subgroup with strict width one. Its level for the Fricke operator is independent
of this auxiliary subgroup. -/

namespace AbcLFunctions
open UpperHalfPlane Matrix.GeneralLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise
noncomputable section

private def IsWidthOneForm (φ : ℍ → ℂ) : Prop :=
  ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
    ∃ f : CuspForm Γ 2, (f : ℍ → ℂ) = φ

private theorem widthOneForm_add {φ ψ : ℍ → ℂ} (h : IsWidthOneForm φ) (h' : IsWidthOneForm ψ) :
    IsWidthOneForm (φ + ψ) := by
  obtain ⟨G, hG, dG, wG, f, rfl⟩ := h
  obtain ⟨H, hH, dH, wH, g, rfl⟩ := h'
  refine ⟨G ⊓ H, inferInstance, inferInstance, ?_, f.restrict inf_le_left + g.restrict inf_le_right, rfl⟩
  apply Subgroup.strictWidthInfty_eq_of_strictPeriods_eq_zmultiples _ zero_le_one
  have hg := Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty (𝒢 := G)
  have hh := Subgroup.strictPeriods_eq_zmultiples_strictWidthInfty (𝒢 := H)
  rw [wG] at hg
  rw [wH] at hh
  ext x
  change (x ∈ G.strictPeriods ∧ x ∈ H.strictPeriods) ↔ _
  rw [hg, hh, and_self]

private theorem widthOneForm_rat_translate {N : ℕ} [NeZero N]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (r : ℚ) (c : ℂ) :
    IsWidthOneForm (c • ((f : ℍ → ℂ) ∣[(2:ℤ)] upperRightHom (r : ℝ))) := by
  let G : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  let g := upperRightHom (r : ℝ)
  have hg : map (Rat.castHom ℝ) (upperRightHom r) = g := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.GeneralLinearGroup.map_apply, g, upperRightHom_apply]
  let H := ConjAct.toConjAct g⁻¹ • G
  have hH : H.IsArithmetic := by
    have hh := Subgroup.IsArithmetic.conj G (upperRightHom r)⁻¹
    simpa only [H, map_inv, hg, ConjAct.toConjAct_inv] using hh
  have hw := Subgroup.strictWidthInfty_conj_of_upperTriangular G (g := g) (by simp [g, upperRightHom_apply])
  have hw' : H.strictWidthInfty = 1 := by
    simpa [H, g, G, upperRightHom_apply] using hw
  exact ⟨H, hH, inferInstanceAs (ConjAct.toConjAct g⁻¹ • G).HasDetOne, hw', c • CuspForm.translate f g, rfl⟩

set_option maxHeartbeats 1600000 in
theorem quadraticTwist_translationSum_cuspForm {N q : ℕ} [NeZero N] [NeZero q]
    (χ : DirichletCharacter ℂ q) (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
      ∃ g : CuspForm Γ 2, (g : ℍ → ℂ) = quadraticTwist_translationSum χ f := by
  classical
  let U (u : (ZMod q)ˣ) := χ (u : ZMod q) • ((f : ℍ → ℂ) ∣[(2:ℤ)]
    upperRightHom (((u : ZMod q).val : ℝ) / q))
  have h (s : Finset (ZMod q)ˣ) : IsWidthOneForm (∑ u ∈ s, U u) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨Gamma0 N, inferInstance, inferInstance, strictWidthInfty_Gamma0 N, 0, rfl⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hU : IsWidthOneForm (U a) := by
        simpa only [U, Rat.cast_div, Rat.cast_natCast] using
          widthOneForm_rat_translate f (((a : ZMod q).val : ℚ) / q) (χ (a : ZMod q))
      exact widthOneForm_add (φ := U a) (ψ := ∑ u ∈ s, U u) hU ih
  exact h Finset.univ

end
end AbcLFunctions
