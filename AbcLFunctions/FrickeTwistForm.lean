import AbcLFunctions.FrickeTwistCusp
import AbcLFunctions.FrickeTwistFourier
import DirichletGaussBridge

namespace AbcLFunctions
open UpperHalfPlane Matrix Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section

/-- A primitive quadratic twist of a weight-two Fricke eigenform, with
normalized Fourier coefficients and the Fricke equation at Nq². The auxiliary
group is arithmetic and has width one. -/
theorem exists_quadraticTwist_frickeForm {N q : ℕ} [NeZero N] [NeZero q]
    (hNq : N.Coprime q) (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive) (hq : χ.IsQuadratic)
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) (eigenvalue : ℂ)
    (hf : (f : ℍ → ℂ) ∣[(2:ℤ)] TauCeti.frickeGL ℝ N = eigenvalue • (f : ℍ → ℂ)) :
    ∃ Γ : Subgroup (GL (Fin 2) ℝ), Γ.IsArithmetic ∧ Γ.HasDetOne ∧ Γ.strictWidthInfty = 1 ∧
      ∃ g : CuspForm Γ 2,
        (∀ n, (qExpansion 1 g).coeff n = χ (n : ZMod q) * (qExpansion 1 f).coeff n) ∧
        (g : ℍ → ℂ) ∣[(2:ℤ)] TauCeti.frickeGL ℝ (N*q^2) = (eigenvalue * χ (-(N:ZMod q))) • (g : ℍ → ℂ) := by
  classical
  obtain ⟨Γ, hΓ, dΓ, hw, g, hg⟩ := quadraticTwist_translationSum_cuspForm χ f
  let τ := gaussSum χ ZMod.stdAddChar
  have ht : τ ≠ 0 := by
    intro h
    have h' := DirichletSide.rootNumber_eq_one_of_quadratic_primitive χ hp hq
    simp [DirichletCharacter.rootNumber, show gaussSum χ ZMod.stdAddChar = 0 from h] at h'
  refine ⟨Γ, hΓ, dΓ, hw, τ⁻¹ • g, ?_, ?_⟩
  · intro n
    apply Eq.symm
    apply ModularFormClass.qExpansion_coeff_unique (Γ := Γ) zero_lt_one
      (hw ▸ Γ.strictWidthInfty_mem_strictPeriods) _ n
    intro z
    have H := (quadraticTwist_translationSum_fourier f χ hp hq z).mul_left τ⁻¹
    rw [← hg] at H
    convert H using 1
    funext m
    change (χ (m : ZMod q) * (qExpansion 1 f).coeff m) * _ =
      τ⁻¹ * (τ * χ (m : ZMod q) * (qExpansion 1 f).coeff m * _)
    field_simp
  · have he := quadraticTwist_translationSum_fricke hNq χ hq (f : ℍ → ℂ) eigenvalue
      (fun γ hγ => SlashInvariantFormClass.slash_action_eq f _ ⟨γ, hγ, rfl⟩) hf
    rw [← hg] at he
    have hdet : 0 < (↑(TauCeti.frickeGL ℝ (N*q^2)) : Matrix (Fin 2) (Fin 2) ℝ).det := by
      rw [← GeneralLinearGroup.val_det_apply]
      exact TauCeti.val_det_frickeGL_pos
    rw [FunLike.coe_smul, ModularForm.smul_slash_of_det_pos _ hdet, he, smul_comm]

end
end AbcLFunctions
