import TauCeti.NumberTheory.ModularForms.Fricke.Matrix
import TauCeti.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-! The matrix identity underlying the coprime Fricke twist formula. -/

namespace AbcLFunctions

open Matrix Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup CongruenceSubgroup
open UpperHalfPlane
open scoped MatrixGroups ModularForm

noncomputable section

/-- The matrix matching two rational translates across the Fricke involutions. -/
theorem quadraticTwist_translation_matrix {N q : ℕ} [NeZero (N : ℝ)] [NeZero ((N * q ^ 2 : ℕ) : ℝ)]
    (hq : q ≠ 0) {a b : ℤ} (hab : (q : ℤ) ∣ 1 + a * b * N) :
    ∃ γ : SL(2, ℤ), γ ∈ Gamma0 N ∧
      upperRightHom ((a : ℝ) / q) * TauCeti.frickeGL ℝ (N * q ^ 2) =
        mapGL ℝ γ * TauCeti.frickeGL ℝ N * upperRightHom ((b : ℝ) / q) *
          GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (q : ℝ) (Nat.cast_ne_zero.mpr hq)) := by
  obtain ⟨c, hc⟩ := hab
  let γ : SL(2, ℤ) := ⟨!![c, a; (N : ℤ) * b, q], by
    rw [det_fin_two_of]
    linear_combination -hc⟩
  refine ⟨γ, ?_, ?_⟩
  · rw [Gamma0_mem]
    change (((N : ℤ) * b : ℤ) : ZMod N) = 0
    push_cast
    simp
  · apply Units.ext
    have h : (c : ℝ) * (q : ℝ) = 1 + (a : ℝ) * (b : ℝ) * (N : ℝ) := by
      rw [mul_comm (c : ℝ)]
      exact_mod_cast hc.symm
    have hγ : (↑(mapGL ℝ γ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(c : ℝ), (a : ℝ); (N : ℝ) * (b : ℝ), (q : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> change ((γ.val _ _ : ℤ) : ℝ) = _ <;> simp [γ]
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    simp only [Units.val_mul, upperRightHom_apply, TauCeti.coe_frickeGL, hγ, coe_scalar,
      Units.val_mk0, Nat.cast_mul, Nat.cast_pow]
    rw [show Matrix.scalar (Fin 2) (q : ℝ) = !![(q : ℝ), 0; 0, (q : ℝ)] by
      change Matrix.diagonal (fun _ : Fin 2 => (q : ℝ)) = _
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]]
    simp only [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    all_goals field_simp [hqR]
    all_goals first | (solve | ring) | (solve | linear_combination h) | simp [hq]

/-- The unnormalized Gauss-weighted sum of translates. Its Fricke eigenvalue
does not depend on dividing by the constant Gauss sum. -/
def quadraticTwist_translationSum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (f : ℍ → ℂ) : ℍ → ℂ :=
  ∑ u : (ZMod q)ˣ, χ (u : ZMod q) •
    f ∣[(2 : ℤ)] upperRightHom (((u : ZMod q).val : ℝ) / q)

set_option maxHeartbeats 1400000 in
theorem quadraticTwist_translationSum_fricke {N q : ℕ} [NeZero q] [NeZero (N : ℝ)]
    [NeZero ((N * q ^ 2 : ℕ) : ℝ)] (hNq : N.Coprime q)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsQuadratic) (f : ℍ → ℂ) (η : ℂ)
    (hInv : ∀ γ : SL(2, ℤ), γ ∈ Gamma0 N → f ∣[(2 : ℤ)] mapGL ℝ γ = f)
    (hF : f ∣[(2 : ℤ)] TauCeti.frickeGL ℝ N = η • f) :
    quadraticTwist_translationSum χ f ∣[(2 : ℤ)] TauCeti.frickeGL ℝ (N * q ^ 2) =
      (η * χ (-(N : ZMod q))) • quadraticTwist_translationSum χ f := by
  classical
  let n : (ZMod q)ˣ := ZMod.unitOfCoprime N hNq
  let c : (ZMod q)ˣ := (-n)⁻¹
  let e : (ZMod q)ˣ ≃ (ZMod q)ˣ :=
    { toFun := fun a => c * a⁻¹
      invFun := fun a => c * a⁻¹
      left_inv := fun a => by simp [_root_.mul_inv_rev]
      right_inv := fun a => by simp [_root_.mul_inv_rev] }
  have hn : (n : ZMod q) = N := ZMod.coe_unitOfCoprime N hNq
  have hsq (a : (ZMod q)ˣ) : χ (a : ZMod q) * χ (a : ZMod q) = 1 := by
    have h := congrArg (fun ψ : DirichletCharacter ℂ q => ψ (a : ZMod q)) hχ.sq_eq_one
    change (χ ^ (2 : ℕ)) (a : ZMod q) = (1 : DirichletCharacter ℂ q) (a : ZMod q) at h
    rwa [MulChar.pow_apply_coe, pow_two, MulChar.one_apply_coe] at h
  have hinv (a : (ZMod q)ˣ) : χ ((a⁻¹ : (ZMod q)ˣ) : ZMod q) = χ (a : ZMod q) := by
    apply mul_left_cancel₀ (show χ (a : ZMod q) ≠ 0 from (a.isUnit.map χ).ne_zero)
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, hsq]
  have hc : χ (c : ZMod q) = χ (-(N : ZMod q)) := by
    change χ (((( -n)⁻¹ : (ZMod q)ˣ) : ZMod q)) = _
    rw [hinv, Units.val_neg, hn]
  have he (a : (ZMod q)ˣ) : (a : ZMod q) * (e a : ZMod q) * (N : ZMod q) = -1 := by
    have hu : a * e a * n = -1 := by
      change a * (c * a⁻¹) * n = -1
      calc
        _ = c * n := by rw [mul_left_comm a c, mul_inv_cancel, mul_one]
        _ = -1 := by simp [c]
    simpa only [Units.val_mul, Units.val_neg, Units.val_one, hn] using congrArg Units.val hu
  have hχe (a : (ZMod q)ˣ) : χ (a : ZMod q) = χ (-(N : ZMod q)) * χ (e a : ZMod q) := by
    change χ (a : ZMod q) = χ (-(N : ZMod q)) * χ (((c * a⁻¹ : (ZMod q)ˣ)) : ZMod q)
    rw [Units.val_mul, map_mul, hinv a, hc, ← mul_assoc, ← hn, ← Units.val_neg, hsq, one_mul]
  have hterm (a : (ZMod q)ˣ) :
      (f ∣[(2 : ℤ)] upperRightHom (((a : ZMod q).val : ℝ) / q))
        ∣[(2 : ℤ)] TauCeti.frickeGL ℝ (N * q ^ 2) =
      η • f ∣[(2 : ℤ)] upperRightHom (((e a : ZMod q).val : ℝ) / q) := by
    let A : ℤ := (a : ZMod q).val
    let B : ℤ := (e a : ZMod q).val
    have hd : (q : ℤ) ∣ 1 + A * B * N := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_add, Int.cast_one, Int.cast_mul, A, B, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [he, add_neg_cancel]
    obtain ⟨γ, hγ, hg⟩ := quadraticTwist_translation_matrix (N := N) (q := q) (NeZero.ne q) hd
    simp only [A, B, Int.cast_natCast] at hg
    rw [← SlashAction.slash_mul, hg, SlashAction.slash_mul, SlashAction.slash_mul,
      SlashAction.slash_mul, hInv γ hγ, hF, ModularForm.slash_scalar]
    have hdet : 0 < (↑(upperRightHom (((e a : ZMod q).val : ℝ) / q)) : Matrix (Fin 2) (Fin 2) ℝ).det := by
      simp [upperRightHom_apply, Matrix.det_fin_two_of]
    rw [ModularForm.smul_slash_of_det_pos _ hdet]
    simp
  unfold quadraticTwist_translationSum
  rw [SlashAction.sum_slash, Finset.smul_sum]
  have hdet : 0 < (↑(TauCeti.frickeGL ℝ (N * q ^ 2)) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← GeneralLinearGroup.val_det_apply]
    exact TauCeti.val_det_frickeGL_pos
  have hee (a : (ZMod q)ˣ) : e (e a) = a := e.left_inv a
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [ModularForm.smul_slash_of_det_pos _ hdet, hterm, hχe (e a), hee, smul_smul, smul_smul]
  congr 1
  ring

end

end AbcLFunctions
