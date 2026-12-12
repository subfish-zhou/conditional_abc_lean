import AbcLFunctions.FrickeTwistMatrix
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import GaussCRT

namespace AbcLFunctions
open UpperHalfPlane Matrix.GeneralLinearGroup Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section

private theorem upperRight_translate_value (f : ℍ → ℂ) (r : ℝ) (z : ℍ) :
    (f ∣[(2:ℤ)] upperRightHom r) z = f (upperRightHom r • z) := by
  simp [ModularForm.slash_apply, UpperHalfPlane.σ, denom, Matrix.GeneralLinearGroup.val_det_apply,
    upperRightHom_apply, Matrix.det_fin_two_of]

private theorem upperRight_translate_coe (r : ℝ) (z : ℍ) :
    ((upperRightHom r • z : ℍ) : ℂ) = (z : ℂ) + r := by
  rw [coe_smul_of_det_pos (by simp [Matrix.GeneralLinearGroup.val_det_apply, upperRightHom_apply,
    Matrix.det_fin_two_of])]
  simp [num, denom, upperRightHom_apply]

private theorem qParam_translate_power {q : ℕ} [NeZero q] (u : ZMod q) (n : ℕ) (z : ℍ) :
    Function.Periodic.qParam 1 ((upperRightHom ((u.val : ℝ) / q) • z : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 (z : ℂ) ^ n * ZMod.stdAddChar ((n : ZMod q) * u) := by
  rw [upperRight_translate_coe, Function.Periodic.qParam, Function.Periodic.qParam]
  rw [show (n : ZMod q) * u = ((n*u.val : ℕ) : ZMod q) by simp,
    DBN.Gen.stdAddChar_natCast', ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  push_cast
  congr 1
  ring

private theorem gaussSum_units_twist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (n : ℕ) :
    (∑ u : (ZMod q)ˣ, χ (u : ZMod q) * ZMod.stdAddChar ((n : ZMod q) * (u : ZMod q))) =
      χ (n : ZMod q) * gaussSum χ ZMod.stdAddChar := by
  have he := gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar hχ (n : ZMod q)
  rw [hq.inv] at he
  rw [← he]
  unfold gaussSum
  apply Fintype.sum_of_injective Units.val Units.val_injective _ _
  · intro a ha
    rw [MulChar.map_nonunit _ (fun hu => ha ⟨hu.unit, hu.unit_spec⟩), zero_mul]
  · intro u
    simp [AddChar.mulShift_apply, mul_comm]

theorem quadraticTwist_translationSum_fourier {N q : ℕ} [NeZero N] [NeZero q]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hq : χ.IsQuadratic) (z : ℍ) :
    HasSum (fun n : ℕ => (gaussSum χ ZMod.stdAddChar * χ (n : ZMod q) * (qExpansion 1 f).coeff n) *
      Function.Periodic.qParam 1 (z : ℂ)^n) (quadraticTwist_translationSum χ f z) := by
  classical
  let T (u : (ZMod q)ˣ) := upperRightHom (((u : ZMod q).val : ℝ) / q)
  have hw : (1:ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  have h := hasSum_sum (s := Finset.univ) (fun (u : (ZMod q)ˣ) _ =>
    (ModularForm.hasSum_qExpansion f zero_lt_one hw (T u • z)).mul_left (χ (u : ZMod q)))
  convert h using 1
  · funext n
    simp only [T, qParam_translate_power]
    have he := gaussSum_units_twist χ hχ hq n
    rw [mul_comm (gaussSum χ ZMod.stdAddChar), ← he, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    ring
  · simp only [quadraticTwist_translationSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, T, upperRight_translate_value]

end
end AbcLFunctions
