import AbcLFunctions.FreyTateModule
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.NumberTheory.Padics.PadicIntegers

namespace AbcLFunctions
noncomputable section
open scoped TensorProduct nonZeroDivisors

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

private theorem level_nsmul_congr {j a b : ℕ} (s : twoAdicTateModule A)
    (h : (a : ZMod (2^j)) = (b : ZMod (2^j))) : a • s.val j = b • s.val j :=
  nsmul_eq_nsmul_iff_modEq.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (twoAdicTateModule_killed s j)))

private def tateScalar (a : ℤ_[2]) (s : twoAdicTateModule A) : twoAdicTateModule A :=
  ⟨fun n => (PadicInt.toZModPow n a).val • s.val n,
    by simp only [s.property.1,nsmul_zero],fun n => by
      rw [smul_comm (2:ℕ),s.property.2 n]
      apply level_nsmul_congr
      rw [ZMod.natCast_zmod_val,←ZMod.cast_eq_val,PadicInt.cast_toZModPow n (n+1) (by omega)]⟩

/-- The two-adic integers act on each level by their residues modulo 2^n. -/
instance twoAdicTateModule_module : Module ℤ_[2] (twoAdicTateModule A) where
  smul := tateScalar
  smul_zero a := Subtype.ext (funext (fun j => nsmul_zero _))
  zero_smul s := Subtype.ext (funext (fun j => by change (PadicInt.toZModPow j 0).val • s.val j = 0; simp))
  smul_add a x y := Subtype.ext (funext (fun j => nsmul_add _ _ _))
  one_smul s := Subtype.ext (funext (fun j => by
    change (PadicInt.toZModPow j 1).val • s.val j = s.val j
    conv_rhs => rw [←one_nsmul (s.val j)]
    apply level_nsmul_congr
    simp))
  add_smul a b s := Subtype.ext (funext (fun j => by
    change (PadicInt.toZModPow j (a+b)).val • s.val j = _ • s.val j + _ • s.val j
    rw [←add_nsmul]
    apply level_nsmul_congr
    simp))
  mul_smul a b s := Subtype.ext (funext (fun j => by
    change (PadicInt.toZModPow j (a*b)).val • s.val j = _ • (_ • s.val j)
    rw [←mul_nsmul']
    apply level_nsmul_congr
    simp))

/-- All additive maps induce two-adic linear maps on the inverse limits. -/
def twoAdicTateLinearMap (f : A →+ B) : twoAdicTateModule A →ₗ[ℤ_[2]] twoAdicTateModule B where
  __ := twoAdicTateMap f
  map_smul' a s := Subtype.ext (funext (fun j => map_nsmul f (PadicInt.toZModPow j a).val (s.val j)))

private theorem two_pow_smul_injective (A : Type*) [AddCommGroup A] (n : ℕ) :
    Function.Injective (fun s : twoAdicTateModule A => (2^n : ℕ) • s) := by
  have h₂ : Function.Injective (fun s : twoAdicTateModule A => (2:ℕ) • s) := by
    intro s t h
    apply Subtype.ext
    funext j
    have he := congrArg (fun v : twoAdicTateModule A => v.val (j+1)) h
    exact (s.property.2 j).symm.trans (he.trans (t.property.2 j))
  induction n with
  | zero => intro s t h; simpa using h
  | succ n ih =>
    intro s t h
    change (2^(n+1):ℕ) • s = (2^(n+1):ℕ) • t at h
    rw [pow_succ',mul_smul,mul_smul] at h
    exact ih (h₂ h)

/-- The integral Tate module embeds into the rational two-adic Tate module. -/
theorem twoAdicTate_scalar_extension_injective (A : Type*) [AddCommGroup A] :
    Function.Injective (TensorProduct.mk ℤ_[2] ℚ_[2] (twoAdicTateModule A) 1) := by
  apply (IsLocalizedModule.injective_iff_isRegular (S := (ℤ_[2])⁰) _).mpr
  intro c
  have h₀ : c.val ≠ 0 := nonZeroDivisors.ne_zero c.property
  intro s t he
  change c.val • s = c.val • t at he
  rw [PadicInt.unitCoeff_spec h₀,mul_smul,mul_smul] at he
  have H := (PadicInt.unitCoeff h₀).isUnit.smul_left_cancel.mp he
  apply two_pow_smul_injective A c.val.valuation
  simpa only [←Nat.cast_ofNat (R := ℤ_[2]), ←Nat.cast_pow,Nat.cast_smul_eq_nsmul] using H

end
end AbcLFunctions
