import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

namespace AbcLFunctions
noncomputable section

/-- The inverse limit of q-power torsion under multiplication by q. -/
def primeAdicTateModule (q : ℕ) (A : Type*) [AddCommGroup A] : AddSubgroup (ℕ → A) where
  carrier := {s | s 0 = 0 ∧ ∀ j, q • s (j+1) = s j}
  zero_mem' := by simp
  add_mem' := by
    rintro s t ⟨hs,h⟩ ⟨ht,h'⟩
    exact ⟨by simp [hs,ht], fun j => by simp [h,h']⟩
  neg_mem' := by
    rintro s ⟨hs,h⟩
    exact ⟨by simp [hs], fun j => by simp [h]⟩

theorem primeAdicTateModule_killed {q : ℕ} {A : Type*} [AddCommGroup A]
    (s : primeAdicTateModule q A) (n : ℕ) : (q^n : ℕ) • s.val n = 0 := by
  induction n with
  | zero => simpa using s.property.1
  | succ j h => rw [pow_succ,mul_smul,s.property.2 j,h]

/-- An additive map acts componentwise on the Tate module. -/
def primeAdicTateMap (q : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    primeAdicTateModule q A →+ primeAdicTateModule q B where
  toFun s := ⟨fun j => f (s.val j),by
    exact ⟨by simp only [s.property.1,map_zero], fun j => by rw [←map_nsmul,s.property.2 j]⟩⟩
  map_zero' := by ext j; exact map_zero f
  map_add' x y := by ext j; exact map_add f _ _

variable {q : ℕ} [Fact q.Prime]
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

omit [Fact q.Prime] in
private theorem level_nsmul_congr {j a b : ℕ} (s : primeAdicTateModule q A)
    (h : (a : ZMod (q^j)) = (b : ZMod (q^j))) : a • s.val j = b • s.val j :=
  nsmul_eq_nsmul_iff_modEq.mpr (((ZMod.natCast_eq_natCast_iff _ _ _).mp h).of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (primeAdicTateModule_killed s j)))

private def tateScalar (a : ℤ_[q]) (s : primeAdicTateModule q A) : primeAdicTateModule q A :=
  ⟨fun n => (PadicInt.toZModPow n a).val • s.val n,
    by simp only [s.property.1,nsmul_zero],fun n => by
      rw [smul_comm q,s.property.2 n]
      apply level_nsmul_congr
      rw [ZMod.natCast_zmod_val,←ZMod.cast_eq_val,PadicInt.cast_toZModPow n (n+1) (by omega)]⟩

/-- The q-adic integers act on each level by their residues modulo q^n. -/
instance primeAdicTateModule_module : Module ℤ_[q] (primeAdicTateModule q A) where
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

/-- All additive maps induce q-adic linear maps on the inverse limits. -/
def primeAdicTateLinearMap (f : A →+ B) : primeAdicTateModule q A →ₗ[ℤ_[q]] primeAdicTateModule q B where
  __ := primeAdicTateMap q f
  map_smul' a s := Subtype.ext (funext (fun j => map_nsmul f (PadicInt.toZModPow j a).val (s.val j)))


end
end AbcLFunctions
