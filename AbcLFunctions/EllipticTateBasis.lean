import AbcLFunctions.EllipticTateGenerators
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace AbcLFunctions
noncomputable section
open scoped TensorProduct nonZeroDivisors

instance twoAdicTate_torsionFree (A : Type*) [AddCommGroup A] :
    Module.IsTorsionFree ℤ_[2] (twoAdicTateModule A) where
  isSMulRegular r hr := by
    let f := TensorProduct.mk ℤ_[2] ℚ_[2] (twoAdicTateModule A) 1
    let c : (ℤ_[2])⁰ := ⟨r,mem_nonZeroDivisors_iff_ne_zero.mpr (isRegular_iff_ne_zero.mp hr)⟩
    exact ((IsLocalizedModule.injective_iff_isRegular (S := (ℤ_[2])⁰) f).mp
      (twoAdicTate_scalar_extension_injective A)) c

open WeierstrassCurve Affine
open Classical in
/-- The integral two-adic Tate module of an elliptic curve in characteristic zero
has a basis of two elements. Rank at most one would force E[2] to be cyclic. -/
theorem elliptic_twoAdicTate_basis {K : Type*} [Field K] [CharZero K] [IsSepClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Nonempty (Module.Basis (Fin 2) ℤ_[2] (twoAdicTateModule W.toAffine.Point)) := by
  classical
  let T := twoAdicTateModule W.toAffine.Point
  have : Module.Finite ℤ_[2] T := elliptic_twoAdicTate_finite W
  have : Module.Free ℤ_[2] T := Module.free_of_finite_type_torsion_free'
  obtain ⟨u,v,h⟩ := elliptic_twoAdicTate_two_generators W
  let f := (LinearMap.toSpanSingleton ℤ_[2] T u).coprod (LinearMap.toSpanSingleton ℤ_[2] T v)
  have hsur : Function.Surjective f := fun s => by obtain ⟨a,b,he⟩ := h s; exact ⟨(a,b),he.symm⟩
  have hle : Module.finrank ℤ_[2] T ≤ 2 := by
    simpa [Module.finrank_prod] using f.finrank_le_finrank_of_surjective hsur
  refine ⟨Module.finBasisOfFinrankEq ℤ_[2] T (le_antisymm hle ?_)⟩
  by_contra! hlt
  obtain ⟨t,ht⟩ := (finrank_le_one_iff (K := ℤ_[2]) (V := T)).mp (by omega)
  let E₂ := AddSubgroup.torsionBy W.toAffine.Point (2:ℤ)
  have ht₂ : (2:ℤ) • t.val 1 = 0 := by exact_mod_cast (twoAdicTateModule_killed t 1)
  let P : E₂ := ⟨t.val 1,(Submodule.mem_torsionBy_iff _ _).mpr ht₂⟩
  let g (a : ZMod 2) : E₂ := a.val • P
  have hg : Function.Surjective g := by
    intro Q
    have hQ : (2^1:ℕ) • Q.val = 0 := by exact_mod_cast (Submodule.mem_torsionBy_iff _ _).mp Q.property
    obtain ⟨s,hs⟩ := twoAdicTateModule_lift W.toAffine 1 Q.val hQ
    obtain ⟨a,ha⟩ := ht s
    refine ⟨PadicInt.toZModPow 1 a,Subtype.ext ?_⟩
    exact (congrArg (fun z : T => z.val 1) ha).trans hs
  have hh := Nat.card_le_card_of_surjective g hg
  have hcard : Nat.card E₂ = 4 := W.natCard_torsionBy (n := 2) (by norm_num)
  rw [hcard,Nat.card_zmod] at hh
  omega

open Classical in
theorem elliptic_rationalTwoAdicTate_finrank {K : Type*} [Field K] [CharZero K] [IsSepClosed K]
    (W : WeierstrassCurve K) [W.IsElliptic] :
    Module.finrank ℚ_[2] (ℚ_[2] ⊗[ℤ_[2]] twoAdicTateModule W.toAffine.Point) = 2 := by
  obtain ⟨b⟩ := elliptic_twoAdicTate_basis W
  simpa using Module.finrank_eq_card_basis (b.baseChange ℚ_[2])

end
end AbcLFunctions
