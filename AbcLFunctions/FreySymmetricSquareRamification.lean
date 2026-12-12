import AbcLFunctions.TateScalarExtension
import AbcLFunctions.FreyTateInertia
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace AbcLFunctions
open WeierstrassCurve.Affine
open scoped TensorProduct Pointwise
noncomputable section

/-- The rational two-adic Tate module obtained by extending scalars from Z₂ to Q₂. -/
abbrev rationalTwoAdicTate (A : Type*) [AddCommGroup A] :=
  ℚ_[2] ⊗[ℤ_[2]] twoAdicTateModule A

/-- The map of symmetric algebras induced by an endomorphism of the geometric point group. -/
def twoAdicTateSymmetricMap {A : Type*} [AddCommGroup A] (f : A →+ A) :
    SymmetricAlgebra ℚ_[2] (rationalTwoAdicTate A) →ₐ[ℚ_[2]]
      SymmetricAlgebra ℚ_[2] (rationalTwoAdicTate A) :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι _ _) ∘ₗ ((twoAdicTateLinearMap f).baseChange ℚ_[2]))

/-- Degree two inside the symmetric algebra on the rational Tate module. -/
def twoAdicTateSymmetricSquare (A : Type*) [AddCommGroup A] :
    Submodule ℚ_[2] (SymmetricAlgebra ℚ_[2] (rationalTwoAdicTate A)) :=
  (LinearMap.range (SymmetricAlgebra.ι ℚ_[2] (rationalTwoAdicTate A)))^2

private theorem symm_ι_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    Function.Injective (SymmetricAlgebra.ι K V) := by
  intro x y h
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff K (x-y)).mp
  intro f
  have he := congrArg (SymmetricAlgebra.lift f) h
  simpa only [map_sub,sub_eq_zero,SymmetricAlgebra.lift_ι_apply] using he

/-- A vector moved modulo both signs has a square moved by the induced rational action. -/
theorem twoAdicTate_symmetricSquare_moved {A : Type*} [AddCommGroup A] (f : A →+ A)
    (s : twoAdicTateModule A) (hpos : twoAdicTateMap f s ≠ s)
    (hneg : twoAdicTateMap f s ≠ -s) :
    ∃ v ∈ twoAdicTateSymmetricSquare A, twoAdicTateSymmetricMap f v ≠ v := by
  let V := rationalTwoAdicTate A
  let i := SymmetricAlgebra.ι ℚ_[2] V
  let j := TensorProduct.mk ℤ_[2] ℚ_[2] (twoAdicTateModule A) 1
  refine ⟨(i (j s))^2,?_,?_⟩
  · change _ ∈ (LinearMap.range i)^2
    rw [sq,sq]
    exact Submodule.mul_mem_mul ⟨_,rfl⟩ ⟨_,rfl⟩
  · intro he
    change (SymmetricAlgebra.lift _ _) = _ at he
    rw [map_pow,SymmetricAlgebra.lift_ι_apply] at he
    change (i (j (twoAdicTateMap f s)))^2 = (i (j s))^2 at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact hpos (twoAdicTate_scalar_extension_injective A (symm_ι_injective h))
    · rw [←map_neg,←map_neg] at h
      exact hneg (twoAdicTate_scalar_extension_injective A (symm_ι_injective h))

open Classical in
/-- At each odd bad prime the actual symmetric square of the rational Frey Tate
module is ramified, witnessed by an absolute inertia element and a degree-two tensor. -/
theorem frey_rationalTate_symmetricSquare_ramified (t : AbcTriple) (p : ℕ) [Fact p.Prime]
    (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c) :
    ∃ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
      padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p] ∧
      ∃ v ∈ twoAdicTateSymmetricSquare ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point,
        twoAdicTateSymmetricMap (Point.map g.toAlgHom) v ≠ v := by
  obtain ⟨g,s,hg,h₁,h₂⟩ := frey_twoAdicTate_inertia_nonscalar t p hp₂ hbad
  exact ⟨g,hg,twoAdicTate_symmetricSquare_moved _ s h₁ h₂⟩

open Classical in
/-- Every absolute inertia element fixes every vector in the degree-two symmetric power. -/
def FreyTateSymmetricSquareUnramified (t : AbcTriple) (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
    padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p] →
    ∀ v ∈ twoAdicTateSymmetricSquare ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point,
      twoAdicTateSymmetricMap (Point.map g.toAlgHom) v = v

/-- Unramifiedness off Q implies the odd bad support of the Frey curve divides Q. -/
theorem frey_odd_bad_prime_dvd_of_unramified_outside (t : AbcTriple) (Q : ℕ)
    (hunr : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ¬q ∣ Q → FreyTateSymmetricSquareUnramified t q)
    (p : ℕ) (hp : p.Prime) (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c) : p ∣ Q := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g,hg,v,hv,hm⟩ := frey_rationalTate_symmetricSquare_ramified t p hp₂ hbad
  exact by_contra (fun h => hm (hunr p hp₂ h g hg v hv))

theorem frey_odd_bad_product_dvd_of_unramified_outside (t : AbcTriple) (Q : ℕ)
    (hunr : ∀ (q : ℕ) [Fact q.Prime], q ≠ 2 → ¬q ∣ Q → FreyTateSymmetricSquareUnramified t q) :
    ∏ p ∈ (t.a*t.b*t.c).primeFactors.erase 2, p ∣ Q := by
  apply Finset.prod_primes_dvd
  · intro p hp
    exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2)
  · intro p hp
    obtain ⟨hp₂,hp'⟩ := Finset.mem_erase.mp hp
    exact frey_odd_bad_prime_dvd_of_unramified_outside t Q hunr p
      (Nat.prime_of_mem_primeFactors hp') hp₂ (Nat.dvd_of_mem_primeFactors hp')

end
end AbcLFunctions
