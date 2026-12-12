import AbcLFunctions.FreySymmetricSquareRamification
import AbcLFunctions.EllipticTateGenerators
import AbcLFunctions.FreyWatkinsThreshold
import Mathlib.RingTheory.Finiteness.Subalgebra

namespace AbcLFunctions
open WeierstrassCurve.Affine
open scoped TensorProduct Pointwise
noncomputable section
open Classical

abbrev freyGeometricPoints (t : AbcTriple) (p : ℕ) [Fact p.Prime] :=
  ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point

/-- Absolute inertia invariants inside the actual degree-two symmetric power. -/
def freySymmetricSquareInertiaInvariants (t : AbcTriple) (p : ℕ) [Fact p.Prime] :
    Submodule ℚ_[2] (twoAdicTateSymmetricSquare (freyGeometricPoints t p)) where
  carrier := {v | ∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p),
    padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p] →
      twoAdicTateSymmetricMap (Point.map g.toAlgHom) v.val = v.val}
  zero_mem' := fun g _ => map_zero (twoAdicTateSymmetricMap (Point.map g.toAlgHom))
  add_mem' := fun hx hy g hg => by rw [Submodule.coe_add,map_add,hx g hg,hy g hg]
  smul_mem' := fun a _ hx g hg => by rw [Submodule.coe_smul_of_tower,map_smul,hx g hg]

/-- Tame Artin contribution, defined as the dimension of the quotient
of the rational symmetric square by its absolute inertia invariants. -/
def freySymmetricSquareTameExponent (t : AbcTriple) (p : ℕ) [Fact p.Prime] : ℕ :=
  Module.finrank ℚ_[2] (_ ⧸ freySymmetricSquareInertiaInvariants t p)

theorem freySymmetricSquare_finite (t : AbcTriple) (p : ℕ) [Fact p.Prime] :
    Module.Finite ℚ_[2] (twoAdicTateSymmetricSquare (freyGeometricPoints t p)) := by
  let W := (freyCurve t).val.baseChange (PadicAlgCl p)
  let : (freyCurve t).val.IsElliptic := (freyCurve t).property
  have : Module.Finite ℤ_[2] (twoAdicTateModule (freyGeometricPoints t p)) := elliptic_twoAdicTate_finite W
  rw [Module.Finite.iff_fg]
  exact Submodule.FG.pow (Submodule.fg_range _) 2

theorem freySymmetricSquareTameExponent_pos (t : AbcTriple) (p : ℕ) [Fact p.Prime]
    (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c) : 0 < freySymmetricSquareTameExponent t p := by
  let S := twoAdicTateSymmetricSquare (freyGeometricPoints t p)
  let I := freySymmetricSquareInertiaInvariants t p
  have : Module.Finite ℚ_[2] S := freySymmetricSquare_finite t p
  obtain ⟨g,hg,v,hv,hmove⟩ := frey_rationalTate_symmetricSquare_ramified t p hp₂ hbad
  let x : S := ⟨v,hv⟩
  have hx : (Submodule.Quotient.mk x : S ⧸ I) ≠ 0 := fun h =>
    hmove ((Submodule.Quotient.mk_eq_zero I).mp h g hg)
  exact (Module.finrank_pos_iff_of_free ℚ_[2] (S ⧸ I)).mpr ⟨_,0,hx⟩

/-- The product of the true tame factors at the odd primes dividing the Frey discriminant. -/
def freyOddBadTameConductor (t : AbcTriple) : ℕ :=
  ∏ p ∈ (t.a*t.b*t.c).primeFactors.erase 2,
    if hp : p.Prime then have : Fact p.Prime := ⟨hp⟩; p^freySymmetricSquareTameExponent t p else 1

theorem freyOddBadTameConductor_pos (t : AbcTriple) : 0 < freyOddBadTameConductor t := by
  apply Finset.prod_pos
  intro p hp
  have h := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  simp only [dite_eq_left h]
  exact pow_pos h.pos _

theorem frey_odd_bad_prime_dvd_tameConductor (t : AbcTriple) (p : ℕ) (hp : p.Prime)
    (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c) : p ∣ freyOddBadTameConductor t := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : t.a*t.b*t.c ≠ 0 := (Nat.mul_pos (Nat.mul_pos t.a_pos t.b_pos) t.c_pos).ne'
  have hm : p ∈ (t.a*t.b*t.c).primeFactors.erase 2 := Finset.mem_erase.mpr
    ⟨hp₂,Nat.mem_primeFactors.mpr ⟨hp,hbad,hn⟩⟩
  apply dvd_trans (dvd_pow_self p (freySymmetricSquareTameExponent_pos t p hp₂ hbad).ne')
  simpa only [freyOddBadTameConductor,dite_eq_left hp] using Finset.dvd_prod_of_mem
    (fun q => if h : q.Prime then have : Fact q.Prime := ⟨h⟩; q^freySymmetricSquareTameExponent t q else 1) hm

/-- An unconditional comparison to the finite product of actual odd tame factors. -/
theorem frey_conductor_dvd_two_pow_mul_oddBadTameConductor (t : AbcTriple) :
    curveAlgorithmicConductor (freyCurve t) ∣ 2^8*freyOddBadTameConductor t := by
  exact frey_conductor_dvd_of_odd_bad_support t (freyOddBadTameConductor_pos t).ne'
    (frey_odd_bad_prime_dvd_tameConductor t)

end
end AbcLFunctions
