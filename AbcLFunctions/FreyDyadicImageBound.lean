import AbcLFunctions.FreyDyadicWildRestriction
import AbcLFunctions.PrimeAdicTateGenerators
import AbcLFunctions.FreyTameBound

namespace AbcLFunctions
open Classical
open scoped TensorProduct Pointwise
noncomputable section

/-- Two integral generators span the rational Tate space after scalar extension. -/
private theorem rationalTate_spanning_pair (t : AbcTriple) :
    let V := ℚ_[3] ⊗[ℤ_[3]] primeAdicTateModule 3 (freyGeometricPoints t 2)
    ∃ u v : V, ∀ w : V, ∃ a b : ℚ_[3], w = a • u + b • v := by
  intro V
  let : (freyCurve t).val.IsElliptic := (freyCurve t).property
  let W := (freyCurve t).val.baseChange (PadicAlgCl 2)
  obtain ⟨u,v,h⟩ := elliptic_primeAdicTate_two_generators (q := 3) W
  let U : V := (1 : ℚ_[3]) ⊗ₜ[ℤ_[3]] u
  let S : V := (1 : ℚ_[3]) ⊗ₜ[ℤ_[3]] v
  refine ⟨U,S,fun w => ?_⟩
  induction w using TensorProduct.inductionOn with
  | tmul a x =>
    obtain ⟨b,c,hx⟩ := h x
    refine ⟨b • a,c • a,?_⟩
    rw [hx,TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    exact congrArg₂ (· + ·) (TensorProduct.tmul_eq_smul_one_tmul (R := ℤ_[3]) (b • a) u)
      (TensorProduct.tmul_eq_smul_one_tmul (R := ℤ_[3]) (c • a) v)
  | add x y hx hy =>
    obtain ⟨a,b,rfl⟩ := hx
    obtain ⟨c,d,rfl⟩ := hy
    exact ⟨a+c,b+d,by simp only [add_smul]; abel⟩

/-- Dimension bound for the actual rational symmetric square used in the dyadic conductor. -/
theorem freyDyadicSymmetricSquare_finrank_le_three (t : AbcTriple) :
    Module.finrank ℚ_[3] (quadraticTensors ℚ_[3]
      (ℚ_[3] ⊗[ℤ_[3]] primeAdicTateModule 3 (freyGeometricPoints t 2))) ≤ 3 := by
  obtain ⟨u,v,h⟩ := rationalTate_spanning_pair t
  exact symmetric_square_rank_le_three_of_spanning_pair u v h

/-- Explicit bound on the finite lower-numbered sum for the geometric symmetric
square on the image of wild inertia inside Gal(Q₂(E[3])/Q₂). -/
theorem freyDyadicSymmetricSquare_imageSwanSum_le (t : AbcTriple) :
    ∑' j : ℕ, freyDyadicImageSwanTerm t (freyDyadicFiniteWildSymmetricSquare t) j ≤ 858 := by
  have hd := freyDyadicSymmetricSquare_finrank_le_three t
  refine (freyDyadicImageSwanSum_le t (freyDyadicFiniteWildSymmetricSquare t)).trans ?_
  exact_mod_cast Nat.mul_le_mul_left 286 hd

end
end AbcLFunctions
