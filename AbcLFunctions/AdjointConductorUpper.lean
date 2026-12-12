import AbcLFunctions.AdjointConductor
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The symmetric-square Artin conductor is at most the square of the original conductor. -/

open Matrix

namespace AbcLFunctions

variable {K G : Type*} [Field K] [Group G]

/-- The original two-dimensional action in the same basis as the symmetric square. -/
def binaryRepresentation (ρ : G →* Matrix (Fin 2) (Fin 2) K) : Representation K G (Fin 2 → K) where
  toFun g := (ρ g).toLin'
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' g h := by rw [map_mul, Matrix.toLin'_mul]; rfl

private def squareVector (v : Fin 2 → K) : Fin 3 → K := ![v 0 ^ 2, v 0 * v 1, v 1 ^ 2]

private theorem squareVector_mulVec (M : Matrix (Fin 2) (Fin 2) K) (v : Fin 2 → K) :
    binarySymmetricSquare M *ᵥ squareVector v = squareVector (M *ᵥ v) := by
  funext i
  fin_cases i <;>
    simp [binarySymmetricSquare, squareVector, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring

private theorem squareVector_ne_zero {v : Fin 2 → K} (hv : v ≠ 0) : squareVector v ≠ 0 := by
  intro h
  have h₀ : v 0 ^ 2 = 0 := congrFun h 0
  have h₂ : v 1 ^ 2 = 0 := congrFun h 2
  apply hv
  funext i
  fin_cases i
  · by_contra hh
    exact pow_ne_zero 2 hh h₀
  · by_contra hh
    exact pow_ne_zero 2 hh h₂

/-- At each term of the ramification filtration, the codimension of the
fixed vectors in the symmetric square is at most twice the original codimension. -/
theorem binarySymmetricSquare_inertiaDefect_le (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G) :
    inertiaDefect (binarySymmetricSquareRepresentation ρ) I ≤ 2 * inertiaDefect (binaryRepresentation ρ) I := by
  classical
  let W := Representation.invariants ((binaryRepresentation ρ).comp I.subtype)
  let W₂ := Representation.invariants ((binarySymmetricSquareRepresentation ρ).comp I.subtype)
  have hd₂ : Module.finrank K (Fin 2 → K) = 2 := by simp [Module.finrank_fintype_fun_eq_card]
  have hd₃ : Module.finrank K (Fin 3 → K) = 3 := by simp [Module.finrank_fintype_fun_eq_card]
  have hW : Module.finrank K W ≤ 2 := (Submodule.finrank_le W).trans_eq hd₂
  change Module.finrank K (Fin 3 → K) - Module.finrank K W₂ ≤
    2 * (Module.finrank K (Fin 2 → K) - Module.finrank K W)
  rw [hd₂, hd₃]
  by_cases hfull : Module.finrank K W = 2
  · have hTop : W = ⊤ := Submodule.eq_top_of_finrank_eq (hfull.trans hd₂.symm)
    have hρ (g : I) : ρ g = 1 := by
      apply Matrix.toLin'.injective
      apply LinearMap.ext
      intro v
      rw [Matrix.toLin'_one]
      have hv : v ∈ W := hTop.symm ▸ Submodule.mem_top
      exact (Representation.mem_invariants _ v).mp hv g
    have hTop₂ : W₂ = ⊤ := by
      apply top_unique
      intro v _
      apply (Representation.mem_invariants _ v).mpr
      intro g
      change binarySymmetricSquare (ρ g) *ᵥ v = v
      rw [hρ g, (binarySymmetricSquare_eq_one_iff _).mpr (Or.inl rfl), Matrix.one_mulVec]
    rw [hTop₂, finrank_top, hd₃]
    omega
  by_cases hnone : Module.finrank K W = 0
  · omega
  have hnonzero : W ≠ ⊥ := fun h => hnone (Submodule.finrank_eq_zero.mpr h)
  obtain ⟨v, hv, hv₀⟩ := W.ne_bot_iff.mp hnonzero
  have hv₂ : squareVector v ∈ W₂ := by
    apply (Representation.mem_invariants _ _).mpr
    intro g
    have hgv : ρ g *ᵥ v = v := (Representation.mem_invariants _ v).mp hv g
    change binarySymmetricSquare (ρ g) *ᵥ squareVector v = squareVector v
    rw [squareVector_mulVec, hgv]
  have hd : 1 ≤ Module.finrank K W₂ :=
    Submodule.one_le_finrank_iff.mpr (W₂.ne_bot_iff.mpr ⟨_, hv₂, squareVector_ne_zero hv₀⟩)
  omega

/-- The local inequality after weighting a common finite ramification filtration. -/
theorem binarySymmetricSquare_weightedArtinDefect_le {ι : Type*}
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    weightedArtinDefect (binarySymmetricSquareRepresentation ρ) S H w ≤
      2 * weightedArtinDefect (binaryRepresentation ρ) S H w := by
  unfold weightedArtinDefect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := mul_le_mul_of_nonneg_left
    (show (inertiaDefect (binarySymmetricSquareRepresentation ρ) (H i) : ℝ) ≤
      2 * (inertiaDefect (binaryRepresentation ρ) (H i) : ℝ) by
      exact_mod_cast binarySymmetricSquare_inertiaDefect_le ρ (H i)) (hw i hi)
  linarith

/-- The local conductor exponent inequalities give divisibility by `N²`. -/
theorem adjointConductor_dvd_square_of_local_exponents {N Q : ℕ} (hN : N ≠ 0) (hQ : Q ≠ 0)
    (hlocal : ∀ p, p.Prime → Q.factorization p ≤ 2 * N.factorization p) : Q ∣ N ^ 2 := by
  apply (Nat.factorization_le_iff_dvd hQ (pow_ne_zero _ hN)).mp
  intro p
  by_cases hp : p.Prime
  · simpa [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul] using hlocal p hp
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

end AbcLFunctions
