import AbcLFunctions.ResidueEstimate

/-! The fixed line in the symmetric square of the two-dimensional unipotent action. -/

namespace AbcLFunctions

open Matrix

/-- The symmetric square of a nontrivial transvection in characteristic zero
fixes exactly the first coordinate line. This is the linear algebra in the
odd multiplicative reduction case of the symmetric-square conductor. -/
theorem symmetricSquare_transvection_fixed_iff {K : Type*} [Field K] [CharZero K]
    {z : K} (hz : z ≠ 0) (v : Fin 3 → K) :
    (binarySymmetricSquare (!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) K)) *ᵥ v = v ↔
      v 1 = 0 ∧ v 2 = 0 := by
  have hmatrix : binarySymmetricSquare (!![1, z; 0, 1] : Matrix (Fin 2) (Fin 2) K) =
      !![1, 2 * z, z ^ 2; 0, 1, z; 0, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [binarySymmetricSquare]
  rw [hmatrix]
  constructor
  · intro hv
    have h₂ := congrFun hv 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h₂
    simp at h₂
    have hv₂ : v 2 = 0 := h₂.resolve_left hz
    have h₁ := congrFun hv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h₁
    simp [hv₂] at h₁
    have hv₁ : v 1 = 0 := h₁.resolve_left hz
    exact ⟨hv₁, hv₂⟩
  · rintro ⟨h₁, h₂⟩
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h₁, h₂]

end AbcLFunctions
