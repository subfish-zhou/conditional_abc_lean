import AbcLFunctions.AdjointConductor
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! The normalized symmetric-square Euler polynomial of a two-dimensional Frobenius action. -/

namespace AbcLFunctions

open Matrix Polynomial

variable {K : Type*} [CommRing K]

private theorem symmetricSquare_eulerPolynomial_trace_det
    (M : Matrix (Fin 2) (Fin 2) K) (X : K) :
    (1 - X • binarySymmetricSquare M).det =
      (1 - M.det * X) * (1 - (M.trace ^ 2 - 2 * M.det) * X + M.det ^ 2 * X ^ 2) := by
  simp [Matrix.det_fin_three, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_succ,
    binarySymmetricSquare]
  ring

/-- The Euler polynomial on the symmetric square follows from the trace and
determinant of the original two-dimensional Frobenius, including repeated roots. -/
theorem symmetricSquare_eulerPolynomial_of_trace_det
    (M : Matrix (Fin 2) (Fin 2) K) {α β : K}
    (htr : M.trace = α + β) (hdet : M.det = α * β) (X : K) :
    (1 - X • binarySymmetricSquare M).det =
      (1 - α * β * X) * (1 - α ^ 2 * X) * (1 - β ^ 2 * X) := by
  rw [symmetricSquare_eulerPolynomial_trace_det M X, htr, hdet]
  ring

/-- For unitary normalization the determinant is one, giving the paper's
unramified adjoint factor with roots `1`, `α²`, `β²`. -/
theorem normalizedAdjoint_eulerPolynomial_of_trace_det
    (M : Matrix (Fin 2) (Fin 2) K) {α β : K}
    (htr : M.trace = α + β) (hdet : M.det = 1) (hSat : α * β = 1) (X : K) :
    (1 - X • binarySymmetricSquare M).det =
      (1 - X) * (1 - α ^ 2 * X) * (1 - β ^ 2 * X) := by
  rw [symmetricSquare_eulerPolynomial_of_trace_det M htr (hdet.trans hSat.symm), hSat, one_mul]

end AbcLFunctions
