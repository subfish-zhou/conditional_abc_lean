import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! Normalized Satake parameters from the Hasse point-count inequality. -/

namespace AbcLFunctions

open Complex

/-- The two roots of the normalized Euler quadratic can be chosen as conjugates
on the unit circle, including when the roots coincide. -/
theorem satake_pair_of_hasse {q a : ℝ} (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) :
    ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ ‖β‖ = 1 ∧
      (Real.sqrt q : ℂ) * (α + β) = (a : ℂ) ∧ β = starRingEnd ℂ α := by
  let x := a / (2 * Real.sqrt q)
  have hqroot : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hscale : (2 * Real.sqrt q) ^ 2 = 4 * q := by
    rw [mul_pow, Real.sq_sqrt hq.le]
    ring
  have hx : x ^ 2 ≤ 1 := by
    rw [show x ^ 2 = a ^ 2 / (2 * Real.sqrt q) ^ 2 by simp only [x, div_pow], hscale]
    exact (div_le_one (by positivity)).mpr ha
  let y := Real.sqrt (1 - x ^ 2)
  have hy : y ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hx)
  let α : ℂ := ⟨x, y⟩
  let β : ℂ := starRingEnd ℂ α
  have hsq : normSq α = 1 := by
    rw [normSq_apply]
    change x * x + y * y = 1
    linarith only [hy, pow_two x, pow_two y]
  have hnorm : ‖α‖ = 1 := by
    rw [norm_def, hsq, Real.sqrt_one]
  refine ⟨α, β, ?_, hnorm, by simpa [β] using hnorm, ?_, rfl⟩
  · change α * starRingEnd ℂ α = 1
    rw [mul_conj, hsq, ofReal_one]
  · apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_re, β, conj_re]
      change Real.sqrt q * (x + x) = a
      dsimp [x]
      field_simp
      ring
    · simp [mul_im, β]

end AbcLFunctions
