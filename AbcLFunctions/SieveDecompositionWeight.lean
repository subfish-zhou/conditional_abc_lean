import AbcLFunctions.Curves
import Mathlib.NumberTheory.Harmonic.Bounds

namespace AbcLFunctions
open Finset

/-- Summing the weights of the decomposition n = 2^j a^2 r costs only
a logarithm, uniformly in the finite set of exponent and odd-part indices. -/
theorem sieve_decomposition_weight_bound (x : ℝ) (hx : 1 ≤ x) (S : Finset (ℕ × ℕ))
    (hS : ∀ i ∈ S, 1 ≤ i.2 ∧ (i.2 : ℝ) ≤ x) :
    ∑ i ∈ S, ((2 : ℝ)^(-(i.1:ℝ)/2) * (i.2:ℝ)⁻¹) ≤
      (1-(2 : ℝ)^(-(1:ℝ)/2))⁻¹ * (1+Real.log x) := by
  let z : ℝ := (2:ℝ)^(-(1:ℝ)/2)
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hz' : z < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let J := S.image Prod.fst
  let A := Icc 1 ⌊x⌋₊
  have hsub : S ⊆ J ×ˢ A := by
    intro i hi
    exact mem_product.mpr ⟨mem_image_of_mem _ hi,mem_Icc.mpr ⟨(hS i hi).1,
      Nat.le_floor (hS i hi).2⟩⟩
  have he (i : ℕ × ℕ) : (2:ℝ)^(-(i.1:ℝ)/2) = z^i.1 := by
    dsimp [z]
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have hgeom := (summable_geometric_of_lt_one hz hz').sum_le_tsum J (fun i _ => pow_nonneg hz i)
  rw [tsum_geometric_of_lt_one hz hz'] at hgeom
  have hh : ∑ a ∈ A, (a:ℝ)⁻¹ ≤ 1 + Real.log x := by
    simpa only [A,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
      harmonic_floor_le_one_add_log x hx
  simp_rw [he]
  calc
    _ ≤ ∑ i ∈ J ×ˢ A, z^i.1 * (i.2:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = (∑ j ∈ J, z^j) * ∑ a ∈ A, (a:ℝ)⁻¹ := by rw [sum_product]; simp_rw [← mul_sum]; rw [sum_mul]
    _ ≤ _ := mul_le_mul hgeom hh (by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hz'.le))

end AbcLFunctions
