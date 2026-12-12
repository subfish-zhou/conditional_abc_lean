import AbcLFunctions.DoubleDirichlet

namespace AbcLFunctions

/-- For small smoothing scales the index set in (3.6) is empty, since
the positive integer |d| m² must be strictly smaller than 2X. -/
theorem smoothedIndices_eq_empty_of_le_half (N : ℕ) {X : ℝ} (hX : X ≤ 1/2) :
    smoothedIndices N X = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hidx, hcut⟩ := mem_smoothedIndices_iff.mp hi
  have hd : (1 : ℝ) ≤ i.1.natAbs := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hidx.1.1)
  have hm : (1 : ℝ) ≤ i.2 := by exact_mod_cast hidx.2.1
  have hsize : (1 : ℝ) ≤ (i.1.natAbs : ℝ) * (i.2 : ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ hm)
  linarith

/-- On the positive-moment scales used after (3.11), a weight of positive
mass attains at least the moment divided by the bound for the total mass. -/
theorem exists_weighted_value_ge_moment_div {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    {B : ℝ} (hB : 0 < B) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : ∑ i ∈ s, w i ≤ B) (hpos : 0 < ∑ i ∈ s, w i * v i) :
    ∃ i ∈ s, 0 < w i ∧ (∑ j ∈ s, w j * v j) / B ≤ v i := by
  apply exists_pos_weight_of_moment_ge s w v hw hmass (div_pos hpos hB)
  · exact mul_pos hB (div_pos hpos hB)
  · rw [mul_comm B, div_mul_cancel₀ _ hB.ne']

end AbcLFunctions
