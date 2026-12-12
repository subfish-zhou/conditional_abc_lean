import AbcLFunctions.Remark42SUnits

namespace AbcLFunctions
open Finset
noncomputable section

/-- Both signs of the squarefree rank-zero twists in the sum of Remark 4.2. -/
def remark42RankZeroTwists (I : CurveInvariants) (E : RationalCurve) (Y : ℝ) : Finset ℤ := by
  classical
  exact (Icc (-(⌈Y⌉ : ℤ)) ⌈Y⌉).filter fun d =>
    TwistAdmissible (I.conductor E) d ∧ (d.natAbs : ℝ) < Y ∧ Finite (twistAt E d).val.toAffine.Point

theorem mem_remark42RankZeroTwists {I : CurveInvariants} {E : RationalCurve} {Y : ℝ} {d : ℤ} :
    d ∈ remark42RankZeroTwists I E Y ↔
      TwistAdmissible (I.conductor E) d ∧ (d.natAbs : ℝ) < Y ∧ Finite (twistAt E d).val.toAffine.Point := by
  classical
  rw [remark42RankZeroTwists,mem_filter]
  refine ⟨And.right, fun h => ⟨mem_Icc.mpr ?_, h⟩⟩
  have hle : (d.natAbs : ℤ) ≤ ⌈Y⌉ := by
    apply (Int.cast_le (R := ℝ)).mp
    simpa only [Int.cast_natCast] using h.2.1.le.trans (Int.le_ceil Y)
  rw [Int.natCast_natAbs] at hle
  exact abs_le.mp hle

/-- The bound on arbitrary finite subsets is equivalent to the single sum in
TeX lines 1101–1106, by nonnegativity of Sha orders. -/
theorem remark42_averageSha_iff_paperSum (I : CurveInvariants) (u : ℝ) :
    Remark42AverageSha I u ↔
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∀ t : AbcTriple, let E := freyCurve t
      let N := (I.conductor E : ℝ)
      let Y := N^u
      ∑ d ∈ remark42RankZeroTwists I E Y, (I.shaOrder (twistAt E d) : ℝ) ≤
        A * N^(1/2+δ) * Y^(3/2:ℝ) := by
  constructor
  · intro h δ hδ
    obtain ⟨A,hA,hbound⟩ := h δ hδ
    exact ⟨A,hA,fun t => hbound t _ fun _ hd => mem_remark42RankZeroTwists.mp hd⟩
  · intro h δ hδ
    obtain ⟨A,hA,hbound⟩ := h δ hδ
    refine ⟨A,hA,fun t s hsub => le_trans ?_ (hbound t)⟩
    exact sum_le_sum_of_subset_of_nonneg (fun d hd => mem_remark42RankZeroTwists.mpr (hsub d hd))
      (fun _ _ _ => Nat.cast_nonneg _)

end
end AbcLFunctions
