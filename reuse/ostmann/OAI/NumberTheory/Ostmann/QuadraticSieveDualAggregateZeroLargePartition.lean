import OAI.NumberTheory.Ostmann.QuadraticSieveDualAggregateBoundaryBlocks
import OAI.NumberTheory.Ostmann.QuadraticSieveDualAggregateDyadic
import OAI.NumberTheory.Ostmann.QuadraticSieveDualAggregateNormBlocks

namespace OAI

namespace Ostmann.QuadraticSieve

theorem dual_zero_large_partition_bound (K N : ℕ) (hN : 0<N)
    (F : ℕ → ℕ → ℂ) (B : ℝ)
    (hfirst : ∀ j ∈ Finset.range (Nat.log 2 K+1),
      ‖∑ v ∈ binarySquarefreeRows K j, F 1 v‖≤B)
    (hblocks : ∀ j ∈ Finset.range (Nat.log 2 K+1),
      ∀ k ∈ Finset.range (Nat.log 2 (N^2)+1),
        ‖∑ d ∈ Finset.Ioc (2^k) (2*2^k), ∑ v ∈ binarySquarefreeRows K j,
          if d≤N^2 then F d v else 0‖≤B) :
    ‖∑ v ∈ oddSquarefreeUpTo K, ∑ d ∈ Finset.Icc 1 (N^2), F d v‖ ≤
      (Nat.log 2 K+1:ℕ)*(Nat.log 2 (N^2)+2:ℕ)*B := by
  have hrow (j : ℕ) (hj : j ∈ Finset.range (Nat.log 2 K+1)) :
      ‖∑ v ∈ binarySquarefreeRows K j, ∑ d ∈ Finset.Icc 1 (N^2), F d v‖ ≤
        ((Nat.log 2 (N^2)+2 : ℕ) : ℝ) * B := by
    rw [Finset.sum_comm]
    apply norm_sum_Icc_one_le_boundary_dyadic (N^2) (pow_pos hN 2)
      (fun d => ∑ v ∈ binarySquarefreeRows K j, F d v) B (hfirst j hj)
    intro k hk
    simpa only [aggregateDivisorBlock, Finset.sum_filter, Finset.sum_ite_irrel,
      Finset.sum_const_zero] using hblocks j hj k hk
  rw [sum_oddSquarefree_eq_dyadic]
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum hrow).trans_eq (by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, mul_assoc])

end Ostmann.QuadraticSieve

end OAI
