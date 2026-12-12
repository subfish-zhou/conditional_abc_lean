import AbcLFunctions.FreyTameBound
import AbcLFunctions.FreyWildInertia
import AbcLFunctions.FreyArtinWatkins

namespace AbcLFunctions
noncomputable section

/-- Away from two the wild group fixes the symmetric square. The resulting
conductors at odd places can therefore be measured by the actual tame product. -/
def freyAdjointLevelAtTwo (t : AbcTriple) (e : ℕ) : ℕ :=
  2^e * freyOddBadTameConductor t

private theorem level_bounds (t : AbcTriple) {e K : ℕ} (he : e ≤ K)
    (hN : 36096 < curveAlgorithmicConductor (freyCurve t)) :
    142 ≤ freyAdjointLevelAtTwo t e ∧ freyAdjointLevelAtTwo t e ≤
      (curveAlgorithmicConductor (freyCurve t))^(K+3) := by
  let N := curveAlgorithmicConductor (freyCurve t)
  let T := freyOddBadTameConductor t
  have hdiv := frey_conductor_dvd_two_pow_mul_oddBadTameConductor t
  have hNle : N ≤ 256*T :=
    Nat.le_of_dvd (Nat.mul_pos (by decide) (freyOddBadTameConductor_pos t)) hdiv
  have h₀ : T ≤ freyAdjointLevelAtTwo t e := Nat.le_mul_of_pos_left _ (pow_pos (by decide) _)
  change 36096 < N at hN
  refine ⟨by omega, ?_⟩
  have hT : T ≤ N^3 := Nat.le_of_dvd (pow_pos (Nat.zero_lt_of_lt hN) _)
    (freyOddBadTameConductor_dvd_conductor_cube t)
  change 2^e*T ≤ N^(K+3)
  rw [pow_add]
  exact Nat.mul_le_mul ((Nat.pow_le_pow_right (by decide) he).trans
    (Nat.pow_le_pow_left (by omega : 2 ≤ N) _)) hT

/-- For the main implication the sharp global upper bound Q ≤ N² can be
dispensed with. The dimension bound gives the requisite polynomial comparison
from just a uniform bound on the dyadic exponent. -/
theorem theorem1_3_of_watkins_at_two (F : TateLevelFrickeForms) (K : ℕ)
    (e : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} → ℕ) (he : ∀ t, e t ≤ K)
    (bad : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} → ℕ → List ℂ)
    (hd : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors →
      (bad t p).length ≤ 3)
    (hn : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors →
      ∀ r ∈ bad t p, ‖r‖ ≤ 1)
    (hW : ∀ t, let Q := freyAdjointLevelAtTwo t.val (e t)
      142 ≤ Q → 0.033 / Real.log (Q:ℝ) ≤ ‖F.restoredAdjointValue (freyCurve t.val) (bad t)‖)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  apply theorem1_3_of_eventual_incompleteAdjoint_lower F _ hBSD hLin
  let T := {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}
  let U := {t : T // 36096 < curveAlgorithmicConductor (freyCurve t.val)}
  let N (i : U) := curveAlgorithmicConductor (freyCurve i.val.val)
  let Q (i : U) := freyAdjointLevelAtTwo i.val.val (e i.val)
  let V (i : U) := ‖F.restoredAdjointValue (freyCurve i.val.val) (bad i.val)‖
  let c : ℝ := 0.033 / ((K:ℝ)+3)
  have hc : 0 < c := by dsimp [c]; positivity
  have hN (i : U) : 36096 < N i := i.property
  have hval (i : U) : c / Real.log (N i:ℝ) ≤ V i := by
    obtain ⟨hl,hu⟩ := level_bounds i.val.val (he i.val) i.property
    have h₁ : 1 < (N i:ℝ) := by exact_mod_cast (show 1 < N i by have := hN i; omega)
    have h₂ : 1 < (Q i:ℝ) := by exact_mod_cast (show 1 < Q i from lt_of_lt_of_le (by decide : 1 < 142) hl)
    have hlog : Real.log (Q i:ℝ) ≤ ((K:ℝ)+3) * Real.log (N i:ℝ) := by
      have h := Real.log_le_log (zero_lt_one.trans h₂) (show (Q i:ℝ) ≤ (N i:ℝ)^(K+3) by exact_mod_cast hu)
      simpa only [Real.log_pow, Nat.cast_add, Nat.cast_ofNat] using h
    apply le_trans _ (hW i.val hl)
    rw [div_le_div_iff₀ (Real.log_pos h₁) (Real.log_pos h₂)]
    dsimp only [c]
    calc
      _ ≤ (0.033 / ((K:ℝ)+3)) * (((K:ℝ)+3)*Real.log (N i:ℝ)) := by gcongr
      _ = _ := by field_simp
  -- The finite-Euler-factor estimate only needs a logarithmic scale. Use N
  -- in that estimate after transferring the bound from the genuine odd factors.
  let R : SymmetricSquareLocalData N (fun i => F.incompleteAdjointResidue (freyCurve i.val.val)) :=
    { adjConductor := N, adjValue := V, inverseRoots := fun i => bad i.val
      adjConductor_le := fun i => by have := hN i; nlinarith
      adjValue_pos := fun i => (div_pos hc (Real.log_pos (by exact_mod_cast
        (show 1 < N i by have := hN i; omega)))).trans_le (hval i)
      watkinsBound := ⟨c,hc,fun i _ => hval i⟩
      local_degree := fun i => hd i.val
      local_unit := fun i => hn i.val
      residue_eq := fun i => F.incompleteAdjointResidue_eq_restored _ _ (hn i.val) }
  intro δ hδ
  have hs : ∃ b : ℝ, 0 < b ∧ ∀ i, R.adjConductor i < 142 → b ≤ R.adjValue i := by
    refine ⟨1,zero_lt_one,fun i hi => ?_⟩
    change N i < 142 at hi
    have := hN i
    omega
  obtain ⟨b,hb,h⟩ := R.uniform_lower_of_small_bound hs (fun i => Nat.zero_lt_of_lt (hN i)) δ hδ
  exact ⟨36096,b,hb,fun t hj hlarge => h ⟨⟨t,hj⟩,hlarge⟩⟩

end
end AbcLFunctions
