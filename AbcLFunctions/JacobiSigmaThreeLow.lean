import AbcLFunctions.JacobiSigmaThreeParabolic

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap
noncomputable section

def sigmaThreeRows (K : ℝ) := (Icc 1 ⌊K⌋₊).filter (fun b => Odd b ∧ Squarefree b)

private def branchMagnitude (i : Bool) : ℤ := if i then 2 else 1

private theorem branch_summable (W : 𝓢(ℝ,ℂ)) {A : ℝ} (hA : 0<A) (q : ℕ)
    {b : ℕ} (hb : 0<b) {α : ℤ} (hα : α≠0) :
    Summable (fun c : ℕ+ => sigmaThreeFrequency W A q (α*b*(c:ℕ)^2)) := by
  apply (sigmaThreeFrequency_summable W hA q).comp_injective
  intro c d he
  have hb' : (b:ℤ)≠0 := Int.natCast_ne_zero.mpr hb.ne'
  have hh := mul_left_cancel₀ (mul_ne_zero hα hb') he
  have hn : (c:ℕ)^2=(d:ℕ)^2 := by exact_mod_cast hh
  exact Subtype.ext (Nat.pow_left_injective (by decide : (2:ℕ)≠0) hn)

/-- Exact finite b-sum of the four signed square-factor branches retained
in the truncated Σ₃ kernel. -/
theorem sigmaThree_low_frequencies (W : 𝓢(ℝ,ℂ)) {A K : ℝ} (hA : 0<A) (hK : 0≤K) (q : ℕ) :
    (∑' h : ℤ,if h≠0 ∧ (frequencyOddPart h.natAbs:ℝ)≤K then sigmaThreeFrequency W A q h else 0) =
      ∑ i : Bool,∑ b∈sigmaThreeRows K,
        (sigmaThreeBranch W A q (if i then 2 else 1) b +
          sigmaThreeBranch W A q (-(if i then 2 else 1)) b) := by
  classical
  let f (h : ℤ) := if h≠0 ∧ (frequencyOddPart h.natAbs:ℝ)≤K then sigmaThreeFrequency W A q h else 0
  have hf : Summable f := by
    apply Summable.of_norm
    apply (sigmaThreeFrequency_summable W hA q).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro h
    dsimp only [f]
    split_ifs <;> simp
  rw [show (∑' h : ℤ,if h≠0 ∧ (frequencyOddPart h.natAbs:ℝ)≤K then sigmaThreeFrequency W A q h else 0) =
    ∑' h,f h from rfl,sigmaThree_signed_frequency_sum f hf (by simp [f]),tsum_fintype]
  apply sum_congr rfl
  intro i _
  let V (b : ℕ) := sigmaThreeBranch W A q (branchMagnitude i) b + sigmaThreeBranch W A q (-(branchMagnitude i)) b
  let g (b : ℕ) := if b∈sigmaThreeRows K then V b else 0
  have hout : ∀ n∉sigmaThreeRows K,g n=0 := fun n hn => ite_eq_right hn
  have hsup : Function.support g ⊆ Set.range (Subtype.val (p:=fun b : ℕ => Odd b ∧ Squarefree b)) := by
    intro n hn
    have hh : n∈sigmaThreeRows K := by by_contra h;exact hn (hout n h)
    exact ⟨⟨n,(mem_filter.mp hh).2⟩,rfl⟩
  calc
    _ = ∑' b : {b : ℕ // Odd b ∧ Squarefree b},g b := by
      apply tsum_congr
      intro b
      have hb := Nat.pos_of_ne_zero b.property.2.ne_zero
      have hmem : b.val∈sigmaThreeRows K ↔ (b.val:ℝ)≤K := by
        simp only [sigmaThreeRows,mem_filter,mem_Icc,Nat.le_floor_iff hK]
        exact ⟨fun h => h.1.2,fun h => ⟨⟨hb,h⟩,b.property⟩⟩
      let k (c : ℕ+) := (if i then 2*b.val else b.val)*(c:ℕ)^2
      have hkp (c : ℕ+) : 0<k c := by dsimp [k];cases i <;> simp <;> positivity
      have hka (c : ℕ+) : (k c:ℤ)=branchMagnitude i*b.val*(c:ℕ)^2 := by
        cases i <;> simp [k,branchMagnitude]
      have hf' (c : ℕ+) :
          f (k c)+f (-(k c:ℤ)) = if (b.val:ℝ)≤K then
            sigmaThreeFrequency W A q (branchMagnitude i*b.val*(c:ℕ)^2) +
              sigmaThreeFrequency W A q ((-branchMagnitude i)*b.val*(c:ℕ)^2) else 0 := by
        have hn : (k c:ℤ)≠0 := Int.natCast_ne_zero.mpr (hkp c).ne'
        have hpart := frequencyOddPart_branch i b.property.1 b.property.2 c.property
        change frequencyOddPart (k c)=b at hpart
        dsimp only [f]
        simp only [hn,ne_eq,not_false_eq_true,neg_eq_zero,Int.natAbs_neg,Int.natAbs_natCast,hpart,true_and]
        split_ifs <;> simp [hka,neg_mul]
      change (∑' c : ℕ+, (f (k c)+f (-(k c:ℤ)))) = g b
      simp_rw [hf']
      by_cases hc : (b.val:ℝ)≤K
      · have hmag : branchMagnitude i≠0 := by cases i <;> decide
        simp only [hc,ite_true,g,hmem.mpr hc,V,sigmaThreeBranch]
        exact (branch_summable W hA q hb hmag).tsum_add (branch_summable W hA q hb (neg_ne_zero.mpr hmag))
      · simp [g,hmem,hc]
    _ = ∑' n : ℕ,g n := Subtype.val_injective.tsum_eq hsup
    _ = _ := (tsum_eq_sum hout).trans (sum_congr rfl fun n hn => ite_eq_left hn)

end
end AbcLFunctions.HeathBrown
