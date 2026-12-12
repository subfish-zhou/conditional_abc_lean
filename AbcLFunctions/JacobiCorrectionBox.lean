import AbcLFunctions.JacobiCorrectionDivisors

namespace AbcLFunctions.HeathBrown
open Finset
open scoped ComplexConjugate
noncomputable section

/-- Each fixed column n has at most τ(n)² possible pairs of divisors (i,s). -/
theorem correctionMass_total {H : ℕ} (cols D S : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n∈cols,0<n ∧ n≤H) :
    ∑ i∈D,∑ s∈S,correctionMass cols a i s ≤ ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
  simp only [correctionMass,sum_filter]
  conv_lhs => arg 2; ext i; rw [sum_comm]
  rw [sum_comm]
  apply sum_le_sum
  intro n hn
  let d := D.filter (·∣n)
  let t := S.filter (·∣n)
  have he (i : ℕ) :
      (∑ s∈S,if i∣n ∧ s∣n then ‖a n‖^2 else 0) = if i∣n then (t.card:ℝ)*‖a n‖^2 else 0 := by
    by_cases h : i∣n
    · simp only [h,true_and,ite_true,←sum_filter,sum_const,nsmul_eq_mul,t]
    · simp [h]
  simp_rw [he]
  rw [←sum_filter,sum_const,nsmul_eq_mul,←mul_assoc]
  change (d.card:ℝ)*t.card*_ ≤ _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [sq]
  have hcard (U : Finset ℕ) : ((U.filter (·∣n)).card:ℝ) ≤ n.divisors.card := by
    exact_mod_cast card_le_card (show U.filter (·∣n) ⊆ n.divisors from
      fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,(hc n hn).1.ne'⟩)
  exact mul_le_mul (hcard D) (hcard S) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The sum over a dyadic pair of divisor intervals costs the square root
of their cardinalities, uniformly over the common Möbius divisor s. -/
theorem correctionMass_box {H : ℕ} (cols D₁ D₂ S : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n∈cols,0<n ∧ n≤H) :
    (∑ s∈S,∑ i∈D₁,∑ j∈D₂,Real.sqrt (correctionMass cols a i s)*Real.sqrt (correctionMass cols a j s)) ≤
      Real.sqrt D₁.card*Real.sqrt D₂.card*∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
  let mass := ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2
  let g (D : Finset ℕ) (s : ℕ) := ∑ i∈D,Real.sqrt (correctionMass cols a i s)
  have hnon (i s : ℕ) : 0≤correctionMass cols a i s :=
    sum_nonneg fun _ _ => sq_nonneg _
  have hmass : 0≤mass := sum_nonneg fun _ _ => by positivity
  have hG (D : Finset ℕ) : ∑ s∈S,(g D s)^2 ≤ (D.card:ℝ)*mass := by
    calc
      _ ≤ ∑ s∈S,(D.card:ℝ)*∑ i∈D,correctionMass cols a i s := by
        apply sum_le_sum
        intro s _
        have h := sq_sum_le_card_mul_sum_sq (s:=D) (f:=fun i => Real.sqrt (correctionMass cols a i s))
        simpa only [g,Real.sq_sqrt (hnon _ _)] using h
      _ ≤ _ := by
        rw [←mul_sum,sum_comm]
        exact mul_le_mul_of_nonneg_left (correctionMass_total cols D S a hc) (Nat.cast_nonneg _)
  calc
    _ = ∑ s∈S,g D₁ s*g D₂ s := by
      apply sum_congr rfl
      intro s _
      simp only [g,sum_mul,mul_sum]
      rw [sum_comm]
    _ ≤ _ := by
      apply (Real.sum_mul_le_sqrt_mul_sqrt S (g D₁) (g D₂)).trans
      apply (mul_le_mul (Real.sqrt_le_sqrt (hG D₁)) (Real.sqrt_le_sqrt (hG D₂))
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
      rw [Real.sqrt_mul (Nat.cast_nonneg D₁.card),Real.sqrt_mul (Nat.cast_nonneg D₂.card)]
      nlinarith only [show Real.sqrt D₁.card*Real.sqrt D₂.card*(Real.sqrt mass)^2=
        Real.sqrt D₁.card*Real.sqrt D₂.card*mass by rw [Real.sq_sqrt hmass]]

/-- Lemma 10 on a divisor box for the correction in Σ₄. The weight may
include the exact Fourier kernel, the reciprocals and either cutoff. -/
theorem correction_divisor_box_bound {H : ℕ} (rows cols D₁ D₂ S : Finset ℕ) (a : ℕ → ℂ)
    (hc : ∀ n∈cols,0<n ∧ n≤H) (c : ℕ → ℕ → ℕ → ℕ → ℂ) {E L₁ L₂ : ℝ}
    (hE : 0≤E) (hL₁ : 0≤L₁) (hL₂ : 0≤L₂)
    (hw : ∀ s∈S, ∀ i∈D₁,∀ j∈D₂,∀ v∈rows,‖c s i j v‖≤E)
    (h₁ : ∀ i∈D₁, ∀ b : ℕ → ℂ, energy rows (quotientColumns cols i) (fun _ => 1) b ≤
      L₁*∑ n∈quotientColumns cols i,‖b n‖^2)
    (h₂ : ∀ j∈D₂, ∀ b : ℕ → ℂ, energy rows (quotientColumns cols j) (fun _ => 1) b ≤
      L₂*∑ n∈quotientColumns cols j,‖b n‖^2) :
    ‖∑ s∈S,∑ i∈D₁,∑ j∈D₂,∑ v∈rows,c s i j v*
        correctionColumn cols a v i s*conj (correctionColumn cols a v j s)‖ ≤
      E*Real.sqrt L₁*Real.sqrt L₂*Real.sqrt D₁.card*Real.sqrt D₂.card*
        ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
  let Z := E*Real.sqrt L₁*Real.sqrt L₂
  have hZ : 0≤Z := by dsimp [Z];positivity
  calc
    _ ≤ ∑ s∈S,∑ i∈D₁,∑ j∈D₂,
        Z*(Real.sqrt (correctionMass cols a i s)*Real.sqrt (correctionMass cols a j s)) := by
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro s hs
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro i hi
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro j hj
      apply (correctionColumn_bilinear_bound rows cols a (fun n hn => (hc n hn).1) i j s (c s i j)
        hE (hw s hs i hi j hj) (h₁ i hi) (h₂ j hj)).trans_eq
      rw [Real.sqrt_mul hL₁,Real.sqrt_mul hL₂]
      dsimp [Z]
      ring
    _ ≤ _ := by
      simp only [←mul_sum]
      have h := correctionMass_box cols D₁ D₂ S a hc
      simp only [←mul_sum] at h
      apply (mul_le_mul_of_nonneg_left h hZ).trans_eq
      dsimp [Z]
      ring

end
end AbcLFunctions.HeathBrown
