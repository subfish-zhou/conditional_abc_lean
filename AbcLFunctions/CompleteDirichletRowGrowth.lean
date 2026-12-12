import AbcLFunctions.DirichletRowGrowth
import AbcLFunctions.ZetaVerticalGrowth

open Complex Set
open scoped BigOperators

namespace AbcLFunctions.DirichletSide

private theorem LFunctionTrivChar₁_modOne (w : ℂ) :
    DirichletCharacter.LFunctionTrivChar₁ 1 w = riemannZeta₁ w := by
  by_cases hw : w = 1
  · simp [hw]
  rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw,
    DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq,
    riemannZeta_eq_inv_sub_mul hw, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hw), one_mul]

/-- Pole-cleared Euler-truncated primitive quadratic L-functions grow
polynomially in the level and height on the full vertical strip. -/
theorem regularizedIncompleteL_verticalStrip (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → ∀ w : ℂ, |w.re| ≤ A →
      ‖regularizedIncompleteL χ S w‖ ≤ C * (q : ℝ) ^ (2 * A + 3) * (1 + ‖w‖) ^ k := by
  obtain ⟨C, hC, k, hbound⟩ := regularizedIncompleteL_verticalStrip_nonprincipal S hS hA
  obtain ⟨Z, hZ, j, hZeta⟩ := norm_riemannZeta₁_le_verticalStrip A
  let U := ∏ p ∈ S, (1 + (p : ℝ) ^ A)
  have hU : 0 ≤ U := Finset.prod_nonneg fun _ _ => by positivity
  have hbase (w : ℂ) : 1 ≤ 1 + ‖w‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine ⟨C + Z * U, by positivity, max k j, fun q inst χ hprim hquad w hw => ?_⟩
  let _ := inst
  by_cases hχ : χ = 1
  · have he : q = 1 := hprim.symm.trans ((χ.eq_one_iff_conductor_eq_one).mp hχ)
    subst q
    have hEuler : ‖omittedEuler χ S w‖ ≤ U := by
      simpa only [neg_neg, U] using omittedEuler_norm_le_vertical χ S hS (abs_le.mp hw).1
    rw [regularizedIncompleteL, ite_eq_left hχ, LFunctionTrivChar₁_modOne, norm_mul,
      Nat.cast_one, Real.one_rpow, mul_one]
    calc
      _ ≤ (Z * (1 + ‖w‖) ^ j) * U := mul_le_mul (hZeta w hw) hEuler (norm_nonneg _) (by positivity)
      _ = Z * U * (1 + ‖w‖) ^ j := by ring
      _ ≤ _ := mul_le_mul (le_add_of_nonneg_left hC)
        (pow_le_pow_right₀ (hbase w) (le_max_right k j)) (by positivity) (by positivity)
  exact (hbound q χ hprim hquad hχ w hw).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg hZ hU)) (by positivity))
    (pow_le_pow_right₀ (hbase w) (le_max_left k j)) (by positivity) (by positivity))

/-- The polynomial vertical bound for the pole-cleared actual w row in
Lemma 2.1. A single summable majorant works at every height after division
by the displayed polynomial in `‖w‖`. -/
theorem regularizedWRow_verticalStrip_majorant_of_support {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hprim : ∀ n, n ≠ 0 → c n ≠ 0 → (χ n).IsPrimitive)
    (hquad : ∀ n, n ≠ 0 → c n ≠ 0 → (χ n).IsQuadratic)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {Q A : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hlevel : ∀ n, n ≠ 0 → (q n : ℝ) ≤ Q * (n : ℝ)) :
    ∃ F : ℕ → ℝ, Summable F ∧ ∃ k : ℕ, ∀ n (s w : ℂ), 6 * A + 20 ≤ s.re → |w.re| ≤ A →
      ‖@regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w‖ ≤ F n * (1 + ‖w‖) ^ k := by
  obtain ⟨C, hC, k, hbound⟩ := regularizedIncompleteL_verticalStrip S hS hA
  let B := 2 * A + 3
  let D := C * Q ^ B
  let F := fun n : ℕ => D * (1 / (n : ℝ) ^ (2 : ℕ))
  have hB : 0 ≤ B := by dsimp [B]; linarith
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : Summable F := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left D
  refine ⟨F, hF, k, fun n s w hs hw => ?_⟩
  by_cases hn : n = 0
  · simp [regularizedWRow, hn, F]
  by_cases hcn : c n = 0
  · simp only [regularizedWRow, ite_eq_right hn, hcn, zero_mul, norm_zero]
    dsimp [F]
    positivity
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn₀ : (0 : ℝ) < n := zero_lt_one.trans_le hn₁
  have hL : ‖@regularizedIncompleteL (q n) (hq n) (χ n) S w‖ ≤
      D * (n : ℝ) ^ B * (1 + ‖w‖) ^ k := by
    let _ := hq n
    refine (hbound (q n) (χ n) (hprim n hn hcn) (hquad n hn hcn) w hw).trans ?_
    have hnq : (q n : ℝ) ^ B ≤ (Q * (n : ℝ)) ^ B :=
      Real.rpow_le_rpow (by positivity) (hlevel n hn) hB
    calc
      _ ≤ C * (Q * (n : ℝ)) ^ B * (1 + ‖w‖) ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnq hC) (by positivity)
      _ = _ := by rw [Real.mul_rpow hQ hn₀.le]; dsimp [D]; ring
  have hCorrection := norm_wCorrection_le α β ψ hA hn (hα n hcn) (hβ n hcn) (abs_le.mp hw).1
  simp only [regularizedWRow, ite_eq_right hn, norm_mul, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), neg_re]
  calc
    _ ≤ (D * (n : ℝ) ^ B * (1 + ‖w‖) ^ k * (n : ℝ) ^ (4 * A + 15)) * (n : ℝ) ^ (-s.re) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul _ hCorrection (norm_nonneg _) (by positivity)
      exact (mul_le_mul (hc n) hL (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = D * (n : ℝ) ^ (B + (4 * A + 15) - s.re) * (1 + ‖w‖) ^ k := by
      rw [sub_eq_add_neg, Real.rpow_add hn₀ (B + (4 * A + 15)), Real.rpow_add hn₀ B (4 * A + 15)]
      ring
    _ ≤ _ := by
      dsimp [F]
      rw [show 1 / (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (-2 : ℝ) by
        rw [Real.rpow_neg hn₀.le, Real.rpow_two, one_div]]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn₁ (by dsimp [B]; linarith)) hD

/-- The regularized row sum itself has polynomial growth in the entire
vertical strip, including at the removed pole. -/
theorem regularizedWRow_tsum_verticalStrip_of_support {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hprim : ∀ n, n ≠ 0 → c n ≠ 0 → (χ n).IsPrimitive)
    (hquad : ∀ n, n ≠ 0 → c n ≠ 0 → (χ n).IsQuadratic)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {Q A : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (hlevel : ∀ n, n ≠ 0 → (q n : ℝ) ≤ Q * (n : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s w : ℂ, 6 * A + 20 ≤ s.re → |w.re| ≤ A →
      let row := fun n => @regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w
      Summable row ∧ ‖∑' n, row n‖ ≤ C * (1 + ‖w‖) ^ k := by
  obtain ⟨F, hF, k, hbound⟩ := regularizedWRow_verticalStrip_majorant_of_support α β ψ q hq χ S hS c hc
    hprim hquad hα hβ hQ hA hlevel
  have hF₀ (n : ℕ) : 0 ≤ F n := by
    have hb := hbound n ((6 * A + 20 : ℝ) : ℂ) 0 (by simp) (by simpa using hA)
    exact (norm_nonneg _).trans (by simpa using hb)
  refine ⟨∑' n, F n, tsum_nonneg hF₀, k, fun s w hs hw => ?_⟩
  let row := fun n => @regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w
  have hmajor := hF.mul_right ((1 + ‖w‖) ^ k)
  have hsum : Summable (fun n => ‖row n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun n => hbound n s w hs hw) hmajor
  exact ⟨hsum.of_norm, (norm_tsum_le_tsum_norm hsum).trans
    ((hsum.tsum_le_tsum (fun n => hbound n s w hs hw) hmajor).trans_eq tsum_mul_right)⟩

end AbcLFunctions.DirichletSide
