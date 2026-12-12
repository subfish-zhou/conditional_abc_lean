import AbcLFunctions.GeometricMain
import Mathlib.NumberTheory.ModularForms.Bounds
import Mathlib.NumberTheory.LSeries.SumCoeff

/-! Abel summation for the Rankin series of the elliptic Fourier coefficients. -/

namespace AbcLFunctions

open Complex UpperHalfPlane CongruenceSubgroup Filter Asymptotics MeasureTheory
open scoped MatrixGroups ModularForm Topology

noncomputable section

/-- The Fourier coefficients of the attached curve, with any Euler deletions,
satisfy the weight-two cusp-form mean-square bound. -/
theorem TateLevelFrickeForms.rankin_square_partial_sums (F : TateLevelFrickeForms)
    (E : RationalCurve) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n,
      if k.Coprime M then ‖(E.val.LFunction k : ℂ)‖ ^ 2 else 0) ≤ C * (n : ℝ)^2 := by
  let : NeZero (curveAlgorithmicConductor E) := ⟨curveAlgorithmicConductor_ne_zero E⟩
  have hper : (1 : ℝ) ∈ (Gamma0 (curveAlgorithmicConductor E) :
    Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  obtain ⟨C,hC⟩ := CuspFormClass.exists_sum_range_norm_sq_qExpansion_coeff_le_of_mem_strictPeriods
    (k := 2) (F.form E) one_pos hper
  refine ⟨4 * max 0 C, by positivity, fun n => ?_⟩
  cases n with
  | zero => simp
  | succ n =>
    have hn : 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    calc
      _ ≤ ∑ k ∈ Finset.Icc 1 (n+1), ‖(qExpansion 1 (F.form E)).coeff k‖^2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [F.coeff_eq]
        split <;> first | exact le_rfl | positivity
      _ ≤ ∑ k ∈ Finset.range (n+2), ‖(qExpansion 1 (F.form E)).coeff k‖^2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => Finset.mem_range.mpr (by
          have := (Finset.mem_Icc.mp hk).2
          omega))
        exact fun _ _ _ => sq_nonneg _
      _ ≤ C * ((n+2 : ℕ) : ℝ)^2 := hC _
      _ ≤ (max 0 C) * ((n+2 : ℕ) : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ _ := by
        rw [show (n+2 : ℕ) = (n+1)+1 by omega, Nat.cast_add_one]
        nlinarith [mul_nonneg (le_max_left 0 C) (show 0 ≤ (3*((n+1 : ℕ) : ℝ)+1)*(((n+1 : ℕ) : ℝ)-1) by positivity)]

/-- A quadratic bound for positive coefficient sums gives a simple-pole bound
with explicit dependence on the real parameter. -/
theorem rankin_square_dirichlet_bound (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, a k ≤ C * (n : ℝ)^2)
    {s : ℝ} (hs : 2 < s) : ‖LSeries (fun n => (a n : ℂ)) (s : ℂ)‖ ≤ s * C / (s-2) := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, a k) =O[atTop] fun n => (n:ℝ)^(2:ℝ) := by
    apply isBigO_of_le' (c := C)
    intro n
    simpa [Real.rpow_two, abs_of_nonneg (Finset.sum_nonneg (fun i (_ : i ∈ Finset.Icc 1 n) => ha i))] using hA n
  rw [LSeries_eq_mul_integral_of_nonneg a (by norm_num : (0:ℝ) ≤ 2)
    (show 2 < (s : ℂ).re from hs) hO ha, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hi : IntegrableOn (fun t : ℝ => C * t ^ (1-s)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : 1-s < -1) zero_lt_one).const_mul _
  have hb : ‖∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, (a k : ℂ)) *
      (t : ℂ)^(-((s : ℂ)+1))‖ ≤ ∫ t in Set.Ioi (1 : ℝ), C * t ^ (1-s) := by
    apply norm_integral_le_of_norm_le hi
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards with t (ht : 1 < t)
    have ht₀ : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg (fun i _ => ha i)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht₀]
    simp only [neg_re, add_re, ofReal_re, one_re]
    calc
      _ ≤ C * t^2 * t^(-(s+1)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht₀.le _)
        exact (hA _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le ht₀.le) _) hC)
      _ = _ := by rw [mul_assoc, ← Real.rpow_natCast t 2, ← Real.rpow_add ht₀]; congr 2; norm_num; ring
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : 1 - s < -1) zero_lt_one, Real.one_rpow] at hb
  calc
    _ ≤ s * (C * (-1 / (1 - s + 1))) := mul_le_mul_of_nonneg_left hb (by linarith)
    _ = _ := by rw [show 1-s+1 = -(s-2) by ring, neg_div_neg_eq]; ring

end
end AbcLFunctions
