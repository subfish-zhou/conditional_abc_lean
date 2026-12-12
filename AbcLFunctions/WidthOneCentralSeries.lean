import AbcLFunctions.CentralFourierTail
import TauCeti.NumberTheory.ModularForms.LFunction.FunctionalEquation

/-! Central values for weight-two forms on the width-one group of a character twist. -/

open Complex UpperHalfPlane TauCeti Set MeasureTheory
open scoped ModularForm MatrixGroups

namespace AbcLFunctions

noncomputable section

/-- A weight-two Fricke eigenform has root number minus its Fricke eigenvalue.
The positive scale M of the involution may be different from the level of the group. -/
theorem widthOne_centralValue_eq_smoothed_series
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic]
    (f : CuspForm Γ 2) (hw : Γ.strictWidthInfty = 1) {M : ℕ} [NeZero M]
    (η : ℂ) (hη : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeGL ℝ M = η • (f : ℍ → ℂ))
    (ha : ∀ n : ℕ, n ≠ 0 → ‖(qExpansion 1 f).coeff n‖ ≤ (n : ℝ) ^ 3) :
    ModularForm.L (by decide : (0 : ℤ) < 2) f 1 = (1 - η) * ∑' n : ℕ,
      (qExpansion 1 f).coeff n / n *
        (Real.exp (-(2 * Real.pi / Real.sqrt M) * n) : ℝ) := by
  let Q := Real.sqrt M
  let r := 2 * Real.pi / Q
  let A (t : ℝ) := resToImagAxis (f : ℍ → ℂ) (t / Q)
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by exact_mod_cast NeZero.pos M)
  have hr : 0 < r := div_pos (mul_pos (by norm_num) Real.pi_pos) hQ
  have htA (t : ℝ) (ht : 0 < t) : A t = f (ofComplex (Complex.I * (↑(Q⁻¹ * t) : ℂ))) := by
    have hy := div_pos ht hQ
    dsimp only [A]
    rw [resToImagAxis_of_pos _ hy, ← div_eq_inv_mul,
      ofComplex_apply_of_im_pos (by simpa using hy)]
  have hC : MellinConvergent A 1 := by
    have h := ((CuspForm.isStrongFEPair (by decide : (0 : ℤ) < 2) f).hasMellin 1).1
    have h' := (MellinConvergent.comp_mul_left (a := Q⁻¹) (inv_pos.mpr hQ)).mpr h
    exact h'.congr_fun (fun t ht => by rw [htA t ht]; rfl) measurableSet_Ioi
  let tail := (Ioi (1 : ℝ)).indicator A
  let lower := (Ioo (0 : ℝ) 1).indicator A
  let upper := (Ici (1 : ℝ)).indicator A
  have hpart (T : Set ℝ) (hT : MeasurableSet T) : MellinConvergent (T.indicator A) 1 := by
    unfold MellinConvergent at hC ⊢
    rw [← Set.indicator_smul]
    exact hC.indicator hT
  have hsum : mellin A 1 = mellin upper 1 + mellin lower 1 := by
    rw [← (hasMellin_add (hpart _ measurableSet_Ici) (hpart _ measurableSet_Ioo)).2]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    by_cases h1 : 1 ≤ t
    · simp [h1, not_lt.mpr h1]
    · simp [h1, lt_of_not_ge h1, show 0 < t from ht]
  have hflip : mellin lower 1 = -η * mellin tail 1 := by
    have hreflect : mellin lower 1 =
        mellin (fun t : ℝ => (-η) • ((t : ℂ) ^ (-(2 : ℂ)) • tail t⁻¹)) 1 := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
      have ht' : 0 < t := ht
      by_cases h1 : 1 ≤ t
      · have hi := not_lt.mpr (inv_le_one_of_one_le₀ h1)
        simp [tail, lower, hi, not_lt.mpr h1]
      · have hi := (one_lt_inv₀ ht').mpr (lt_of_not_ge h1)
        simp only [lower, tail, Set.indicator_of_mem
          (show t ∈ Ioo (0 : ℝ) 1 from ⟨ht', lt_of_not_ge h1⟩),
          Set.indicator_of_mem (show t⁻¹ ∈ Ioi (1 : ℝ) from hi),
          sub_self, cpow_zero, smul_eq_mul, one_mul]
        have hh := resToImagAxis_slash_frickeGL (N := M) (k := 2) (f : ℍ → ℂ) (inv_pos.mpr ht')
        rw [hη, resToImagAxis_smul] at hh
        have hi2 : Complex.I ^ (-(2 : ℤ)) = -1 := by norm_num [zpow_neg, I_sq]
        simp only [sub_self, zpow_zero, one_mul, hi2, one_div, inv_inv, Pi.smul_apply,
          smul_eq_mul, Complex.ofReal_inv, inv_zpow, zpow_neg, inv_inv] at hh
        change η * A t⁻¹ = -1 * (t : ℂ) ^ (2 : ℕ) * A t at hh
        change A t = -η * ((t : ℂ) ^ (-(2 : ℂ)) * A t⁻¹)
        rw [cpow_neg, show (t : ℂ) ^ (2 : ℂ) = (t : ℂ) ^ (2 : ℕ) from cpow_natCast _ 2]
        have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht'.ne'
        calc
          A t = -(η * A t⁻¹) / (t : ℂ)^(2 : ℕ) := by
            rw [eq_div_iff (pow_ne_zero 2 htC), hh]
            ring
          _ = _ := by ring
    rw [hreflect, mellin_const_smul, mellin_cpow_smul, mellin_comp_inv]
    norm_num
  have hperiod : mellin A 1 = (1 - η) * ∫ t in Ioi (1 : ℝ), A t := by
    rw [hsum, hflip]
    simp only [upper, tail, mellin, sub_self, cpow_zero, one_smul,
      setIntegral_indicator measurableSet_Ici, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (show Ici (1 : ℝ) ⊆ Ioi 0 from Ici_subset_Ioi.mpr zero_lt_one),
      inter_eq_right.mpr (Ioi_subset_Ioi zero_le_one), integral_Ici_eq_integral_Ioi]
    ring
  have htail := hasSum_scaled_cusp_period_of_period_one f
    (hw ▸ Γ.strictWidthInfty_mem_strictPeriods) ha hQ
  have hSum : HasSum (fun n : ℕ => (qExpansion 1 f).coeff n / n *
      (Real.exp (-r * n) : ℝ)) ((r : ℂ) * ∫ t in Ioi (1 : ℝ), A t) := by
    refine (htail.mul_left (r : ℂ)).congr_fun (fun n => ?_)
    change _ / (n : ℂ) * (Real.exp (-r * n) : ℝ) =
      (r : ℂ) * (_ / ((r : ℂ) * n) * (Real.exp (-r * n) : ℝ))
    by_cases hn : n = 0
    · simp [hn]
    · have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hr' : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
      field_simp
  have hscale : (M : ℂ) ^ ((1 : ℂ) / 2) = (Q : ℂ) := by
    dsimp [Q]
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast
    rfl
  have hcomp := CuspForm.frickeCompletedL_eq_cpow_mul_Λ f (M.toPNat (NeZero.pos M))
    (by decide : (0 : ℤ) < 2) 1
  change mellin A 1 = (M : ℂ) ^ ((1 : ℂ) / 2) * ModularForm.Λ _ f 1 at hcomp
  rw [hperiod, hscale] at hcomp
  rw [ModularForm.L_apply_of_ne_zero _ f one_ne_zero, Gammaℂ_one, hSum.tsum_eq]
  have hQc := ofReal_ne_zero.mpr hQ.ne'
  have hπ := ofReal_ne_zero.mpr Real.pi_ne_zero
  dsimp [r]
  push_cast
  field_simp
  linear_combination -hcomp

end
end AbcLFunctions
