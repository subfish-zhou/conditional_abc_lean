import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic

/-! The polynomial gamma-ratio bound used in conjugating the elliptic
functional equation. The beta integral gives a bound without using Stirling. -/

open MeasureTheory Set Complex
open scoped BigOperators ComplexConjugate

namespace AbcLFunctions

private theorem beta_norm_le_realParts (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖betaIntegral u v‖ ≤
      ∫ x : ℝ in 0..1, ‖(x : ℂ) ^ ((u.re : ℂ) - 1) *
        (1 - (x : ℂ)) ^ ((v.re : ℂ) - 1)‖ := by
  unfold betaIntegral
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
  · exact (betaIntegral_convergent hu hv).norm
  · exact (betaIntegral_convergent (by simpa using hu) (by simpa using hv)).norm
  · intro x hx
    have hx₀ : 0 < x := hx.1
    have hx₁ : 0 < 1 - x := sub_pos.mpr hx.2
    have hbase : 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by
      push_cast
      rfl
    exact le_of_eq (by
      simp only [norm_mul, hbase, norm_cpow_eq_rpow_re_of_pos hx₀,
        norm_cpow_eq_rpow_re_of_pos hx₁, sub_re, one_re, ofReal_re])

/-- Uniformly on the line `Re z = x > 0`, the ratio `Γ(z+a)/Γ(z)` has
quadratic polynomial growth for `0 ≤ a < 2`. -/
theorem gamma_shift_ratio_bound {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (ha₂ : a < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, z.re = x →
      ‖Gamma (z + (a : ℂ)) / Gamma z‖ ≤ C * ‖z‖ * ‖z + 1‖ := by
  let v : ℂ := ((2 - a : ℝ) : ℂ)
  let R : ℝ := ∫ t : ℝ in 0..1,
    ‖(t : ℂ) ^ (((x + a : ℝ) : ℂ) - 1) * (1 - (t : ℂ)) ^ (v - 1)‖
  have hR : 0 ≤ R := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _)
  have hv : 0 < v.re := by simpa [v] using sub_pos.mpr ha₂
  refine ⟨R / ‖Gamma v‖, div_nonneg hR (norm_nonneg _), fun z hz => ?_⟩
  let u : ℂ := z + (a : ℂ)
  have huRe : u.re = x + a := by simp [u, hz]
  have hu : 0 < u.re := by rw [huRe]; positivity
  have hz₀ : 0 < z.re := hz.symm ▸ hx
  have hz₁ : 0 < (z + 1).re := by rw [add_re, one_re]; positivity
  have hz' : z ≠ 0 := fun h => by simp [h] at hz₀
  have hz₁' : z + 1 ≠ 0 := fun h => by simp [h] at hz₁
  have hGammaZ := Gamma_ne_zero_of_re_pos hz₀
  have hGammaV := Gamma_ne_zero_of_re_pos hv
  have huv : u + v = z + 1 + 1 := by
    dsimp [u, v]
    push_cast
    ring
  have hΓ : Gamma (u + v) = (z + 1) * z * Gamma z := by
    rw [huv, Gamma_add_one _ hz₁', Gamma_add_one _ hz']
    ring
  have hr : Gamma u / Gamma z = betaIntegral u v / Gamma v * z * (z + 1) := by
    rw [betaIntegral_eq_Gamma_mul_div u v hu hv, hΓ]
    field_simp
  have hbeta : ‖betaIntegral u v‖ ≤ R := by
    simpa only [huRe, Complex.ofReal_re, R, v] using beta_norm_le_realParts u v hu hv
  change ‖Gamma u / Gamma z‖ ≤ _
  rw [hr, norm_mul, norm_mul, norm_div]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hbeta (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)

theorem beta_norm_bound_of_re_ge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : ℂ, a ≤ u.re → b ≤ v.re → ‖betaIntegral u v‖ ≤ C := by
  let majorant : ℝ → ℝ := fun x =>
    ‖(x : ℂ) ^ ((a : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)‖
  refine ⟨∫ x : ℝ in 0..1, majorant x,
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => norm_nonneg _), ?_⟩
  intro u v hu hv
  have hu' := ha.trans_le hu
  have hv' := hb.trans_le hv
  refine (beta_norm_le_realParts u v hu' hv').trans ?_
  apply intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
  · exact (betaIntegral_convergent (by simpa using hu') (by simpa using hv')).norm
  · exact (betaIntegral_convergent (by simpa using ha) (by simpa using hb)).norm
  · intro x hx
    have hcast : (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    dsimp only [majorant]
    simp only [norm_mul, hcast, norm_cpow_eq_rpow_re_of_pos hx.1,
      norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re, ofReal_re]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith))
      (Real.rpow_le_rpow_of_exponent_ge hx' (by linarith [hx.1]) (by linarith))
      (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx.1.le _)

theorem inv_gamma_eq_prod_mul_inv_shift (z : ℂ) (k : ℕ) :
    (Gamma z)⁻¹ = (∏ j ∈ Finset.range k, (z + (j : ℂ))) * (Gamma (z + k))⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + k),
      Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, mul_assoc]

/-- A uniform polynomial bound for `Γ(u)/Γ(v)` on bounded real strips with
equal imaginary parts, when the numerator stays in the open right half-plane.
The reciprocal Gamma recurrence treats all denominator zeros directly. -/
theorem gamma_ratio_bound_on_equal_height {a A B : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ u v : ℂ,
      a ≤ u.re → u.re ≤ A → |v.re| ≤ B → u.im = v.im →
      ‖Gamma u / Gamma v‖ ≤ C * (1 + ‖v‖) ^ k := by
  obtain ⟨k, hk⟩ := exists_nat_ge (A + B + 1)
  obtain ⟨C₀, hC₀, hBeta⟩ := beta_norm_bound_of_re_ge ha (zero_lt_one : (0 : ℝ) < 1)
  let J := Icc (1 : ℝ) (B + k - a)
  let f : ℝ → ℝ := fun x => ‖(Gamma (x : ℂ))⁻¹‖
  have hf : Continuous f :=
    (differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal).norm
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc.image hf).bddAbove
  have hbound_f (x : ℝ) (hx : x ∈ J) : f x ≤ max C₁ 0 :=
    (hC₁ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  refine ⟨C₀ * max C₁ 0 * ((k : ℝ) + 1) ^ k, by positivity, k,
    fun u v hu huA hv huv => ?_⟩
  let t : ℝ := v.re + k - u.re
  have ht : t ∈ J := ⟨by dsimp [t]; linarith [(abs_le.mp hv).1],
    by dsimp [t]; linarith [(abs_le.mp hv).2]⟩
  have htr : 0 < (t : ℂ).re := by simpa using zero_lt_one.trans_le ht.1
  have hsum : u + (t : ℂ) = v + k := by
    apply Complex.ext
    · simp [t]
    · simpa using huv
  have hratio : Gamma u * (Gamma (v + k))⁻¹ = betaIntegral u (t : ℂ) * (Gamma (t : ℂ))⁻¹ := by
    rw [betaIntegral_eq_Gamma_mul_div _ _ (ha.trans_le hu) htr, hsum]
    have htγ := Gamma_ne_zero_of_re_pos htr
    rw [div_eq_mul_inv]
    calc
      _ = Gamma u * (Gamma (v + k))⁻¹ * (Gamma (t : ℂ) * (Gamma (t : ℂ))⁻¹) := by
        rw [mul_inv_cancel₀ htγ, mul_one]
      _ = _ := by ring
  have hgamma : ‖Gamma u * (Gamma (v + k))⁻¹‖ ≤ C₀ * max C₁ 0 := by
    rw [hratio, norm_mul]
    exact mul_le_mul (hBeta u (t : ℂ) hu (by simpa using ht.1)) (hbound_f t ht)
      (norm_nonneg _) hC₀
  have hprod : ‖∏ j ∈ Finset.range k, (v + (j : ℂ))‖ ≤
      (((k : ℝ) + 1) * (1 + ‖v‖)) ^ k := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _j ∈ Finset.range k, ((k : ℝ) + 1) * (1 + ‖v‖) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j hj
        have hjk : (j : ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hj).le
        refine (norm_add_le _ _).trans ?_
        rw [Complex.norm_natCast]
        nlinarith [norm_nonneg v, Nat.cast_nonneg (α := ℝ) k]
      _ = _ := by simp
  rw [div_eq_mul_inv, inv_gamma_eq_prod_mul_inv_shift v k,
    show Gamma u * ((∏ j ∈ Finset.range k, (v + (j : ℂ))) * (Gamma (v + k))⁻¹) =
      (Gamma u * (Gamma (v + k))⁻¹) * (∏ j ∈ Finset.range k, (v + (j : ℂ))) by ring,
    norm_mul]
  exact (mul_le_mul hgamma hprod (norm_nonneg _) (by positivity)).trans_eq (by
    rw [mul_pow]; ring)

/-- Conjugating the numerator allows opposite imaginary parts, the form in
the reflection multipliers. -/
theorem gamma_ratio_bound_on_opposite_height {a A B : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ u v : ℂ,
      a ≤ u.re → u.re ≤ A → |v.re| ≤ B → u.im = -v.im →
      ‖Gamma u / Gamma v‖ ≤ C * (1 + ‖v‖) ^ k := by
  obtain ⟨C, hC, k, h⟩ := gamma_ratio_bound_on_equal_height (A := A) (B := B) ha
  refine ⟨C, hC, k, fun u v hu huA hv him => ?_⟩
  have h' := h (conj u) v (by simpa using hu) (by simpa using huA) hv (by simp [him])
  simpa only [norm_div, Gamma_conj, norm_conj] using h'

/-- The bound for the real Archimedean factor used by the Dirichlet
reflection matrix. -/
theorem gammaReal_ratio_bound_on_opposite_height {a A B : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ u v : ℂ,
      a ≤ u.re → u.re ≤ A → |v.re| ≤ B → u.im = -v.im →
      ‖Gammaℝ u / Gammaℝ v‖ ≤ C * (1 + ‖v‖) ^ k := by
  obtain ⟨C, hC, k, hbound⟩ := gamma_ratio_bound_on_opposite_height
    (A := A / 2) (B := B / 2) (show 0 < a / 2 by positivity)
  let P := Real.pi ^ (|B| + 1)
  have hP : 0 ≤ P := Real.rpow_nonneg Real.pi_pos.le _
  refine ⟨P * C, by positivity, k, fun u v hu huA hv him => ?_⟩
  have hratio := hbound (u / 2) (v / 2)
    (by rw [div_ofNat_re]; linarith) (by rw [div_ofNat_re]; linarith)
    (by rw [div_ofNat_re, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith)
    (by rw [div_ofNat_im, div_ofNat_im, him, neg_div])
  have hpower : ‖((Real.pi : ℂ) ^ (-u / 2))‖ / ‖((Real.pi : ℂ) ^ (-v / 2))‖ ≤ P := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      ← Real.rpow_sub Real.pi_pos, div_ofNat_re, div_ofNat_re, neg_re, neg_re]
    apply Real.rpow_le_rpow_of_exponent_le (show 1 ≤ Real.pi from by linarith [Real.pi_gt_three])
    linarith [(abs_le.mp hv).2, le_abs_self B, abs_nonneg B]
  have hsize : ‖v / (2 : ℂ)‖ ≤ ‖v‖ := by
    rw [norm_div]
    exact div_le_self (norm_nonneg _) (by norm_num)
  rw [norm_div] at hratio
  rw [Gammaℝ_def, Gammaℝ_def, norm_div, norm_mul, norm_mul, ← div_mul_div_comm]
  refine (mul_le_mul hpower hratio (by positivity) hP).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hsize 1) _) (mul_nonneg hP hC)

end AbcLFunctions
