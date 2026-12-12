import AbcLFunctions.FrickeTwistCentralOrder
import Mathlib.Topology.Algebra.Polynomial

namespace AbcLFunctions
open Filter
open scoped Topology
noncomputable section

private theorem weighted_local_lower (E : RationalCurve) (v : RationalEulerPlace)
    (a z : ℂ) (ha : a = 0 ∨ ‖a‖ = 1) (hz : 3/4 ≤ z.re) :
    (1 - (rationalPlacePrime v : ℝ) ^ (1/2 - 3/4 : ℝ)) ^ 2 ≤
    ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
        (a * (rationalPlacePrime v : ℂ)^(-z))‖ := by
  let p := rationalPlacePrime v
  have hp : (1:ℝ) < p := by exact_mod_cast (rationalPlacePrime_prime v).one_lt
  rcases ha with rfl | ha
  · simp only [zero_mul, Polynomial.eval₂_at_zero, rationalPlacePolynomial_coeff_zero, map_one, norm_one]
    have hx : 0 ≤ (p:ℝ)^(1/2 - 3/4 : ℝ) := by positivity
    have hy := Real.rpow_le_one_of_one_le_of_nonpos hp.le (by norm_num : (1/2-3/4:ℝ) ≤ 0)
    change (1-(p:ℝ)^(1/2-3/4:ℝ))^2 ≤ 1
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hy)]
  · have hne : a ≠ 0 := fun h => by simp [h] at ha
    let t := z - Complex.log a / (Real.log p : ℂ)
    have hlC : (Real.log p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.log_pos hp).ne'
    have ht : t.re = z.re := by
      simp only [t, Complex.sub_re, Complex.div_ofReal_re, Complex.log_re, ha, Real.log_one, zero_div, sub_zero]
    have hpC : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (rationalPlacePrime_prime v).ne_zero
    have he : (p:ℂ)^(-t) = a*(p:ℂ)^(-z) := by
      rw [Complex.cpow_def_of_ne_zero hpC, Complex.cpow_def_of_ne_zero hpC,
        ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0:ℝ) ≤ p)]
      rw [show (Real.log p : ℂ)*(-t) = Complex.log a + (Real.log p : ℂ)*(-z) by
        dsimp only [t]; field_simp [hlC]; ring, Complex.exp_add, Complex.exp_log hne]
    exact he ▸ norm_rationalPlacePolynomial_eval_lower_of_hasse finiteFieldHasseBound E v
      (a := 3/4) (by norm_num) (z := t) (ht ▸ hz)

private theorem weighted_factors_bound (E : RationalCurve) (M : ℕ) (A : RationalEulerPlace → ℂ)
    (ha : ∀ v, A v = 0 ∨ ‖A v‖ = 1) :
    ∃ L B : ℝ, 0 < L ∧ ∀ z : ℂ, 3/4 ≤ z.re →
      let V := ∏ v ∈ rationalOmittedPlaces M, (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
                  (A v * (rationalPlacePrime v : ℂ)^(-z))
      L ≤ ‖V‖ ∧ ‖V‖ ≤ B := by
  classical
  let S := rationalOmittedPlaces M
  let f (v : RationalEulerPlace) := (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
  have H (v : RationalEulerPlace) := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    ((rationalPlacePolynomial E v).continuous_eval₂ (Int.castRingHom ℂ)).continuousOn
  let K (v : RationalEulerPlace) := (H v).choose
  let l (v : RationalEulerPlace) := (1 - (rationalPlacePrime v : ℝ)^(1/2 - 3/4 : ℝ))^2
  have hl (v : RationalEulerPlace) : 0 < l v := by
    have hp : (1:ℝ) < rationalPlacePrime v := by exact_mod_cast (rationalPlacePrime_prime v).one_lt
    exact pow_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (by norm_num))) _
  refine ⟨∏ v ∈ S, l v, ∏ v ∈ S, K v, Finset.prod_pos fun v _ => hl v, fun z hz => ?_⟩
  dsimp only
  rw [norm_prod]
  refine ⟨Finset.prod_le_prod₀ (fun v _ => (hl v).le) (fun v _ => weighted_local_lower E v (A v) z (ha v) hz),
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => ?_)⟩
  apply (H v).choose_spec
  rw [Metric.mem_closedBall, dist_zero_right,norm_mul,Complex.norm_natCast_cpow_of_pos (rationalPlacePrime_prime v).pos,
    Complex.neg_re]
  have hv : ‖A v‖ ≤ 1 := by rcases ha v with h|h <;> simp [h]
  exact (mul_le_of_le_one_left (by positivity) hv).trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (rationalPlacePrime_prime v).one_le) (by linarith))

theorem characterOmittedFactors_halfPlane_bounds {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : RationalCurve) (M : ℕ) :
    ∃ L B : ℝ, 0 < L ∧ ∀ z : ℂ, 3/4 ≤ z.re →
      L ≤ ‖characterOmittedFactors χ E M z‖ ∧ ‖characterOmittedFactors χ E M z‖ ≤ B := by
  apply weighted_factors_bound
  intro v
  by_cases h : IsUnit (rationalPlacePrime v : ZMod q)
  · exact Or.inr (χ.unit_norm_eq_one h.unit)
  · exact Or.inl (χ.map_nonunit h)

theorem rationalOmittedPolynomialProduct_halfPlane_bounds (E : RationalCurve) (M : ℕ) :
    ∃ L B : ℝ, 0 < L ∧ ∀ z : ℂ, 3/4 ≤ z.re →
      L ≤ ‖rationalOmittedPolynomialProduct E M z‖ ∧ ‖rationalOmittedPolynomialProduct E M z‖ ≤ B := by
  simpa only [one_mul,rationalOmittedPolynomialProduct] using
    weighted_factors_bound E M (fun _ => 1) (fun _ => Or.inr norm_one)

private theorem weighted_factors_tendsto (E : RationalCurve) (M : ℕ) (A : RationalEulerPlace → ℂ) :
    Tendsto (fun x : ℝ => ∏ v ∈ rationalOmittedPlaces M, (rationalPlacePolynomial E v).eval₂
      (Int.castRingHom ℂ) (A v * (rationalPlacePrime v : ℂ)^(-(x:ℂ)))) atTop (𝓝 1) := by
  have localLimit (v : RationalEulerPlace) :
      Tendsto (fun x : ℝ => (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
        (A v * (rationalPlacePrime v : ℂ)^(-(x:ℂ)))) atTop (𝓝 1) := by
    have hpow : Tendsto (fun x : ℝ => (rationalPlacePrime v : ℂ)^(-(x:ℂ))) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [Complex.norm_natCast_cpow_of_pos (rationalPlacePrime_prime v).pos, Complex.neg_re,
        Complex.ofReal_re]
      exact (tendsto_rpow_atBot_of_base_gt_one _ (by exact_mod_cast (rationalPlacePrime_prime v).one_lt)).comp
        tendsto_neg_atTop_atBot
    have hprod := (tendsto_const_nhds (x := A v)).mul hpow
    rw [mul_zero] at hprod
    have h := ((rationalPlacePolynomial E v).continuous_eval₂ (Int.castRingHom ℂ)).continuousAt.tendsto.comp hprod
    rw [Polynomial.eval₂_at_zero,rationalPlacePolynomial_coeff_zero,map_one] at h
    exact h
  simpa only [Finset.prod_const_one] using
    (tendsto_finsetProd (rationalOmittedPlaces M) (fun v _ => localLimit v))

theorem characterOmittedFactors_tendsto_one {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : RationalCurve) (M : ℕ) :
    Tendsto (fun x : ℝ => characterOmittedFactors χ E M (x:ℂ)) atTop (𝓝 1) :=
  weighted_factors_tendsto E M _

theorem rationalOmittedPolynomialProduct_tendsto_one (E : RationalCurve) (M : ℕ) :
    Tendsto (fun x : ℝ => rationalOmittedPolynomialProduct E M (x:ℂ)) atTop (𝓝 1) := by
  simpa only [one_mul,rationalOmittedPolynomialProduct] using weighted_factors_tendsto E M (fun _ => 1)

end
end AbcLFunctions
