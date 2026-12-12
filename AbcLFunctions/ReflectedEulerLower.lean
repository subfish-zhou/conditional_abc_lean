import AbcLFunctions.CoprimeEulerHalfPlane

namespace AbcLFunctions
open Filter Polynomial
noncomputable section

/-- On the far left real axis every omitted integral Euler polynomial has
modulus at least one. Its constant term is one and each nonconstant polynomial
tends to infinity in modulus along this ray. -/
theorem rationalOmittedPolynomialProduct_left_eventually_one_le (E : RationalCurve) (M : ℕ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ ‖rationalOmittedPolynomialProduct E M (2-(x:ℂ))‖ := by
  let localFactor (v : RationalEulerPlace) (x : ℝ) :=
    (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
      ((rationalPlacePrime v:ℂ)^(-(2-(x:ℂ))))
  have h (v : RationalEulerPlace) : ∀ᶠ x : ℝ in atTop, 1 ≤ ‖localFactor v x‖ := by
    let P := rationalPlacePolynomial E v
    have h₀ : P.coeff 0 = 1 := rationalPlacePolynomial_coeff_zero E v
    by_cases hd : 0 < P.degree
    · have hlead : Int.castRingHom ℂ P.leadingCoeff ≠ 0 := by
        apply Int.cast_ne_zero.mpr
        apply leadingCoeff_ne_zero.mpr
        intro he
        simp [he] at h₀
      have hz : Tendsto (fun x : ℝ => ‖(rationalPlacePrime v:ℂ)^(-(2-(x:ℂ)))‖) atTop atTop := by
        simp only [neg_sub, Complex.norm_natCast_cpow_of_pos (rationalPlacePrime_prime v).pos,
          Complex.sub_re,Complex.ofReal_re]
        change Tendsto (fun x : ℝ => (rationalPlacePrime v:ℝ)^(x-2)) atTop atTop
        exact (tendsto_rpow_atTop_of_base_gt_one _ (by exact_mod_cast (rationalPlacePrime_prime v).one_lt)).comp
          (tendsto_atTop_add_const_right atTop (-2:ℝ) tendsto_id)
      exact (tendsto_abv_eval₂_atTop (Int.castRingHom ℂ) (norm : ℂ → ℝ) P hd hlead hz).eventually_ge_atTop 1
    · have hc := eq_C_of_degree_le_zero (le_of_not_gt hd)
      have hc' : P = 1 := by simpa only [h₀, C_1] using hc
      filter_upwards with x
      change 1 ≤ ‖P.eval₂ _ _‖
      simp [hc']
  filter_upwards [(rationalOmittedPlaces M).eventually_all.mpr (fun v _ => h v)] with x hx
  rw [rationalOmittedPolynomialProduct,norm_prod]
  exact Finset.one_le_prod₀ (fun v hv => hx v hv)

end
end AbcLFunctions
