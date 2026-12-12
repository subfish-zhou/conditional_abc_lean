import AbcLFunctions.EllipticReflection
import AbcLFunctions.HasseSatake

/-! The omitted elliptic Euler polynomials have no zeros on the half-plane
required by the first reflection. -/

namespace AbcLFunctions

private theorem one_sub_norm_le_of_norm_le {z : ℂ} {b : ℝ} (h : ‖z‖ ≤ b) :
    1 - b ≤ ‖1 - z‖ :=
  (sub_le_sub_left h 1).trans (by simpa using norm_sub_norm_le (1 : ℂ) z)

set_option maxHeartbeats 800000 in
theorem norm_rationalPlacePolynomial_eval_lower_of_hasse (hHasse : FiniteFieldHasseBound)
    (E : RationalCurve) (v : RationalEulerPlace) {a : ℝ} (ha : 1 / 2 < a)
    {z : ℂ} (hz : a ≤ z.re) :
    (1 - (rationalPlacePrime v : ℝ) ^ (1 / 2 - a)) ^ 2 ≤
      ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
        ((rationalPlacePrime v : ℂ) ^ (-z))‖ := by
  let p := rationalPlacePrime v
  let u := (p : ℂ) ^ (-z)
  let b : ℝ := (p : ℝ) ^ (1 / 2 - a)
  change (1 - b) ^ 2 ≤ ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ) u‖
  have hp : p.Prime := rationalPlacePrime_prime v
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp₁
  have hb : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp₁ (by linarith)
  have hb₀ : 0 ≤ b := Real.rpow_nonneg hp₀.le _
  have hsquare : (1 - b) ^ 2 ≤ 1 - b := by
    simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right
      (sub_le_self 1 hb₀) (sub_nonneg.mpr hb.le)
  have hu : ‖u‖ ≤ b := by
    rw [show ‖u‖ = _ from Complex.norm_natCast_cpow_of_pos hp.pos (-z), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hp₁.le (by linarith)
  by_cases hgood : rationalPlaceGoodAt E v
  · obtain ⟨α, β, hab, hα, hβ, ht, _⟩ := satake_pair_of_hasse hp₀
      (rationalLFunction_prime_sq_le_of_hasse hHasse E hp)
    let q : ℂ := Real.sqrt p
    have htrace : q * (α + β) = (E.val.LFunction p : ℂ) := by
      simpa only [Complex.ofReal_intCast] using ht
    have hq₂ : q ^ 2 = (p : ℂ) := by
      dsimp only [q]
      rw [← Complex.ofReal_pow, Real.sq_sqrt hp₀.le, Complex.ofReal_natCast]
    have hpoly : rationalPlacePolynomial E v =
        1 - Polynomial.C (E.val.LFunction p) * Polynomial.X +
          Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
      rw [rationalLFunction_prime_of_goodReduction E v hgood]
      unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
      unfold rationalPlaceGoodAt at hgood
      rw [ite_eq_left hgood, rationalPlace_residue_card]
    have hfactor (η : ℂ) (hη : ‖η‖ = 1) : ‖q * η * u‖ ≤ b := by
      rw [norm_mul, norm_mul, hη, mul_one,
        show ‖q‖ = Real.sqrt p from Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        show ‖u‖ = _ from Complex.norm_natCast_cpow_of_pos hp.pos (-z),
        Complex.neg_re, Real.sqrt_eq_rpow, ← Real.rpow_add hp₀]
      exact Real.rpow_le_rpow_of_exponent_le hp₁.le (by linarith)
    rw [hpoly]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_one, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [show 1 - (E.val.LFunction p : ℂ) * u + (p : ℂ) * u ^ 2 =
      (1 - q * α * u) * (1 - q * β * u) by
        rw [← htrace, ← hq₂]
        linear_combination -q ^ 2 * u ^ 2 * hab]
    rw [norm_mul, pow_two]
    exact mul_le_mul (one_sub_norm_le_of_norm_le (hfactor α hα))
      (one_sub_norm_le_of_norm_le (hfactor β hβ)) (sub_nonneg.mpr hb.le) (norm_nonneg _)
  · unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
    unfold rationalPlaceGoodAt at hgood
    rw [ite_eq_right hgood]
    split_ifs <;> simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X]
    · exact hsquare.trans (one_sub_norm_le_of_norm_le hu)
    · have h := one_sub_norm_le_of_norm_le (z := -u) (by simpa only [norm_neg] using hu)
      exact hsquare.trans (by simpa only [sub_neg_eq_add] using h)
    · rw [norm_one]
      exact hsquare.trans (sub_le_self 1 hb₀)

theorem rationalPlacePolynomial_eval_ne_zero_of_hasse (hHasse : FiniteFieldHasseBound)
    (E : RationalCurve) (v : RationalEulerPlace) {z : ℂ} (hz : (1 / 2 : ℝ) < z.re) :
    (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
      ((rationalPlacePrime v : ℂ) ^ (-z)) ≠ 0 := by
  have hp : (1 : ℝ) < rationalPlacePrime v := by
    exact_mod_cast (rationalPlacePrime_prime v).one_lt
  have h := norm_rationalPlacePolynomial_eval_lower_of_hasse hHasse E v hz le_rfl
  have hb := Real.rpow_lt_one_of_one_lt_of_neg hp (sub_neg.mpr hz)
  exact norm_pos_iff.mp ((pow_pos (sub_pos.mpr hb) 2).trans_le h)

theorem rationalOmittedPolynomialProduct_norm_lower_of_hasse (hHasse : FiniteFieldHasseBound)
    (E : RationalCurve) (M : ℕ) {a : ℝ} (ha : 1 / 2 < a) :
    ∃ L : ℝ, 0 < L ∧ ∀ z : ℂ, a ≤ z.re → L ≤ ‖rationalOmittedPolynomialProduct E M z‖ := by
  let L := ∏ v ∈ rationalOmittedPlaces M, (1 - (rationalPlacePrime v : ℝ) ^ (1 / 2 - a)) ^ 2
  refine ⟨L, Finset.prod_pos (fun v _ => ?_), fun z hz => ?_⟩
  · have hp : (1 : ℝ) < rationalPlacePrime v := by
      exact_mod_cast (rationalPlacePrime_prime v).one_lt
    exact pow_pos (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp (sub_neg.mpr ha))) 2
  · rw [rationalOmittedPolynomialProduct, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun v _ =>
      norm_rationalPlacePolynomial_eval_lower_of_hasse hHasse E v ha hz)

theorem rationalOmittedPolynomialProduct_ne_zero_of_hasse (hHasse : FiniteFieldHasseBound)
    (E : RationalCurve) (M : ℕ) {z : ℂ} (hz : (1 / 2 : ℝ) < z.re) :
    rationalOmittedPolynomialProduct E M z ≠ 0 := by
  unfold rationalOmittedPolynomialProduct
  exact Finset.prod_ne_zero_iff.mpr fun v _ => rationalPlacePolynomial_eval_ne_zero_of_hasse hHasse E v hz

/-- No separate nonvanishing assumption on the omitted factors is needed
in the strip in which the first reflection is applied. -/
theorem DirichletInputs.term_reflectA_of_hasse_and_completed
    (hHasse : FiniteFieldHasseBound) {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) (i : ℤ × ℕ) {Q : ℕ}
    (hcond : I.conductor (twistAt E i.1) = Q * i.1.natAbs ^ 2)
    (s w ε : ℂ) (hs : -(1 / 2 : ℝ) < s.re) (hs' : s.re < 1)
    (hFE : rationalCompletedTwist I E i.1 s = ε * rationalCompletedTwist I E i.1 (1 - s)) :
    P.term E s w i = rationalIncompleteReflectionFactor I E i.1 Q ε s *
      P.term E (LocalFactors.reflectA (s, w)).1 (LocalFactors.reflectA (s, w)).2 i := by
  apply P.term_reflectA_of_completed E i hcond s w ε hs hFE
  apply rationalOmittedPolynomialProduct_ne_zero_of_hasse hHasse
  simp
  linarith

end AbcLFunctions
