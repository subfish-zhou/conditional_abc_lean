import AbcLFunctions.EllipticReflectionGrowth
import AbcLFunctions.HasseSatakeVerified
import AbcLFunctions.EulerBounds

/-! The conductor-uniform degree-two Euler-product loss on the left line of (3.18). -/

namespace AbcLFunctions

open Complex
open scoped BigOperators

private theorem outer_place_numerator (E : RationalCurve) (v : RationalEulerPlace)
    (z : ℂ) (hz : z.re = -(1/4)) :
    ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
       ((rationalPlacePrime v:ℂ)^(-z))‖ ≤ 4*(rationalPlacePrime v:ℝ)^(3/2:ℝ) := by
  let p := rationalPlacePrime v
  let u := (p:ℂ)^(-z)
  have hp := rationalPlacePrime_prime v
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_lt.le
  have hp₀ := zero_lt_one.trans_le hp₁
  have hu : ‖u‖ = (p:ℝ)^(1/4:ℝ) := by
    rw [show ‖u‖ = _ from Complex.norm_natCast_cpow_of_pos hp.pos (-z), neg_re, hz, neg_neg]
  let P := (p:ℝ)^(3/2:ℝ)
  have hP : 1 ≤ P := Real.one_le_rpow hp₁ (by norm_num)
  have huP : ‖u‖ ≤ P := hu.trans_le (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num))
  change ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ) u‖ ≤ 4*P
  by_cases hg : rationalPlaceGoodAt E v
  · have hpoly : rationalPlacePolynomial E v =
        1 - Polynomial.C (E.val.LFunction p)*Polynomial.X +
          Polynomial.C (p:ℤ)*Polynomial.X^2 := by
      rw [rationalLFunction_prime_of_goodReduction E v hg]
      unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
      unfold rationalPlaceGoodAt at hg
      rw [ite_eq_left hg, rationalPlace_residue_card]
    have htrace : ‖(E.val.LFunction p:ℂ)‖ ≤ 2*Real.sqrt p := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [rationalLFunction_prime_sq_le E hp, Real.sq_sqrt hp₀.le,
        sq_abs ((E.val.LFunction p):ℝ), abs_nonneg ((E.val.LFunction p):ℝ), Real.sqrt_nonneg (p:ℝ)]
    have hlin : ‖(E.val.LFunction p:ℂ)*u‖ ≤ 2*P := by
      rw [norm_mul, hu]
      apply (mul_le_mul_of_nonneg_right htrace (by positivity)).trans
      rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hp₀]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)) (by norm_num)
    have hquad : ‖(p:ℂ)*u^2‖ = P := by
      rw [norm_mul, norm_natCast, norm_pow, hu, ← Real.rpow_mul_natCast hp₀.le]
      nth_rw 1 [← Real.rpow_one (p:ℝ)]
      rw [← Real.rpow_add hp₀]
      norm_num [P]
    rw [hpoly]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_one,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_pow, Int.coe_castRingHom, Int.cast_natCast]
    have h1 := norm_sub_le (1:ℂ) ((E.val.LFunction p:ℂ)*u)
    rw [norm_one] at h1
    exact (norm_add_le _ _).trans (by linarith)
  · unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
    unfold rationalPlaceGoodAt at hg
    rw [ite_eq_right hg]
    split_ifs <;> simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub,
      Polynomial.eval₂_one, Polynomial.eval₂_X]
    · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    · exact (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    · rw [norm_one]; linarith

/-- Both numerator and denominator evaluate Mathlib's actual local polynomial,
with the arithmetic shift by one half. -/
theorem rationalPlace_outer_ratio_bound (E : RationalCurve) (v : RationalEulerPlace)
    (w : ℂ) (hw : w.re = -(3/4)) :
    let f := fun z : ℂ => (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
      ((rationalPlacePrime v:ℂ)^(-z))
    ‖f (w+1/2) / f (1-w+1/2)‖ ≤ 16*(rationalPlacePrime v:ℝ)^(3/2:ℝ) := by
  dsimp only
  have hz : (w+1/2).re = -(1/4) := by simp [hw]; norm_num
  have hz' : (9/4:ℝ) ≤ (1-w+1/2).re := by simp [hw]; norm_num
  have hd := norm_rationalPlacePolynomial_eval_lower_of_hasse finiteFieldHasseBound E v
    (a := 9/4) (by norm_num) hz'
  have h₂ : (2:ℝ) ≤ rationalPlacePrime v := by exact_mod_cast (rationalPlacePrime_prime v).two_le
  have hm : (rationalPlacePrime v:ℝ)^(1/2-9/4:ℝ) ≤ 1/2 := by
    calc
      _ ≤ (rationalPlacePrime v:ℝ)^(-1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ ≤ _ := by rw [Real.rpow_neg_one]; simpa using inv_anti₀ (by norm_num : (0:ℝ)<2) h₂
  have hquarter : (1/4:ℝ) ≤ (1-(rationalPlacePrime v:ℝ)^(1/2-9/4:ℝ))^2 := by
    have h := sq_le_sq' (by linarith : -(1-(rationalPlacePrime v:ℝ)^(1/2-9/4:ℝ)) ≤ 1/2)
      (by linarith : (1/2:ℝ) ≤ 1-(rationalPlacePrime v:ℝ)^(1/2-9/4:ℝ))
    norm_num at h ⊢
    linarith
  rw [norm_div]
  exact (div_le_div₀ (by positivity) (outer_place_numerator E v _ hz)
    (by norm_num : (0:ℝ)<1/4) (hquarter.trans hd)).trans_eq (by ring)

/-- The finite elliptic Euler quotient costs at most a power (3/2+δ)
of the integer supporting the omitted primes, uniformly in every curve. -/
theorem rationalOmittedPolynomialProduct_outer_ratio_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (M : ℕ), 0 < M → ∀ (E : RationalCurve) (w : ℂ),
      w.re = -(3/4) →
      ‖rationalOmittedPolynomialProduct E M (w+1/2) /
        rationalOmittedPolynomialProduct E M (1-w+1/2)‖ ≤ K*(M:ℝ)^(3/2+δ) := by
  classical
  obtain ⟨c,hc,h⟩ := primeFactorProduct_lower (b := 16) hδ (by norm_num)
  refine ⟨c⁻¹, inv_pos.mpr hc, fun M hM E w hw => ?_⟩
  have hM₀ : (0:ℝ) < M := Nat.cast_pos.mpr hM
  have hb := h M hM M.primeFactors (fun _ hp => hp) (fun _ => (16:ℝ)⁻¹) (by simp)
  have hc16 : (16:ℝ)^M.primeFactors.card ≤ c⁻¹*(M:ℝ)^δ := by
    rw [Finset.prod_const] at hb
    have hinv := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hM₀ _)) hb
    rw [inv_pow, inv_inv, mul_inv_rev, Real.rpow_neg hM₀.le, inv_inv, mul_comm] at hinv
    exact hinv
  have himage : (rationalOmittedPlaces M).image rationalPlacePrime = M.primeFactors := by
    ext p
    constructor
    · rintro hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact mem_rationalOmittedPlaces.mp hv
    · intro hp
      obtain ⟨v,rfl⟩ := rationalPlacePrime_cover p (Nat.prime_of_mem_primeFactors hp)
      exact Finset.mem_image.mpr ⟨v,mem_rationalOmittedPlaces.mpr hp,rfl⟩
  have hp : (∏ p ∈ M.primeFactors, (p:ℝ)) ≤ M := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  have hprod : (∏ p ∈ M.primeFactors, (p:ℝ)^(3/2:ℝ)) ≤ (M:ℝ)^(3/2:ℝ) := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    exact Real.rpow_le_rpow (Finset.prod_nonneg fun p _ => Nat.cast_nonneg p) hp (by norm_num)
  rw [rationalOmittedPolynomialProduct, rationalOmittedPolynomialProduct, ← Finset.prod_div_distrib, norm_prod]
  calc
    _ ≤ ∏ v ∈ rationalOmittedPlaces M, 16*(rationalPlacePrime v:ℝ)^(3/2:ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun v _ => rationalPlace_outer_ratio_bound E v w hw)
    _ = ∏ p ∈ M.primeFactors, 16*(p:ℝ)^(3/2:ℝ) := by
      rw [← himage, Finset.prod_image rationalPlacePrime_injective.injOn]
    _ = (16:ℝ)^M.primeFactors.card * ∏ p ∈ M.primeFactors, (p:ℝ)^(3/2:ℝ) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ (c⁻¹*(M:ℝ)^δ) * (M:ℝ)^(3/2:ℝ) :=
      mul_le_mul hc16 hprod (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_add hM₀]; ring

/-- All factors in the elliptic multiplier, with the two conductor powers
kept separate. The polynomial degree in height is independent of the curve. -/
theorem rationalIncompleteReflectionFactor_outer_uniform {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (I : CurveInvariants) (E : RationalCurve)
      (d : ℤ) (Q : ℕ), 0 < Q → ∀ (ε w : ℂ), ‖ε‖ ≤ 1 → w.re = -(3/4) →
      ‖rationalIncompleteReflectionFactor I E d Q ε w‖ ≤
        C*(Q:ℝ)^(5/4:ℝ)*(2*(I.conductor E:ℝ))^(3/2+δ)*(1+|w.im|)^k := by
  obtain ⟨K,hK,hEuler⟩ := rationalOmittedPolynomialProduct_outer_ratio_uniform hδ
  obtain ⟨B,hB,k,hGamma⟩ := ellipticGammaFactor_reflection_strip_bound
    (a := -(3/4)) (b := -(3/4)) (by norm_num)
  refine ⟨(B+1)*K,by positivity,k,fun I E d Q hQ ε w hε hw => ?_⟩
  have hg := hGamma w (by rw [hw]; exact ⟨le_rfl,le_rfl⟩)
  have he := hEuler (2*I.conductor E) (Nat.mul_pos (by decide) (I.conductor_pos E)) (twistAt E d) w hw
  rw [Nat.cast_mul,Nat.cast_ofNat] at he
  have hpow : ‖(Q:ℂ)^((1/2:ℂ)-w)‖ = (Q:ℝ)^(5/4:ℝ) := by
    rw [norm_natCast_cpow_of_pos hQ,sub_re,div_ofNat_re,one_re,hw]
    norm_num
  simp only [rationalIncompleteReflectionFactor,norm_mul,hpow]
  calc
    _ ≤ ((Q:ℝ)^(5/4:ℝ)*1)*(B*(1+|w.im|)^k)*(K*(2*(I.conductor E:ℝ))^(3/2+δ)) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hε (by positivity))
        hg (norm_nonneg _) (by positivity)) he (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      have h := mul_nonneg
        (show 0 ≤ K*(Q:ℝ)^(5/4:ℝ)*(2*(I.conductor E:ℝ))^(3/2+δ) by positivity)
        (show 0 ≤ (1+|w.im|)^k by positivity)
      linarith only [h, show ((Q:ℝ)^(5/4:ℝ)*1)*(B*(1+|w.im|)^k)*
        (K*(2*(I.conductor E:ℝ))^(3/2+δ)) +
        K*(Q:ℝ)^(5/4:ℝ)*(2*(I.conductor E:ℝ))^(3/2+δ)*(1+|w.im|)^k =
        (B+1)*K*(Q:ℝ)^(5/4:ℝ)*(2*(I.conductor E:ℝ))^(3/2+δ)*(1+|w.im|)^k by ring]

end AbcLFunctions
