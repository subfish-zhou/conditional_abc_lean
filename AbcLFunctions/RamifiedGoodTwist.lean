import AbcLFunctions.TwistEulerCoefficients

/-! A ramified quadratic twist of a good elliptic curve at an odd prime has Euler polynomial `1`. -/

namespace AbcLFunctions

open WeierstrassCurve WithZero IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing

noncomputable section

private theorem completedSquareTwist_c₄ {K : Type*} [Field K] (W : WeierstrassCurve K)
    (d : K) (htwo : (2 : K) ≠ 0) : (completedSquareTwist W d).c₄ = d ^ 2 * W.c₄ := by
  have hfour : (4 : K) ≠ 0 := by
    simpa only [show (4 : K) = (2 : K) ^ (2 : ℕ) by ring] using
      pow_ne_zero (2 : ℕ) htwo
  simp only [completedSquareTwist, c₄, b₂, b₄]
  field_simp [htwo, hfour]
  ring

section Local

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "v" => valuation K (IsDiscreteValuationRing.maximalIdeal R)

/-- A twist of valuation one of a curve with good reduction has additive reduction if two is
invertible. The twisted integral model has discriminant exponent six. -/
theorem completedSquareTwist_minimal_hasAdditiveReduction (W : WeierstrassCurve K)
    {two : Rˣ} (htwo : (two : R) = 2) (d : R) (hd : v (algebraMap R K d) = exp (-1 : ℤ))
    (hW : (W.minimal R).HasGoodReduction R) :
    ((completedSquareTwist W (algebraMap R K d)).minimal R).HasAdditiveReduction R := by
  let M := W.minimal R
  let dK := algebraMap R K d
  let Wd := completedSquareTwist W dK
  let T := integralCompletedSquareTwist (M.integralModel R) two d
  let _ : IsIntegral R (T.baseChange K) := ⟨⟨T, rfl⟩⟩
  have hT : T.baseChange K = completedSquareTwist M dK := by
    unfold T
    rw [baseChange, integralCompletedSquareTwist_map _ _ htwo, ← baseChange,
      baseChange_integralModel_eq]
  have htK := two_ne_zero_of_unit R (algebraMap R K) htwo
  have hdK : v dK = exp (-1 : ℤ) := hd
  have hΔ : v (T.baseChange K).Δ = exp (-6 : ℤ) := by
    rw [hT, completedSquareTwist_discriminant M dK htK, map_mul, map_pow, hdK,
      hW.goodReduction, mul_one, ← exp_nsmul]
    rfl
  have hc₄₀ : v M.c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R M]
    exact valuation_le_one _ _
  have hc₄ : v (T.baseChange K).c₄ < 1 := by
    rw [hT, completedSquareTwist_c₄ M dK htK, map_mul, map_pow, hdK, ← exp_nsmul]
    exact (mul_le_of_le_one_right zero_le hc₄₀).trans_lt (exp_lt_one_iff.mpr (by decide))
  let _ : IsMinimal R (T.baseChange K) :=
    isMinimal_of_discriminant_val_gt_exp_neg_twelve R K _ (by rw [hΔ]; exact exp_lt_exp.mpr (by decide))
  let C₀ := (W.exists_isMinimal R).choose
  let C₁ : VariableChange K := ⟨C₀.u, dK * C₀.r, 0, 0⟩
  have hC₁ : C₁ • Wd = T.baseChange K := by
    rw [hT]
    exact (completedSquareTwist_change W dK C₀ htK).symm
  let C₂ := (Wd.exists_isMinimal R).choose
  let C := C₂ * C₁⁻¹
  have hC : C • T.baseChange K = Wd.minimal R := by
    rw [show C = C₂ * C₁⁻¹ from rfl, ← hC₁, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  have hTΔ : (T.baseChange K).Δ ≠ 0 := by
    intro h
    rw [h, map_zero] at hΔ
    exact (ne_of_gt (exp_pos (a := (-6 : ℤ)))) hΔ.symm
  have hu := minimal_variableChange_unit R K hC hTΔ
  have huInv : v (↑(C.u⁻¹) : K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  refine { toIsMinimal := inferInstance, badReduction := ?_, additiveReduction := ?_ }
  · change v (Wd.minimal R).Δ < 1
    rw [← hC, variableChange_Δ, map_mul, map_pow, huInv, one_pow, one_mul, hΔ]
    exact exp_lt_one_iff.mpr (by decide)
  · change v (Wd.minimal R).c₄ < 1
    rw [← hC, variableChange_c₄, map_mul, map_pow, huInv, one_pow, one_mul]
    exact hc₄

end Local

private theorem canonical_valuation_prime (w : RationalEulerPlace) :
    valuation (w.adicCompletion ℚ) (IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers ℚ))
      (algebraMap (w.adicCompletionIntegers ℚ) (w.adicCompletion ℚ)
        (rationalPlacePrime w : w.adicCompletionIntegers ℚ)) = exp (-1 : ℤ) := by
  let p := rationalPlacePrime w
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let _ : Fact p.Prime := ⟨rationalPlacePrime_prime w⟩
  let e : ℤ_[p] ≃+* R := (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv w).symm.toRingEquiv
  have hp₀ : (p : R) ≠ 0 := by
    intro h
    have hz : (p : ℤ_[p]) = 0 := by simpa only [map_natCast, map_zero] using congrArg e.symm h
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hz
  have hspan : (IsDiscreteValuationRing.maximalIdeal R).asIdeal = Ideal.span {(p : R)} := by
    change IsLocalRing.maximalIdeal R = _
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, PadicInt.maximalIdeal_eq_span_p,
      Ideal.map_span, Set.image_singleton, map_natCast]
  change valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (p : R)) = _
  rw [valuation_of_algebraMap, (IsDiscreteValuationRing.maximalIdeal R).intValuation_eq_exp_neg_multiplicity hp₀]
  have hm : multiplicity (IsDiscreteValuationRing.maximalIdeal R).asIdeal (Ideal.span {(p : R)}) = 1 := by
    rw [← hspan]
    exact multiplicity_self (.of_prime_left (IsDiscreteValuationRing.maximalIdeal R).prime
      (IsDiscreteValuationRing.maximalIdeal R).ne_bot)
  rw [hm]
  rfl

theorem canonical_valuation_int_of_squarefree_dvd (w : RationalEulerPlace) {d : ℤ}
    (hs : Squarefree d.natAbs) (hpd : (rationalPlacePrime w : ℤ) ∣ d) :
    valuation (w.adicCompletion ℚ) (IsDiscreteValuationRing.maximalIdeal (w.adicCompletionIntegers ℚ))
      (algebraMap (w.adicCompletionIntegers ℚ) (w.adicCompletion ℚ)
        (d : w.adicCompletionIntegers ℚ)) = exp (-1 : ℤ) := by
  let p := rationalPlacePrime w
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  have hSq : Squarefree d := Int.squarefree_natAbs.mp hs
  obtain ⟨z, hz⟩ := hpd
  have hznp : ¬(p : ℤ) ∣ z := by
    intro h
    obtain ⟨y, hy⟩ := h
    apply (Int.squarefree_iff_prime_sq_not_dvd.mp hSq) p (rationalPlacePrime_prime w)
    exact ⟨y, by rw [hz, hy, ← mul_assoc, pow_two]⟩
  have hzU := canonicalInt_isUnit_of_not_dvd w z hznp
  have hU := valuation_algebraMap_unit R K hzU.unit
  rw [hzU.unit_spec] at hU
  change valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K (d : R)) = _
  rw [hz, Int.cast_mul, Int.cast_natCast, map_mul, map_mul, canonical_valuation_prime w, hU, mul_one]

/-- A squarefree ramified quadratic twist of a curve good at an odd canonical Euler place
has additive reduction and therefore trivial Euler polynomial. -/
theorem rationalPlacePolynomial_quadraticTwist_at_good_ramified (E : RationalCurve) {d : ℤ}
    (hd : d ≠ 0) (hs : Squarefree d.natAbs) (w : RationalEulerPlace) (hodd : rationalPlacePrime w ≠ 2)
    (hpd : (rationalPlacePrime w : ℤ) ∣ d) (hgood : rationalPlaceGoodAt E w) :
    rationalPlacePolynomial (quadraticTwist E d hd) w = 1 := by
  classical
  let R := w.adicCompletionIntegers ℚ
  let K := w.adicCompletion ℚ
  let W := E.val.baseChange K
  let W' := (quadraticTwist E d hd).val.baseChange K
  have hW : (W.minimal R).HasGoodReduction R := hgood
  have hcoef : algebraMap R K (d : R) = algebraMap ℚ K (d : ℚ) := by rw [map_intCast, map_intCast]
  have hWd : W' = completedSquareTwist W (algebraMap R K (d : R)) := by
    change (completedSquareTwist E.val (d : ℚ)).baseChange K = _
    rw [WeierstrassCurve.baseChange, completedSquareTwist_map, hcoef]
    rfl
  have hadd := completedSquareTwist_minimal_hasAdditiveReduction R K W
    (canonicalTwo_isUnit w hodd).unit_spec (d : R) (canonical_valuation_int_of_squarefree_dvd w hs hpd) hW
  rw [← hWd] at hadd
  have hnotGood : ¬ (W'.minimal R).HasGoodReduction R := fun h =>
    hadd.badReduction.ne h.goodReduction
  have hnotMult : ¬ (W'.minimal R).HasMultiplicativeReduction R := fun h =>
    hadd.additiveReduction.ne h.multiplicativeReduction
  have hnotSplit : ¬ (W'.minimal R).HasSplitMultiplicativeReduction R := fun h =>
    hnotMult h.toHasMultiplicativeReduction
  change W'.localPolynomial R = 1
  unfold WeierstrassCurve.localPolynomial
  rw [ite_eq_right hnotGood, ite_eq_right hnotSplit, ite_eq_right hnotMult]

open PowerSeries in
/-- At every good odd place, a nonzero squarefree twist rescales the Euler polynomial
by the Jacobi symbol, including the zero symbol at ramified places. -/
theorem rationalPlacePolynomial_quadraticTwist_at_good (E : RationalCurve) {d : ℤ}
    (hd : d ≠ 0) (hs : Squarefree d.natAbs) (w : RationalEulerPlace) (hodd : rationalPlacePrime w ≠ 2)
    (hgood : rationalPlaceGoodAt E w) :
    (rationalPlacePolynomial (quadraticTwist E d hd) w : PowerSeries ℤ) =
      rescale (jacobiSym d (rationalPlacePrime w)) (rationalPlacePolynomial E w : PowerSeries ℤ) := by
  classical
  by_cases hpd : (rationalPlacePrime w : ℤ) ∣ d
  · let _ : Fact (rationalPlacePrime w).Prime := ⟨rationalPlacePrime_prime w⟩
    have hzero : jacobiSym d (rationalPlacePrime w) = 0 := by
      rwa [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [rationalPlacePolynomial_quadraticTwist_at_good_ramified E hd hs w hodd hpd hgood, hzero,
      rescale_zero_apply, ← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      rationalPlacePolynomial_coeff_zero]
    simp
  · have hcop : d.natAbs.Coprime (rationalPlacePrime w) :=
      ((rationalPlacePrime_prime w).coprime_iff_not_dvd.mpr (fun h => hpd (Int.natCast_dvd.mpr h))).symm
    exact rationalPlacePolynomial_quadraticTwist_at_good_unramified E hd w hodd hcop hgood

/-- Away from the omitted primes, the Hasse–Weil coefficients of a squarefree quadratic
twist of a curve with good reduction are multiplied by the Jacobi symbol. -/
theorem rationalLFunction_quadraticTwist_eq_jacobi_mul (E : RationalCurve) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) {M n : ℕ} (hM : 2 ∣ M) (hn : n.Coprime M)
    (hgood : ∀ w : RationalEulerPlace, (rationalPlacePrime w).Coprime M → rationalPlaceGoodAt E w) :
    (quadraticTwist E d hd).val.LFunction n = jacobiSym d n * E.val.LFunction n := by
  apply rationalLFunction_eq_jacobi_mul_of_localTwist E (quadraticTwist E d hd) d hn
  intro w hw
  exact rationalPlacePolynomial_quadraticTwist_at_good E hd hs w
    (fun hp => (Nat.prime_two.coprime_iff_not_dvd.mp (hp ▸ hw)) hM) (hgood w hw)

/-- The actual incomplete twist Dirichlet series with its Jacobi character made explicit. -/
theorem incompleteLSeries_eq_jacobi (I : CurveInvariants) (E : RationalCurve) {d : ℤ}
    (hd : d ≠ 0) (hs : Squarefree d.natAbs) (s : ℂ)
    (hgood : ∀ w : RationalEulerPlace, (rationalPlacePrime w).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E w) :
    incompleteLSeries I E d s = LSeries (fun n : ℕ =>
      if n.Coprime (2 * I.conductor E) then
        (jacobiSym d n : ℂ) * (E.val.LFunction n : ℂ) else 0) (s + 1 / 2) := by
  apply incompleteLSeries_eq_jacobi_of_localTwist I E d s
  intro w hw
  rw [twistAt_of_ne_zero E hd]
  exact rationalPlacePolynomial_quadraticTwist_at_good E hd hs w
    (fun hp => (Nat.prime_two.coprime_iff_not_dvd.mp (hp ▸ hw)) (dvd_mul_right 2 _)) (hgood w hw)

end
end AbcLFunctions
