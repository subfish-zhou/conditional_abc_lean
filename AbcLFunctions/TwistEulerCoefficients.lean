import AbcLFunctions.EulerRestoration
import AbcLFunctions.FreyConductor
import AbcLFunctions.QuadraticPointCount

/-! Recover quadratic twist coefficients from the canonical local Euler polynomials. -/

namespace AbcLFunctions

open ArithmeticFunction PowerSeries

noncomputable section

private theorem rescale_invOfUnit_one {R : Type*} [CommRing R] (c : R) (P : PowerSeries R)
    (hP : P.constantCoeff = 1) :
    rescale c (invOfUnit P 1) = invOfUnit (rescale c P) 1 := by
  have hres : (rescale c P).constantCoeff = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff, hP]
  calc
    rescale c (invOfUnit P 1) =
        rescale c (invOfUnit P 1) * (rescale c P * invOfUnit (rescale c P) 1) := by
          rw [mul_invOfUnit _ _ hres, mul_one]
    _ = rescale c (invOfUnit P 1 * P) * invOfUnit (rescale c P) 1 := by
          rw [← mul_assoc, map_mul]
    _ = invOfUnit (rescale c P) 1 := by
          rw [invOfUnit_mul _ _ hP, map_one, one_mul]

theorem rationalLFunction_isMultiplicative (E : RationalCurve) : E.val.LFunction.IsMultiplicative := by
  rw [rationalLFunction_eulerProduct E]
  exact isMultiplicative_eulerProduct _ fun v =>
    isMultiplicative_ofPowerSeries_of_isPrimePow _
      ⟨rationalPlacePrime v, 1, Nat.prime_iff.mp (rationalPlacePrime_prime v), by decide, pow_one _⟩ _
      (by simp [constantCoeff_invOfUnit])

theorem primeExpansion_rationalLFunction (E : RationalCurve) (v : RationalEulerPlace) :
    primeExpansion (rationalPlacePrime_prime v) E.val.LFunction =
      invOfUnit (rationalPlacePolynomial E v : PowerSeries ℤ) 1 := by
  rw [rationalLFunction_eulerProduct E]
  exact primeExpansion_eulerProduct rationalPlacePrime rationalPlacePrime_prime
    rationalPlacePrime_injective _ (fun _ => by simp [constantCoeff_invOfUnit]) v

/-- Rescaling the variable of the Euler polynomial rescales its Dirichlet coefficients by the
corresponding powers, including for the zero rescaling used at additive primes. -/
theorem rationalLFunction_primePower_eq_of_rescale (E E' : RationalCurve) (v : RationalEulerPlace)
    {c : ℤ} (h : (rationalPlacePolynomial E' v : PowerSeries ℤ) =
      rescale c (rationalPlacePolynomial E v : PowerSeries ℤ)) (k : ℕ) :
    E'.val.LFunction (rationalPlacePrime v ^ k) = c ^ k * E.val.LFunction (rationalPlacePrime v ^ k) := by
  rw [← primeExpansion_coeff (rationalPlacePrime_prime v), primeExpansion_rationalLFunction, h,
    ← rescale_invOfUnit_one c _ (by simpa using rationalPlacePolynomial_coeff_zero E v),
    coeff_rescale, ← primeExpansion_rationalLFunction, primeExpansion_coeff]

/-- The Jacobi symbol as an arithmetic function, with its value at zero set to zero. -/
def jacobiArithmeticFunction (d : ℤ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else jacobiSym d n, by simp⟩

private theorem jacobiArithmeticFunction_apply (d : ℤ) {n : ℕ} (hn : n ≠ 0) :
    jacobiArithmeticFunction d n = jacobiSym d n := by
  change (if n = 0 then 0 else _) = _
  rw [ite_eq_right hn]

private theorem jacobiArithmeticFunction_isMultiplicative (d : ℤ) :
    (jacobiArithmeticFunction d).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by rw [jacobiArithmeticFunction_apply d one_ne_zero, jacobiSym.one_right], ?_⟩
  intro m n hm hn _
  rw [jacobiArithmeticFunction_apply d (mul_ne_zero hm hn), jacobiArithmeticFunction_apply d hm,
    jacobiArithmeticFunction_apply d hn, jacobiSym.mul_right' d hm hn]

/-- The twist Euler product coefficients, with primes dividing `M` omitted, follow from equality
of the canonical local polynomials after rescaling by the Jacobi symbol. -/
theorem coprimeTruncation_rationalLFunction_eq_of_localTwist (E E' : RationalCurve) (d : ℤ) (M : ℕ)
    (hlocal : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime M →
      (rationalPlacePolynomial E' v : PowerSeries ℤ) =
        rescale (jacobiSym d (rationalPlacePrime v)) (rationalPlacePolynomial E v : PowerSeries ℤ)) :
    coprimeTruncation E'.val.LFunction M =
      (jacobiArithmeticFunction d).pmul (coprimeTruncation E.val.LFunction M) := by
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _
    (isMultiplicative_coprimeTruncation (rationalLFunction_isMultiplicative E') M) _
    ((jacobiArithmeticFunction_isMultiplicative d).pmul
      (isMultiplicative_coprimeTruncation (rationalLFunction_isMultiplicative E) M))).mpr
  intro p k hp
  rw [pmul_apply, jacobiArithmeticFunction_apply d (pow_ne_zero _ hp.ne_zero), jacobiSym.pow_right]
  change (if (p ^ k).Coprime M then E'.val.LFunction (p ^ k) else 0) =
    jacobiSym d p ^ k * (if (p ^ k).Coprime M then E.val.LFunction (p ^ k) else 0)
  by_cases hc : (p ^ k).Coprime M
  · rw [ite_eq_left hc, ite_eq_left hc]
    by_cases hk : k = 0
    · subst k
      simp [(rationalLFunction_isMultiplicative E).map_one,
        (rationalLFunction_isMultiplicative E').map_one]
    · have hpM := (Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hk) p M).mp hc
      obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
      exact rationalLFunction_primePower_eq_of_rescale E E' v (hlocal v hpM) k
  · rw [ite_eq_right hc, ite_eq_right hc, mul_zero]

theorem rationalLFunction_eq_jacobi_mul_of_localTwist (E E' : RationalCurve) (d : ℤ) {M n : ℕ}
    (hn : n.Coprime M)
    (hlocal : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime M →
      (rationalPlacePolynomial E' v : PowerSeries ℤ) =
        rescale (jacobiSym d (rationalPlacePrime v)) (rationalPlacePolynomial E v : PowerSeries ℤ)) :
    E'.val.LFunction n = jacobiSym d n * E.val.LFunction n := by
  rcases eq_or_ne n 0 with rfl | hn₀
  · simp
  have h := congrArg (fun a : ArithmeticFunction ℤ => a n)
    (coprimeTruncation_rationalLFunction_eq_of_localTwist E E' d M hlocal)
  change (if n.Coprime M then E'.val.LFunction n else 0) =
    jacobiArithmeticFunction d n * (if n.Coprime M then E.val.LFunction n else 0) at h
  rwa [ite_eq_left hn, ite_eq_left hn, jacobiArithmeticFunction_apply d hn₀] at h

/-- Put the Jacobi symbol into the actual incomplete L-series once its local Euler identity
is known at the primes not omitted from that series. -/
theorem incompleteLSeries_eq_jacobi_of_localTwist (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) (s : ℂ)
    (hlocal : ∀ v : RationalEulerPlace,
      (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      (rationalPlacePolynomial (twistAt E d) v : PowerSeries ℤ) =
        rescale (jacobiSym d (rationalPlacePrime v)) (rationalPlacePolynomial E v : PowerSeries ℤ)) :
    incompleteLSeries I E d s = LSeries (fun n : ℕ =>
      if n.Coprime (2 * I.conductor E) then
        (jacobiSym d n : ℂ) * (E.val.LFunction n : ℂ) else 0) (s + 1 / 2) := by
  unfold incompleteLSeries
  congr 1
  funext n
  split <;> rename_i hn
  · rw [rationalLFunction_eq_jacobi_mul_of_localTwist E (twistAt E d) d hn hlocal, Int.cast_mul]
  · rfl

section MinimalModels

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing IsLocalRing

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "v" => valuation K (IsDiscreteValuationRing.maximalIdeal R)

private theorem minimal_discriminant_valuation_le {W W' : WeierstrassCurve K}
    [IsMinimal R W] [IsIntegral R W'] {C : VariableChange K} (h : C • W = W') :
    v W'.Δ ≤ v W.Δ := by
  have hI : IsIntegral R (C • W) := h.symm ▸ (inferInstance : IsIntegral R W')
  have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R W := by
    by_contra! hc
    have hmax := (inferInstance : IsMinimal R W).val_Δ_maximal.2 hI (by simpa only [one_smul] using hc.le)
    exact (not_le_of_gt hc) (by simpa only [one_smul] using hmax)
  change (valuation_Δ_aux R (C • W)).1 ≤ (valuation_Δ_aux R W).1 at hle
  rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral, h] at hle

/-- The scaling of a variable change between minimal models of a nonsingular curve is a unit. -/
theorem minimal_variableChange_unit {W W' : WeierstrassCurve K}
    [IsMinimal R W] [IsMinimal R W'] {C : VariableChange K} (h : C • W = W') (hΔ : W.Δ ≠ 0) :
    v (C.u : K) = 1 := by
  have hback : C⁻¹ • W' = W := by rw [← h, ← mul_smul, inv_mul_cancel, one_smul]
  have hVal := le_antisymm (minimal_discriminant_valuation_le R K h)
    (minimal_discriminant_valuation_le R K hback)
  have hpow : v (↑(C.u⁻¹) : K) ^ 12 = 1 := by
    apply mul_right_cancel₀ (show v W.Δ ≠ 0 by simpa using hΔ)
    rw [one_mul, ← map_pow, ← map_mul, ← variableChange_Δ, h, hVal]
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide)).mp hpow
  simpa only [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] using hu

/-- Two change-equivalent minimal models of a nonsingular fraction-field curve have
change-equivalent reductions over the residue field. -/
theorem reduction_variableChange_of_minimal {W W' : WeierstrassCurve K}
    [IsMinimal R W] [IsMinimal R W'] {C : VariableChange K} (h : C • W = W') (hΔ : W.Δ ≠ 0) :
    ∃ CR : VariableChange (ResidueField R), CR • W.reduction R = W'.reduction R := by
  have hval : (C.u : K) ∈ MonoidHom.mker (valuation K (IsDiscreteValuationRing.maximalIdeal R)) :=
    minimal_variableChange_unit R K h hΔ
  rw [mker_valuation_eq_isUnitSubmonoid, Submonoid.mem_map] at hval
  obtain ⟨u, hu, hueq⟩ := hval
  have hu' : IsUnit u := hu
  obtain ⟨CR, hCR⟩ := variableChange_integral_of_u_integral h
    (show algebraMap R K (hu'.unit : R) = (C.u : K) by rw [hu'.unit_spec, hueq])
  have hIntegral : CR • W.integralModel R = W'.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (CR • W.integralModel R).map (algebraMap R K) = (W'.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change CR.baseChange K • (W.integralModel R).baseChange K = (W'.integralModel R).baseChange K
    rw [hCR, baseChange_integralModel_eq, baseChange_integralModel_eq, h]
  exact ⟨CR.map (residue R), by rw [reduction, reduction, map_variableChange, hIntegral]⟩

end MinimalModels

section PointCounts

open WeierstrassCurve

variable {F : Type*} [Field F]

private theorem affine_equation_variableChange (W : WeierstrassCurve F) (C : VariableChange F) (x y : F) :
    W.toAffine.Equation ((C.u : F) ^ 2 * x + C.r)
      ((C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t) ↔ (C • W).toAffine.Equation x y := by
  rw [Affine.equation_iff', Affine.equation_iff']
  set a := (C.u : F) ^ 2 * x + C.r
  set b := (C.u : F) ^ 3 * y + (C.u : F) ^ 2 * C.s * x + C.t
  have h : b ^ 2 + W.a₁ * a * b + W.a₃ * b - (a ^ 3 + W.a₂ * a ^ 2 + W.a₄ * a + W.a₆) =
      (C.u : F) ^ 6 * (y ^ 2 + (C • W).a₁ * x * y + (C • W).a₃ * y -
        (x ^ 3 + (C • W).a₂ * x ^ 2 + (C • W).a₄ * x + (C • W).a₆)) := by
    dsimp [a, b]
    rw [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄, variableChange_a₆]
    simp only [Units.val_inv_eq_inv_val]
    field_simp [C.u.ne_zero]
    ring
  rw [h, mul_eq_zero, or_iff_right (pow_ne_zero _ C.u.ne_zero)]

private theorem natCard_point_variableChange (W : WeierstrassCurve F) [W.IsElliptic] (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let e : F × F ≃ F × F :=
    { toFun := fun p => ((C.u : F) ^ 2 * p.1 + C.r,
        (C.u : F) ^ 3 * p.2 + (C.u : F) ^ 2 * C.s * p.1 + C.t)
      invFun := fun p => ((p.1 - C.r) / (C.u : F) ^ 2,
        (p.2 - C.s * (p.1 - C.r) - C.t) / (C.u : F) ^ 3)
      left_inv := fun p => by ext <;> dsimp <;> field_simp [C.u.ne_zero] <;> ring
      right_inv := fun p => by ext <;> dsimp <;> field_simp [C.u.ne_zero] <;> ring }
  have h := e.subtypeEquiv (p := fun p : F × F => (C • W).toAffine.Equation p.1 p.2)
    (q := fun p : F × F => W.toAffine.Equation p.1 p.2)
    (fun p => (affine_equation_variableChange W C p.1 p.2).symm)
  rw [Nat.card_congr (C • W).toAffine.pointEquiv, Nat.card_congr W.toAffine.pointEquiv]
  exact Nat.card_congr (Equiv.optionCongr h)

end PointCounts

section IntegralTwist

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum IsDiscreteValuationRing IsLocalRing

/-- The integral completed-square model of a quadratic twist over a ring where two is a unit. -/
def integralCompletedSquareTwist {R : Type*} [CommRing R] (W : WeierstrassCurve R)
    (two : Rˣ) (d : R) : WeierstrassCurve R :=
  ⟨0, d * (W.b₂ * (↑two⁻¹ : R) ^ 2), 0, d ^ 2 * (W.b₄ * ↑two⁻¹),
    d ^ 3 * (W.b₆ * (↑two⁻¹ : R) ^ 2)⟩

theorem integralCompletedSquareTwist_map {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) (W : WeierstrassCurve R) {two : Rˣ} (htwo : (two : R) = 2) (d : R) :
    (integralCompletedSquareTwist W two d).map f = completedSquareTwist (W.map f) (f d) := by
  have h : f (↑two⁻¹ : R) = (2 : F)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_ofNat f (n := 2), ← htwo, ← map_mul, Units.inv_mul, map_one]
  ext <;> simp only [integralCompletedSquareTwist, completedSquareTwist, map_a₁, map_a₂,
    map_a₃, map_a₄, map_a₆, map_b₂, map_b₄, map_b₆, _root_.map_zero, map_mul, map_pow, h,
    div_eq_mul_inv, inv_pow, show (2 : F)^2 = 4 by ring]

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "v" => valuation K (IsDiscreteValuationRing.maximalIdeal R)

theorem valuation_algebraMap_unit (u : Rˣ) : v (algebraMap R K (u : R)) = 1 := by
  rw [valuation_eq_one_iff_notMem]
  change (u : R) ∉ IsLocalRing.maximalIdeal R
  rw [IsLocalRing.mem_maximalIdeal]
  exact not_not_intro u.isUnit

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem two_ne_zero_of_unit {F : Type*} [Field F] (f : R →+* F) {two : Rˣ}
    (htwo : (two : R) = 2) : (2 : F) ≠ 0 := by
  rw [← map_ofNat f (n := 2), ← htwo]
  exact (two.isUnit.map f).ne_zero

private theorem reduction_eq_map_of_integral_model (W : WeierstrassCurve R) [IsMinimal R (W.baseChange K)] :
    (W.baseChange K).reduction R = W.map (residue R) := by
  unfold reduction
  congr 1
  apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
  exact baseChange_integralModel_eq R (W.baseChange K)

/-- The canonical reduction of a good model after a unit twist is a change of variables of
the completed-square twist of the original reduction. -/
theorem reduction_completedSquareTwist_of_unit (W : WeierstrassCurve K)
    {two : Rˣ} (htwo : (two : R) = 2) (d : Rˣ) (hW : (W.minimal R).HasGoodReduction R) :
    ∃ C : VariableChange (ResidueField R),
      C • completedSquareTwist ((W.minimal R).reduction R) (residue R d) =
        ((completedSquareTwist W (algebraMap R K (d : R))).minimal R).reduction R := by
  let M := W.minimal R
  let C₀ := (W.exists_isMinimal R).choose
  let dK := algebraMap R K (d : R)
  let Wd := completedSquareTwist W dK
  let T := integralCompletedSquareTwist (M.integralModel R) two (d : R)
  have hT : T.baseChange K = completedSquareTwist M dK := by
    unfold T
    rw [baseChange, integralCompletedSquareTwist_map _ _ htwo, ← baseChange, baseChange_integralModel_eq]
  let _ : IsIntegral R (T.baseChange K) := ⟨⟨T, rfl⟩⟩
  have htwoK := two_ne_zero_of_unit R (algebraMap R K) htwo
  have hΔ : v (T.baseChange K).Δ = 1 := by
    rw [hT, completedSquareTwist_discriminant M dK htwoK, map_mul, map_pow,
      valuation_algebraMap_unit R K d, one_pow, one_mul, hW.goodReduction]
  let _ : IsMinimal R (T.baseChange K) := isMinimal_of_unit_discriminant R K _ hΔ
  let C₁ : VariableChange K := ⟨C₀.u, dK * C₀.r, 0, 0⟩
  have hC₁ : C₁ • Wd = T.baseChange K := by
    rw [hT]
    exact (completedSquareTwist_change W dK C₀ htwoK).symm
  let C₂ := (Wd.exists_isMinimal R).choose
  have hC₂ : (C₂ * C₁⁻¹) • T.baseChange K = Wd.minimal R := by
    rw [← hC₁, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
    rfl
  have hTΔ : (T.baseChange K).Δ ≠ 0 := fun hz => by simp [hz] at hΔ
  obtain ⟨C, hC⟩ := reduction_variableChange_of_minimal R K hC₂ hTΔ
  rw [reduction_eq_map_of_integral_model R K, integralCompletedSquareTwist_map _ _ htwo] at hC
  exact ⟨C, hC⟩

end IntegralTwist

section CanonicalPolynomials

open WeierstrassCurve IsLocalRing

theorem canonicalInt_isUnit_of_not_dvd (v : RationalEulerPlace) (n : ℤ)
    (hn : ¬(rationalPlacePrime v : ℤ) ∣ n) : IsUnit (n : v.adicCompletionIntegers ℚ) := by
  let p := rationalPlacePrime v
  let _ : Fact p.Prime := ⟨rationalPlacePrime_prime v⟩
  let e : ℤ_[p] ≃+* v.adicCompletionIntegers ℚ :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).symm.toRingEquiv
  have h : IsUnit (n : ℤ_[p]) := by
    by_contra hh
    exact hn ((PadicInt.norm_int_lt_one_iff_dvd n).mp (PadicInt.not_isUnit_iff.mp hh))
  simpa only [map_intCast] using h.map e.toRingHom

theorem canonicalTwo_isUnit (v : RationalEulerPlace) (hodd : rationalPlacePrime v ≠ 2) :
    IsUnit (2 : v.adicCompletionIntegers ℚ) := by
  have h₂ : ¬(rationalPlacePrime v : ℤ) ∣ (2 : ℤ) := fun h =>
    hodd (Nat.le_antisymm (Nat.le_of_dvd (by decide) (by exact_mod_cast h))
      (rationalPlacePrime_prime v).two_le)
  simpa using canonicalInt_isUnit_of_not_dvd v 2 h₂

private theorem rescale_C_int (c a : ℤ) : rescale c (C a) = C a := by
  ext n
  cases n <;> simp

private theorem goodEulerPolynomial_rescale (q a c : ℤ) (hc : c ^ 2 = 1) :
    (1 - C (c * a) * X + C q * X ^ 2 : PowerSeries ℤ) =
      rescale c (1 - C a * X + C q * X ^ 2) := by
  rw [(rescale c).map_add, (rescale c).map_sub, (rescale c).map_one,
    (rescale c).map_mul, (rescale c).map_mul, (rescale c).map_pow, rescale_C_int, rescale_C_int,
    rescale_X, mul_pow, ← (C (R := ℤ)).map_pow, hc, map_one, one_mul, ← mul_assoc, ← map_mul,
    mul_comm a c]

/-- At a canonical odd Euler place of good reduction, a unit quadratic twist rescales the
local Euler polynomial by the Jacobi symbol. -/
theorem rationalPlacePolynomial_quadraticTwist_at_good_unramified (E : RationalCurve)
    {d : ℤ} (hd : d ≠ 0) (v : RationalEulerPlace) (hodd : rationalPlacePrime v ≠ 2)
    (hcop : d.natAbs.Coprime (rationalPlacePrime v)) (hgood : rationalPlaceGoodAt E v) :
    (rationalPlacePolynomial (quadraticTwist E d hd) v : PowerSeries ℤ) =
      rescale (jacobiSym d (rationalPlacePrime v)) (rationalPlacePolynomial E v : PowerSeries ℤ) := by
  classical
  let p := rationalPlacePrime v
  let _ : Fact p.Prime := ⟨rationalPlacePrime_prime v⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let F := ResidueField R
  let e : F ≃+* ZMod p := (ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans PadicInt.residueField
  let _ : Finite F := Finite.of_equiv (ZMod p) e.symm.toEquiv
  let _ : Fintype F := Fintype.ofFinite F
  let W := E.val.baseChange K
  let W' := (quadraticTwist E d hd).val.baseChange K
  have hW : (W.minimal R).HasGoodReduction R := hgood
  have hW' : (W'.minimal R).HasGoodReduction R :=
    (rationalPlaceGoodAt_quadraticTwist_iff E hd v hodd hcop).mpr hgood
  have h₂ := canonicalTwo_isUnit v hodd
  have hdvd : ¬(p : ℤ) ∣ d := fun h =>
    ((rationalPlacePrime_prime v).coprime_iff_not_dvd.mp hcop.symm) (Int.natCast_dvd.mp h)
  have hdU := canonicalInt_isUnit_of_not_dvd v d hdvd
  let du := hdU.unit
  have hdu : (du : R) = d := hdU.unit_spec
  have hcoef : algebraMap R K (du : R) = algebraMap ℚ K (d : ℚ) := by
    rw [hdu, map_intCast, map_intCast]
  have hWd : W' = completedSquareTwist W (algebraMap R K (du : R)) := by
    change (completedSquareTwist E.val (d : ℚ)).baseChange K = _
    rw [WeierstrassCurve.baseChange, completedSquareTwist_map, hcoef]
    rfl
  obtain ⟨C, hC⟩ := reduction_completedSquareTwist_of_unit R K W h₂.unit_spec du hW
  rw [← hWd] at hC
  let Wr := (W.minimal R).reduction R
  let δ : F := residue R du
  have hdF : δ ≠ 0 := (du.isUnit.map (residue R)).ne_zero
  have h₂F := two_ne_zero_of_unit R (residue R) h₂.unit_spec
  have hch : ringChar F ≠ 2 := fun hz => h₂F ((ringChar.spec F 2).mpr (by rw [hz]))
  let _ : Wr.IsElliptic := (hasGoodReduction_iff_isElliptic_reduction R).mp hW
  let _ : (completedSquareTwist Wr δ).IsElliptic := ⟨by
    rw [completedSquareTwist_discriminant Wr δ h₂F]
    exact (pow_ne_zero _ hdF).isUnit.mul Wr.isUnit_Δ⟩
  have hcard := natCard_point_variableChange (completedSquareTwist Wr δ) C
  change C • completedSquareTwist Wr δ = (W'.minimal R).reduction R at hC
  rw [hC] at hcard
  have heδ : e δ = (d : ZMod p) := by
    dsimp [δ]
    rw [hdu, map_intCast, map_intCast]
  have hJac : quadraticChar F δ = jacobiSym d p := by
    rw [← jacobiSym.legendreSym.to_jacobiSym p d, ← quadraticChar_ringEquiv e δ, heδ]
    rfl
  have htrace := finiteFieldFrobeniusTrace_completedSquareTwist Wr hch δ hdF
  rw [← hcard, hJac] at htrace
  have hJacSq : jacobiSym d p ^ 2 = 1 := by
    rw [← hJac]
    exact quadraticChar_sq_one hdF
  change (W'.localPolynomial R : PowerSeries ℤ) =
    rescale (jacobiSym d p) (W.localPolynomial R : PowerSeries ℤ)
  unfold WeierstrassCurve.localPolynomial
  rw [ite_eq_left hW', ite_eq_left hW]
  push_cast
  rw [htrace]
  exact goodEulerPolynomial_rescale _ _ _ hJacSq

end CanonicalPolynomials

end

end AbcLFunctions
