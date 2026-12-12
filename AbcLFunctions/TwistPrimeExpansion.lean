import AbcLFunctions.BivariateEulerMatch
import AbcLFunctions.CorrectionColumn
import AbcLFunctions.HasseSatake
import AbcLFunctions.RamifiedGoodTwist

/-! The normalized local series of the actual squarefree quadratic twist. -/

open ArithmeticFunction PowerSeries

namespace AbcLFunctions.DirichletSide

noncomputable section

private theorem goodPolynomial (E : RationalCurve) (v : RationalEulerPlace)
    (hgood : rationalPlaceGoodAt E v) :
    rationalPlacePolynomial E v =
      1 - Polynomial.C (E.val.LFunction (rationalPlacePrime v)) * Polynomial.X +
        Polynomial.C ((rationalPlacePrime v : ℕ) : ℤ) * Polynomial.X ^ 2 := by
  rw [rationalLFunction_prime_of_goodReduction E v hgood]
  unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
  unfold rationalPlaceGoodAt at hgood
  rw [ite_eq_left hgood, rationalPlace_residue_card]

private theorem geometric_mul_linear (a : ℂ) :
    (1 - PowerSeries.C a * PowerSeries.X) * (PowerSeries.mk fun k => a ^ k) = 1 := by
  ext n
  simp only [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [mul_assoc, PowerSeries.coeff_C_mul]
    have h : PowerSeries.coeff (n + 1) (PowerSeries.X * PowerSeries.mk (fun k => a ^ k)) =
        PowerSeries.coeff n (PowerSeries.mk (fun k => a ^ k)) := by
      simpa only [pow_one] using
        PowerSeries.coeff_X_pow_mul (PowerSeries.mk (fun k => a ^ k)) 1 n
    rw [h]
    simp [pow_succ']

/-- The two geometric factors invert the quadratic Satake polynomial. -/
theorem columnXFactor_mul_polynomial (a b : ℂ) :
    ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) *
      BivariateEulerMatch.columnXFactor a b = 1 := by
  change ((1 - PowerSeries.C a * PowerSeries.X) * (1 - PowerSeries.C b * PowerSeries.X)) *
    (PowerSeries.mk (fun k => a ^ k) * PowerSeries.mk (fun k => b ^ k)) = 1
  calc
    _ = ((1 - PowerSeries.C a * PowerSeries.X) * PowerSeries.mk (fun k => a ^ k)) *
        ((1 - PowerSeries.C b * PowerSeries.X) * PowerSeries.mk (fun k => b ^ k)) := by ac_rfl
    _ = _ := by rw [geometric_mul_linear, geometric_mul_linear, mul_one]

@[simp] theorem columnXFactor_zero_zero : BivariateEulerMatch.columnXFactor 0 0 = 1 := by
  have hzero : PowerSeries.mk (fun k => (0 : ℂ) ^ k) = 1 := by
    ext k
    cases k <;> simp
  change PowerSeries.mk (fun k => (0 : ℂ) ^ k) * PowerSeries.mk (fun k => (0 : ℂ) ^ k) = 1
  rw [hzero, mul_one]

private theorem rescale_constant (e a : ℂ) :
    PowerSeries.rescale e (PowerSeries.C a) = PowerSeries.C a := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  by_cases h : n = 0 <;> simp [h]

private theorem sqrt_cast_eq_cpow (p : ℕ) :
    (Real.sqrt p : ℂ) = (p : ℂ) ^ (1 / 2 : ℂ) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp, Complex.ofReal_natCast, hhalf]

set_option maxHeartbeats 800000 in
private theorem rescale_goodPolynomial {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (v : RationalEulerPlace) (γ : ℂ)
    (hc : (rationalPlacePrime v).Coprime (2 * I.conductor E))
    (hgood : rationalPlaceGoodAt E v) :
    let q : ℂ := Real.sqrt (rationalPlacePrime v)
    PowerSeries.rescale (γ / q)
      (PowerSeries.map (Int.castRingHom ℂ) (rationalPlacePolynomial E v : PowerSeries ℤ)) =
        (1 - PowerSeries.C (γ * P.alpha E (rationalPlacePrime v)) * PowerSeries.X) *
          (1 - PowerSeries.C (γ * P.beta E (rationalPlacePrime v)) * PowerSeries.X) := by
  let p := rationalPlacePrime v
  let q : ℂ := Real.sqrt p
  let α := P.alpha E p
  let β := P.beta E p
  let X := PowerSeries.X (R := ℂ)
  let C := PowerSeries.C (R := ℂ)
  change PowerSeries.rescale (γ / q)
    (PowerSeries.map (Int.castRingHom ℂ) (rationalPlacePolynomial E v : PowerSeries ℤ)) =
      (1 - C (γ * α) * X) * (1 - C (γ * β) * X)
  have hp := rationalPlacePrime_prime v
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq : q ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hpr).ne'
  have hq2 : q ^ 2 = (p : ℂ) := by
    dsimp only [q]
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpr.le, Complex.ofReal_natCast]
  have htrace : q * (α + β) = (E.val.LFunction p : ℂ) := P.satake_trace E p hp hc
  have hprod : α * β = 1 := P.satake_product E p hp hc
  rw [goodPolynomial E v hgood]
  conv_lhs =>
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow, map_add, map_sub, map_mul, map_one,
      map_pow, PowerSeries.map_C, PowerSeries.map_X, rescale_constant, PowerSeries.rescale_X,
      Int.coe_castRingHom, Int.cast_natCast]
  change 1 - C (E.val.LFunction p : ℂ) * (C (γ / q) * X) +
      C (p : ℂ) * (C (γ / q) * X) ^ 2 =
    (1 - C (γ * α) * X) * (1 - C (γ * β) * X)
  have hqcancel : q * (γ / q) = γ := by field_simp
  have hlinear : (E.val.LFunction p : ℂ) * (γ / q) = γ * α + γ * β := by
    calc
      _ = (q * (γ / q)) * (α + β) := by rw [← htrace, mul_right_comm]
      _ = _ := by rw [hqcancel, mul_add]
  have hquadratic : (p : ℂ) * (γ / q) ^ 2 = (γ * α) * (γ * β) := by
    rw [← hq2, ← mul_pow, hqcancel]
    calc
      γ ^ 2 = γ ^ 2 * (α * β) := by rw [hprod, mul_one]
      _ = _ := by ring
  rw [show C (E.val.LFunction p : ℂ) * (C (γ / q) * X) =
      C (γ * α + γ * β) * X by rw [← mul_assoc, ← map_mul, hlinear]]
  rw [show C (p : ℂ) * (C (γ / q) * X) ^ 2 =
      C ((γ * α) * (γ * β)) * X ^ 2 by
    rw [mul_pow, ← mul_assoc, ← map_pow, ← map_mul, hquadratic]]
  simp only [map_add, map_mul]
  ring

set_option maxHeartbeats 800000 in
/-- At a good place the complex prime expansion, rescaled to the unitary coordinate and
twisted by an arbitrary scalar, is the product of the two Satake geometric series. -/
theorem rescale_primeExpansion_rationalLFunction {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (v : RationalEulerPlace) (γ : ℂ)
    (hc : (rationalPlacePrime v).Coprime (2 * I.conductor E))
    (hgood : rationalPlaceGoodAt E v) :
    PowerSeries.rescale (γ / (Real.sqrt (rationalPlacePrime v) : ℂ))
      (PowerSeries.map (Int.castRingHom ℂ)
        (primeExpansion (rationalPlacePrime_prime v) E.val.LFunction)) =
      BivariateEulerMatch.columnXFactor
        (γ * P.alpha E (rationalPlacePrime v)) (γ * P.beta E (rationalPlacePrime v)) := by
  let f := (PowerSeries.rescale (γ / (Real.sqrt (rationalPlacePrime v) : ℂ))).comp
    (PowerSeries.map (Int.castRingHom ℂ))
  let D := (1 - PowerSeries.C (γ * P.alpha E (rationalPlacePrime v)) * PowerSeries.X) *
    (1 - PowerSeries.C (γ * P.beta E (rationalPlacePrime v)) * PowerSeries.X)
  let F := BivariateEulerMatch.columnXFactor
    (γ * P.alpha E (rationalPlacePrime v)) (γ * P.beta E (rationalPlacePrime v))
  let Q := (rationalPlacePolynomial E v : PowerSeries ℤ)
  have hQ : Q.constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      rationalPlacePolynomial_coeff_zero]
  have hD : f Q = D := rescale_goodPolynomial P E v γ hc hgood
  have hleft : D * f (PowerSeries.invOfUnit Q 1) = 1 := by
    rw [← hD, ← map_mul, PowerSeries.mul_invOfUnit _ _ hQ, map_one]
  have hright : D * F = 1 := columnXFactor_mul_polynomial
    (γ * P.alpha E (rationalPlacePrime v)) (γ * P.beta E (rationalPlacePrime v))
  rw [primeExpansion_rationalLFunction]
  change f (PowerSeries.invOfUnit Q 1) = F
  calc
    _ = f (PowerSeries.invOfUnit Q 1) * (D * F) := by rw [hright, mul_one]
    _ = (D * f (PowerSeries.invOfUnit Q 1)) * F := by ac_rfl
    _ = _ := by rw [hleft, one_mul]

set_option maxHeartbeats 800000 in
/-- The coefficient of the true quadratic twist, divided by the square root of
its prime-power index, is the corresponding coefficient of the signed Satake factor. -/
theorem quadraticTwist_primePower_unitary {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {d : ℤ} (hd : d ≠ 0) (hs : Squarefree d.natAbs)
    (v : RationalEulerPlace) (hc : (rationalPlacePrime v).Coprime (2 * I.conductor E))
    (hgood : rationalPlaceGoodAt E v) (k : ℕ) :
    let p := rationalPlacePrime v
    let γ : ℂ := jacobiSym d p
    ((twistAt E d).val.LFunction (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ (1 / 2 : ℂ) =
      PowerSeries.coeff k (BivariateEulerMatch.columnXFactor (γ * P.alpha E p) (γ * P.beta E p)) := by
  let p := rationalPlacePrime v
  let γ : ℂ := jacobiSym d p
  let q : ℂ := Real.sqrt p
  change ((twistAt E d).val.LFunction (p ^ k) : ℂ) / ((p ^ k : ℕ) : ℂ) ^ (1 / 2 : ℂ) = _
  have hodd : rationalPlacePrime v ≠ 2 := fun hv =>
    (Nat.prime_two.coprime_iff_not_dvd.mp (hv ▸ hc)) (dvd_mul_right 2 _)
  have hlocal := rationalPlacePolynomial_quadraticTwist_at_good E hd hs v hodd hgood
  have hcTwist := rationalLFunction_primePower_eq_of_rescale E (quadraticTwist E d hd) v hlocal k
  have hf := congrArg (PowerSeries.coeff k)
    (rescale_primeExpansion_rationalLFunction P E v γ hc hgood)
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_map, primeExpansion_coeff] at hf
  rw [← hf, twistAt_of_ne_zero E hd, hcTwist, Int.cast_mul, Int.cast_pow, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, ← sqrt_cast_eq_cpow,
    div_pow, div_mul_eq_mul_div]
  rfl

theorem quadraticTwist_primePower_unitary_of_ramified {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (v : RationalEulerPlace)
    (hc : (rationalPlacePrime v).Coprime (2 * I.conductor E))
    (hgood : rationalPlaceGoodAt E v) (hramified : jacobiSym d (rationalPlacePrime v) = 0)
    (k : ℕ) :
    ((twistAt E d).val.LFunction (rationalPlacePrime v ^ k) : ℂ) /
      ((rationalPlacePrime v ^ k : ℕ) : ℂ) ^ (1 / 2 : ℂ) =
        PowerSeries.coeff k 1 := by
  simpa [hramified] using quadraticTwist_primePower_unitary P E hd hs v hc hgood k

/-- At a good prime outside the omitted set, the actual normalized incomplete
twist has the signed Satake series, with constant series one in the ramified case. -/
theorem primeExpansion_incompleteTwistCoefficients {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (v : RationalEulerPlace)
    (hc : (rationalPlacePrime v).Coprime (2 * I.conductor E))
    (hgood : rationalPlaceGoodAt E v) :
    let p := rationalPlacePrime v
    let γ : ℂ := jacobiSym d p
    primeExpansion (rationalPlacePrime_prime v) (incompleteTwistCoefficients I E d) =
      BivariateEulerMatch.columnXFactor (γ * P.alpha E p) (γ * P.beta E p) := by
  dsimp only
  ext k
  rw [primeExpansion_coeff]
  have h₀ := pow_ne_zero k (rationalPlacePrime_prime v).ne_zero
  simpa only [incompleteTwistCoefficients, toArithmeticFunction, coe_mk,
    ite_eq_right h₀, ite_eq_left (hc.pow_left k)] using
    quadraticTwist_primePower_unitary P E hd hs v hc hgood k

/-- Coprime truncation and unitary normalization preserve multiplicativity of the
arithmetic coefficients of the actual twist. -/
theorem incompleteTwistCoefficients_isMultiplicative (I : CurveInvariants)
    (E : RationalCurve) (d : ℤ) : (incompleteTwistCoefficients I E d).IsMultiplicative := by
  have hmul := rationalLFunction_isMultiplicative (twistAt E d)
  have hA (n : ℕ) (hn : n ≠ 0) : incompleteTwistCoefficients I E d n =
      if n.Coprime (2 * I.conductor E) then
        ((twistAt E d).val.LFunction n : ℂ) / (n : ℂ) ^ (1 / 2 : ℂ) else 0 := by
    simp only [incompleteTwistCoefficients, toArithmeticFunction, coe_mk, ite_eq_right hn]
  apply ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr
  constructor
  · rw [hA 1 one_ne_zero, ite_eq_left (Nat.coprime_one_left _), hmul.map_one, Int.cast_one,
      Nat.cast_one, Complex.one_cpow, div_one]
  · intro m n hm hn hcoprime
    rw [hA _ (mul_ne_zero hm hn), hA m hm, hA n hn]
    by_cases hmI : m.Coprime (2 * I.conductor E)
    · by_cases hnI : n.Coprime (2 * I.conductor E)
      · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hmI, hnI⟩),
          ite_eq_left hmI, ite_eq_left hnI, hmul.map_mul_of_coprime hcoprime,
          Int.cast_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, mul_div_mul_comm]
      · rw [ite_eq_right (fun h => hnI (Nat.coprime_mul_iff_left.mp h).2),
          ite_eq_right hnI, mul_zero]
    · rw [ite_eq_right (fun h => hmI (Nat.coprime_mul_iff_left.mp h).1),
        ite_eq_right hmI, zero_mul]

end
end AbcLFunctions.DirichletSide
