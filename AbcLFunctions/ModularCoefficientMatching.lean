import AbcLFunctions.GeometricMain
import AbcLFunctions.TwistEulerCoefficients

/-! Identify the entire Fourier expansion of an attached form by its local Euler factors. -/

namespace AbcLFunctions

open ArithmeticFunction PowerSeries UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable section

private theorem gamma0_strictPeriod_one (N : ℕ) :
    (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp

private def modularCoefficients {N : ℕ} (f : Gamma0WeightTwo N) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n => (qExpansion 1 f).coeff n

private theorem modularCoefficients_apply {N : ℕ} (f : Gamma0WeightTwo N) (n : ℕ) :
    modularCoefficients f n = (qExpansion 1 f).coeff n := by
  by_cases hn : n = 0
  · subst n
    rw [(modularCoefficients f).map_zero, CuspFormClass.qExpansion_coeff_zero f one_pos
      (gamma0_strictPeriod_one N)]
  · change (if n = 0 then 0 else (qExpansion 1 f).coeff n) = _
    exact ite_eq_right hn

/-- Multiplicativity and the local Euler polynomial identities determine every
Fourier coefficient of an attached form, including the constant term. -/
theorem qExpansion_eq_of_matching_localEuler {N : ℕ} (f : Gamma0WeightTwo N) (E : RationalCurve)
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (hMul : ∀ m n : ℕ, m.Coprime n → (qExpansion 1 f).coeff (m * n) =
      (qExpansion 1 f).coeff m * (qExpansion 1 f).coeff n)
    (hLocal : ∀ v : RationalEulerPlace,
      PowerSeries.map (Int.castRingHom ℂ) (rationalPlacePolynomial E v : PowerSeries ℤ) *
        PowerSeries.mk (fun j => (qExpansion 1 f).coeff (rationalPlacePrime v ^ j)) = 1) :
    ∀ n, (qExpansion 1 f).coeff n = (E.val.LFunction n : ℂ) := by
  let a := modularCoefficients f
  let b : ArithmeticFunction ℂ := ↑E.val.LFunction
  have ha : a.IsMultiplicative := by
    constructor
    · rw [show a 1 = (qExpansion 1 f).coeff 1 from modularCoefficients_apply f 1, hOne]
    · intro m n hmn
      simpa only [a, modularCoefficients_apply] using hMul m n hmn
  have hb : b.IsMultiplicative := (rationalLFunction_isMultiplicative E).intCast
  have h : a = b := by
    apply (IsMultiplicative.eq_iff_eq_on_prime_powers a ha b hb).mpr
    intro p j hp
    obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
    let Q : PowerSeries ℂ :=
      PowerSeries.map (Int.castRingHom ℂ) (rationalPlacePolynomial E v : PowerSeries ℤ)
    let F : PowerSeries ℂ := PowerSeries.mk (fun j => (qExpansion 1 f).coeff (rationalPlacePrime v ^ j))
    let G : PowerSeries ℂ := PowerSeries.map (Int.castRingHom ℂ)
      (primeExpansion (rationalPlacePrime_prime v) E.val.LFunction)
    have hG : Q * G = 1 := by
      have h₀ : (rationalPlacePolynomial E v : PowerSeries ℤ).constantCoeff = 1 := by
        rw [← coeff_zero_eq_constantCoeff, Polynomial.coeff_coe, rationalPlacePolynomial_coeff_zero]
      rw [show Q * G = PowerSeries.map (Int.castRingHom ℂ)
        ((rationalPlacePolynomial E v : PowerSeries ℤ) * primeExpansion (rationalPlacePrime_prime v) E.val.LFunction) by
          exact (map_mul _ _ _).symm,
        primeExpansion_rationalLFunction, mul_invOfUnit _ _ h₀, map_one]
    have hFG : F = G := by
      calc
        F = F * (Q * G) := by rw [hG, mul_one]
        _ = (Q * F) * G := by ac_rfl
        _ = G := by rw [show Q * F = 1 from hLocal v, one_mul]
    have hc := congrArg (PowerSeries.coeff j) hFG
    change coeff j (PowerSeries.mk _) = coeff j (PowerSeries.map _ _) at hc
    rw [coeff_mk, coeff_map, primeExpansion_coeff] at hc
    simpa only [a, b, modularCoefficients_apply, Int.coe_castRingHom, intCoe_apply] using hc
  intro n
  rw [← modularCoefficients_apply f n, show a n = b n from congrArg (fun c : ArithmeticFunction ℂ => c n) h]
  exact intCoe_apply

theorem rationalPlacePolynomial_at_level (E : RationalCurve) (v : RationalEulerPlace) :
    rationalPlacePolynomial E v =
      1 - Polynomial.C (E.val.LFunction (rationalPlacePrime v)) * Polynomial.X +
        Polynomial.C (if (rationalPlacePrime v) ∣ curveAlgorithmicConductor E then 0 else
          (rationalPlacePrime v : ℤ)) * Polynomial.X ^ 2 := by
  classical
  have hg := rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v
  rw [rationalLFunction_prime]
  unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
  unfold rationalPlaceGoodAt at hg
  by_cases hd : rationalPlacePrime v ∣ curveAlgorithmicConductor E
  · have hbad := fun h => hg.mp h hd
    rw [ite_eq_left hd]
    simp only [ite_eq_right hbad]
    split_ifs <;> simp [Polynomial.coeff_one, sub_eq_add_neg]
  · have hgood := hg.mpr hd
    simp [hgood, hd, Polynomial.coeff_one, rationalPlace_residue_card]

/-- The first two prime-power coefficients detect the primes of bad reduction,
including primes at which the linear Euler coefficient is zero. -/
theorem rationalLFunction_prime_square (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    E.val.LFunction (p ^ 2) = E.val.LFunction p ^ 2 -
      (if p ∣ curveAlgorithmicConductor E then 0 else (p : ℤ)) := by
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
  let P := primeExpansion (rationalPlacePrime_prime v) E.val.LFunction
  have h₀ : (rationalPlacePolynomial E v : PowerSeries ℤ).constantCoeff = 1 :=
    (Polynomial.constantCoeff_coe _).trans (rationalPlacePolynomial_coeff_zero E v)
  have h : (rationalPlacePolynomial E v : PowerSeries ℤ) * P = 1 := by
    rw [show P = _ from primeExpansion_rationalLFunction E v, mul_invOfUnit _ _ h₀]
  rw [rationalPlacePolynomial_at_level] at h
  push_cast at h
  rw [add_mul, sub_mul, one_mul, mul_assoc (C _), mul_assoc (C _)] at h
  have hc := congrArg (coeff 2) h
  have hX : coeff 2 (X * P) = coeff 1 P := by simp
  have hX₂ : coeff 2 (X ^ 2 * P) = coeff 0 P := coeff_X_pow_mul P 2 0
  simp only [map_add, map_sub, coeff_C_mul, hX, hX₂, P, primeExpansion_coeff, pow_one,
    pow_zero, rationalLFunction_coeff_one, mul_one, coeff_one, OfNat.ofNat_ne_zero,
    ite_false] at hc
  linear_combination hc

private theorem quadraticEuler_mul_mk (a b : ℂ) (c : ℕ → ℂ)
    (h₀ : c 0 = 1) (h₁ : c 1 = a) (h : ∀ j, c (j + 2) = a * c (j + 1) - b * c j) :
    (1 - C a * X + C b * X ^ 2) * PowerSeries.mk c = 1 := by
  ext j
  rw [add_mul, sub_mul, one_mul, mul_assoc (C a), mul_assoc (C b)]
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_mk]
  cases j with
  | zero => simp [h₀]
  | succ j =>
    cases j with
    | zero =>
      have hX : coeff 1 (X * PowerSeries.mk c) = c 0 := by simp
      simp [hX, h₀, h₁]
    | succ j =>
      have hX : coeff (j + 2) (X * PowerSeries.mk c) = c (j + 1) := by
        simpa only [pow_one, coeff_mk, Nat.add_comm, Nat.add_left_comm] using
          (coeff_X_pow_mul (PowerSeries.mk c) 1 (j + 1))
      rw [hX]
      simp [h]

/-- For a normalized weight-two form, the usual multiplicativity
and Hecke recurrences reduce the all-index comparison to the first coefficient at
each prime. The recurrence uses degree one at multiplicative primes and degree
zero when the first coefficient vanishes at additive primes. -/
theorem qExpansion_eq_of_prime_coefficients (E : RationalCurve) {N : ℕ}
    (f : Gamma0WeightTwo N)
    (hOne : (qExpansion 1 f).coeff 1 = 1)
    (hMul : ∀ m n : ℕ, m.Coprime n → (qExpansion 1 f).coeff (m * n) =
      (qExpansion 1 f).coeff m * (qExpansion 1 f).coeff n)
    (hPrime : ∀ p : ℕ, p.Prime → (qExpansion 1 f).coeff p = (E.val.LFunction p : ℂ))
    (hRec : ∀ p : ℕ, p.Prime → ∀ j : ℕ, (qExpansion 1 f).coeff (p ^ (j + 2)) =
      (qExpansion 1 f).coeff p * (qExpansion 1 f).coeff (p ^ (j + 1)) -
        (if p ∣ curveAlgorithmicConductor E then 0 else (p : ℂ)) * (qExpansion 1 f).coeff (p ^ j)) :
    ∀ n, (qExpansion 1 f).coeff n = (E.val.LFunction n : ℂ) := by
  classical
  apply qExpansion_eq_of_matching_localEuler f E hOne hMul
  intro v
  let p := rationalPlacePrime v
  have hp : p.Prime := rationalPlacePrime_prime v
  rw [rationalPlacePolynomial_at_level]
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C,
    Polynomial.coe_X, Polynomial.coe_pow, map_add, map_sub, map_mul, map_one, map_pow, PowerSeries.map_C,
    PowerSeries.map_X, Int.coe_castRingHom, Int.cast_ite, Int.cast_zero, Int.cast_natCast]
  rw [← hPrime p hp]
  exact quadraticEuler_mul_mk _ _ _ (by simpa using hOne) (by simp [p]) (hRec p hp)

/-- A Tate-level normalized family can be attached by checking the first
coefficient at each prime and the Hecke coefficient identities. -/
def TateLevelFrickeForms.ofPrimeCoefficients
    (f : ∀ E : RationalCurve, Gamma0WeightTwo (curveAlgorithmicConductor E))
    (η : RationalCurve → ℂ)
    (hOne : ∀ E, (qExpansion 1 (f E)).coeff 1 = 1)
    (hMul : ∀ E m n, m.Coprime n → (qExpansion 1 (f E)).coeff (m * n) =
      (qExpansion 1 (f E)).coeff m * (qExpansion 1 (f E)).coeff n)
    (hPrime : ∀ E p, p.Prime → (qExpansion 1 (f E)).coeff p = (E.val.LFunction p : ℂ))
    (hRec : ∀ E p, p.Prime → ∀ j : ℕ, (qExpansion 1 (f E)).coeff (p ^ (j + 2)) =
      (qExpansion 1 (f E)).coeff p * (qExpansion 1 (f E)).coeff (p ^ (j + 1)) -
        (if p ∣ curveAlgorithmicConductor E then 0 else (p : ℂ)) * (qExpansion 1 (f E)).coeff (p ^ j))
    (hFricke : ∀ E, let _ : NeZero (curveAlgorithmicConductor E) := ⟨curveAlgorithmicConductor_ne_zero E⟩
      (f E : ℍ → ℂ) ∣[(2 : ℤ)] TauCeti.frickeGL ℝ (curveAlgorithmicConductor E) = η E • (f E : ℍ → ℂ)) :
    TateLevelFrickeForms where
  form := f
  eigenvalue := η
  coeff_eq E := qExpansion_eq_of_prime_coefficients E (f E) (hOne E) (hMul E) (hPrime E) (hRec E)
  fricke_eq := hFricke

end
end AbcLFunctions
