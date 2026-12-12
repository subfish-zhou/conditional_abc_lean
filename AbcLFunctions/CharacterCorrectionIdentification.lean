import AbcLFunctions.CharacterSeriesOverlap

/-! Identify the finite correction for a coefficient twist with the correction for the
corresponding quadratic twist of the curve. -/

namespace AbcLFunctions.DirichletSide
open ArithmeticFunction PowerSeries

noncomputable section

/-- Pointwise twisting by a Dirichlet character preserves Dirichlet convolution. -/
def characterTwistHom {k : ℕ} (ξ : DirichletCharacter ℂ k) :
    ArithmeticFunction ℂ →* ArithmeticFunction ℂ where
  toFun a := ⟨fun n => ξ (n : ZMod k) * a n, by simp⟩
  map_one' := by
    ext n
    change ξ (n : ZMod k) * (1 : ArithmeticFunction ℂ) n = _
    by_cases h : n = 1 <;> simp [h]
  map_mul' a b := by
    ext n
    change ξ (n : ZMod k) * (a*b) n = _
    simp only [ArithmeticFunction.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    change ξ (n : ZMod k) * (a v.1 * b v.2) = _
    rw [← (Nat.mem_divisorsAntidiagonal.mp hv).1, Nat.cast_mul, map_mul]
    exact mul_mul_mul_comm ..

theorem characterTwistHom_ofPowerSeries {k p : ℕ} (ξ : DirichletCharacter ℂ k) (hp : p.Prime)
    (f : PowerSeries ℂ) :
    characterTwistHom ξ (ofPowerSeries p f) = ofPowerSeries p (PowerSeries.rescale (ξ (p : ZMod k)) f) := by
  ext n
  change ξ (n : ZMod k) * (ofPowerSeries p f) n = _
  by_cases h : ∃ j, p^j = n
  · obtain ⟨j,rfl⟩ := h
    rw [ofPowerSeries_apply_pow hp.one_lt, ofPowerSeries_apply_pow hp.one_lt, coeff_rescale, Nat.cast_pow, map_pow]
  · rw [ofPowerSeries_apply hp.one_lt, ofPowerSeries_apply hp.one_lt, Function.extend_apply' _ _ _ h,
      Function.extend_apply' _ _ _ h]
    exact mul_zero _

theorem characterTwist_sCorrectionCoefficients {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {k m : ℕ} (ξ : DirichletCharacter ℂ k) (κ d : ℤ)
    (hroot : ∀ p ∈ m.primeFactors, ξ (p : ZMod k) = (jacobiSym κ p : ℂ))
    (hunit : ∀ p ∈ m.primeFactors, ξ (p : ZMod k)^2 = 1) :
    (fun n : ℕ => ξ (n : ZMod k)) * (sCorrectionCoefficients P E d m : ℕ → ℂ) =
      (sCorrectionCoefficients P E (κ*d) m : ℕ → ℂ) := by
  change ((characterTwistHom ξ (sCorrectionCoefficients P E d m) : ArithmeticFunction ℂ) : ℕ → ℂ) = _
  apply congrArg (fun a : ArithmeticFunction ℂ => (a : ℕ → ℂ))
  rw [sCorrectionCoefficients, sCorrectionCoefficients, map_prod]
  apply Finset.prod_congr rfl
  intro p hp
  rw [characterTwistHom_ofPowerSeries ξ (Nat.prime_of_mem_primeFactors hp)]
  congr 1
  let γ := (jacobiSym d p : ℂ)
  let e := ξ (p : ZMod k)
  have he : e^2 = 1 := hunit p hp
  have hγ : (jacobiSym (κ*d) p : ℂ) = γ*e := by
    rw [jacobiSym.mul_left, Int.cast_mul, mul_comm]
    exact congrArg (γ * ·) (hroot p hp).symm
  rw [hγ, ← BivariateEulerMatch.correctionPolynomial_comp _ _ _ γ e he]
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.comp_C_mul_X_coeff]
  ring

end
end AbcLFunctions.DirichletSide
