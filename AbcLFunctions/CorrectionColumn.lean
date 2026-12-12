import AbcLFunctions.BivariateEulerMatch
import AbcLFunctions.DirichletRearrangement

open scoped BigOperators
open ArithmeticFunction PowerSeries

namespace AbcLFunctions.DirichletSide

noncomputable section

/-- The finite Dirichlet convolution factor for the correction in (2.9). -/
def sCorrectionCoefficients {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) (m : ℕ) : ArithmeticFunction ℂ :=
  ∏ p ∈ m.primeFactors, ofPowerSeries p
    (BivariateEulerMatch.correctionPolynomial (p : ℂ) (P.alpha E p) (P.beta E p)
      (jacobiSym d p : ℂ) (m.factorization p) : PowerSeries ℂ)

private theorem sqrt_mul_cpow_neg {p : ℕ} (hp : p.Prime) (s : ℂ) :
    (Real.sqrt p : ℂ) * (p : ℂ) ^ (-s) = (p : ℂ) ^ ((1 / 2 : ℂ) - s) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsqrt : (Real.sqrt p : ℂ) = (p : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hp0.le, Complex.ofReal_natCast]
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [hsqrt, ← Complex.cpow_add _ _ hpC, sub_eq_add_neg]
  push_cast
  rfl

/-- The exact correction in (1.2) is the Dirichlet series of the finite coefficients
of the column polynomials, with the stated normalization of the (s) variable. -/
theorem sCorrectionCoefficients_eval {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) (m : ℕ) (s : ℂ) :
    LSeriesSummable (sCorrectionCoefficients P E d m) s ∧
      LSeries (sCorrectionCoefficients P E d m) s = P.correction E d m s := by
  have h := polynomialEulerProduct_eval m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p => BivariateEulerMatch.correctionPolynomial (p : ℂ) (P.alpha E p) (P.beta E p)
      (jacobiSym d p : ℂ) (m.factorization p)) s
  refine ⟨h.1, h.2.trans ?_⟩
  unfold DirichletInputs.correction
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
  have hq : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp0).ne'
  have hq2 : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp0.le, Complex.ofReal_natCast]
  rw [BivariateEulerMatch.eval_correctionPolynomial _ _ _ _ _ _ hq hq2, sqrt_mul_cpow_neg hp',
    LocalFactors.correctionSeries_eq_invOfUnit]
  rfl

/-- The unitary normalization of the incomplete arithmetic coefficients of the twist. -/
def incompleteTwistCoefficients (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) : ArithmeticFunction ℂ :=
  toArithmeticFunction fun n => if n.Coprime (2 * I.conductor E) then
    ((twistAt E d).val.LFunction n : ℂ) / (n : ℂ) ^ (1 / 2 : ℂ) else 0

theorem incompleteTwistCoefficients_LSeries (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) (s : ℂ) :
    LSeries (incompleteTwistCoefficients I E d) s = incompleteLSeries I E d s := by
  unfold LSeries incompleteLSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn,
    Complex.cpow_add _ _ hnC, mul_comm ((n : ℂ) ^ s)]
  simp only [incompleteTwistCoefficients, toArithmeticFunction, coe_mk, ite_eq_right hn]
  split <;> simp_all [div_div]

theorem incompleteTwistCoefficients_summable (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) {s : ℂ} (hs : 4 < s.re) : LSeriesSummable (incompleteTwistCoefficients I E d) s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1, fun n hn => ?_⟩
  rw [show ((4 : ℝ) - 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul]
  simp only [incompleteTwistCoefficients, toArithmeticFunction, coe_mk, ite_eq_right hn]
  split
  · rw [norm_div, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
    have h : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    exact (div_le_self (norm_nonneg _) (Real.one_le_rpow h (by norm_num))).trans
      (norm_rationalLFunction_le_cube (twistAt E d) hn)
  · simp

end

end AbcLFunctions.DirichletSide
