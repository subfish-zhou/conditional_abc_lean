import AbcLFunctions.IncompleteFromFull
import AbcLFunctions.FirstReflection
import AbcLFunctions.DirichletCharacterFE

namespace AbcLFunctions

open Complex

noncomputable section

/-- The archimedean factor of the weight-two Hasse–Weil L-function, in unitary
coordinates. -/
def ellipticGammaFactor (s : ℂ) : ℂ := Gammaℂ (s + 1 / 2) / 2

theorem ellipticGammaFactor_ne_zero {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    ellipticGammaFactor s ≠ 0 := by
  have hp : 0 < (s + 1 / 2).re := by simp; linarith
  unfold ellipticGammaFactor
  rw [Gammaℂ_def]
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) (Gamma_ne_zero_of_re_pos hp))
    (by norm_num)
  exact cpow_ne_zero_iff.mpr (Or.inl
    (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)))

/-- Complete the actual Hasse–Weil continuation in the coordinate with center
`1 / 2`. -/
def rationalCompletedTwist (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) (s : ℂ) : ℂ :=
  (I.conductor (twistAt E d) : ℂ) ^ ((s + 1 / 2) / 2) *
    ellipticGammaFactor s * I.lFunction (twistAt E d) (s + 1 / 2)

/-- The s-reflection multiplier after splitting off the squarefree part of the
twist conductor. The finite factors are the actual canonical Euler polynomials. -/
def rationalIncompleteReflectionFactor (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) (Q : ℕ) (ε : ℂ) (s : ℂ) : ℂ :=
  (Q : ℂ) ^ (1 / 2 - s) * ε *
    (ellipticGammaFactor (1 - s) / ellipticGammaFactor s) *
    (rationalOmittedPolynomialProduct (twistAt E d) (2 * I.conductor E) (s + 1 / 2) /
      rationalOmittedPolynomialProduct (twistAt E d) (2 * I.conductor E) (1 - s + 1 / 2))

/-- Extract precisely the conductor power and the omitted Euler ratio from a
completed Hasse–Weil reflection. The reflected polynomial is required to be
nonzero at the point of division. -/
theorem rationalIncompleteL_reflect (I : CurveInvariants) (E : RationalCurve)
    {d : ℤ} {Q : ℕ} (hcond : I.conductor (twistAt E d) = Q * d.natAbs ^ 2)
    (s ε : ℂ) (hs : -(1 / 2 : ℝ) < s.re)
    (hFE : rationalCompletedTwist I E d s = ε * rationalCompletedTwist I E d (1 - s))
    (hEuler : rationalOmittedPolynomialProduct (twistAt E d) (2 * I.conductor E)
      (1 - s + 1 / 2) ≠ 0) :
    rationalIncompleteL I E d s = rationalIncompleteReflectionFactor I E d Q ε s *
      (d.natAbs : ℂ) ^ (1 - 2 * s) * rationalIncompleteL I E d (1 - s) := by
  let N := I.conductor (twistAt E d)
  have hN₀ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (I.conductor_pos _).ne'
  have hN (z : ℂ) : (N : ℂ)^z ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hN₀)
  have hγ := ellipticGammaFactor_ne_zero hs
  have hcombine : ((N : ℂ) ^ ((s + 1 / 2) / 2)) * (N : ℂ) ^ (1 / 2 - s) =
      (N : ℂ) ^ ((1 - s + 1 / 2) / 2) := by
    rw [← cpow_add _ _ hN₀]
    congr 1
    ring
  have hsplit : (N : ℂ) ^ (1 / 2 - s) =
      (Q : ℂ) ^ (1 / 2 - s) * (d.natAbs : ℂ) ^ (1 - 2 * s) := by
    change I.conductor (twistAt E d) = Q * d.natAbs ^ 2 at hcond
    change (I.conductor (twistAt E d) : ℂ) ^ (1 / 2 - s) = _
    rw [hcond, Nat.cast_mul, natCast_mul_natCast_cpow, Nat.cast_pow]
    congr 1
    rw [show (1 - 2 * s : ℂ) = (2 : ℕ) * (1 / 2 - s) by push_cast; ring,
      natCast_cpow_natCast_mul]
  have hl : I.lFunction (twistAt E d) (s + 1 / 2) =
      ε * (N : ℂ) ^ (1 / 2 - s) *
        (ellipticGammaFactor (1 - s) / ellipticGammaFactor s) *
        I.lFunction (twistAt E d) (1 - s + 1 / 2) := by
    apply mul_left_cancel₀ (hN ((s + 1 / 2) / 2))
    apply mul_left_cancel₀ hγ
    rw [show ellipticGammaFactor s *
      ((N : ℂ) ^ ((s + 1 / 2) / 2) * I.lFunction (twistAt E d) (s + 1 / 2)) =
      rationalCompletedTwist I E d s by unfold rationalCompletedTwist; ring, hFE]
    unfold rationalCompletedTwist
    dsimp only [N] at hcombine ⊢
    rw [← hcombine]
    field_simp [hγ]
  unfold rationalIncompleteL rationalIncompleteReflectionFactor
  rw [hl, hsplit]
  nth_rw 1 [← div_mul_cancel₀ (rationalOmittedPolynomialProduct (twistAt E d)
    (2 * I.conductor E) (s + 1 / 2)) hEuler]
  ring

/-- Express the actual Dirichlet input using the incomplete twist reflection. -/
theorem DirichletInputs.incompleteL_reflect_of_completed
    {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    {d : ℤ} (hd : TwistAdmissible (I.conductor E) d) {Q : ℕ}
    (hcond : I.conductor (twistAt E d) = Q * d.natAbs ^ 2) (s ε : ℂ)
    (hs : -(1 / 2 : ℝ) < s.re)
    (hFE : rationalCompletedTwist I E d s = ε * rationalCompletedTwist I E d (1 - s))
    (hEuler : rationalOmittedPolynomialProduct (twistAt E d) (2 * I.conductor E)
      (1 - s + 1 / 2) ≠ 0) :
    P.incompleteL E d s = rationalIncompleteReflectionFactor I E d Q ε s *
      (d.natAbs : ℂ) ^ (1 - 2 * s) * P.incompleteL E d (1 - s) := by
  rw [P.incompleteL_eq_rational E hd]
  exact rationalIncompleteL_reflect I E hcond s ε hs hFE hEuler

/-- Apply the arithmetic reflection multiplier to one genuine summand of
the double Dirichlet series. -/
theorem DirichletInputs.term_reflectA_of_completed
    {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (i : ℤ × ℕ) {Q : ℕ} (hcond : I.conductor (twistAt E i.1) = Q * i.1.natAbs ^ 2)
    (s w ε : ℂ) (hs : -(1 / 2 : ℝ) < s.re)
    (hFE : rationalCompletedTwist I E i.1 s = ε * rationalCompletedTwist I E i.1 (1 - s))
    (hEuler : rationalOmittedPolynomialProduct (twistAt E i.1) (2 * I.conductor E)
      (1 - s + 1 / 2) ≠ 0) :
    P.term E s w i = rationalIncompleteReflectionFactor I E i.1 Q ε s *
      P.term E (LocalFactors.reflectA (s, w)).1 (LocalFactors.reflectA (s, w)).2 i :=
  P.term_reflectA E s w i _ fun hd => P.incompleteL_reflect_of_completed E hd hcond s ε hs hFE hEuler

end

end AbcLFunctions

