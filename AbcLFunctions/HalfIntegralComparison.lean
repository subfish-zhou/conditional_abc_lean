import AbcLFunctions.HalfIntegralTwist

namespace AbcLFunctions.RankinSelberg
noncomputable section

/-- The positive-twist version of the coefficient identity in §3.4. The eigenform
and its Waldspurger formula belong to the negative twist of the original curve. -/
theorem positive_twist_waldspurger_weight (F : TateLevelFrickeForms) (E : RationalCurve)
    {a : ℕ} (ha : Squarefree a) (b : ℕ → ℂ) {c : ℝ}
    (hT : let P := F.paperDoubleDirichlet.inputs
      let W := twistAt E (-1)
      ∀ p, p.Prime → p.Coprime (2*curveAlgorithmicConductor W) → ∀ n : ℕ,
        b (p^2*n) + (jacobiSym (-(n:ℤ)) p : ℂ)*b n +
          (if p^2 ∣ n then (p:ℂ)*b (n/p^2) else 0) =
            (Real.sqrt p : ℂ)*(P.alpha W p+P.beta W p)*b n)
    (hW : ‖b (negativeTwistDiscriminantAbs a)‖^2 / Real.sqrt (negativeTwistDiscriminantAbs a) =
      c*F.bsdInvariants.centralValue (twistAt E (a:ℤ))) (m : ℕ) (hm : m ≠ 0)
    (hc : m.Coprime (2*curveAlgorithmicConductor E)) :
    let D := negativeTwistDiscriminantAbs a
    ‖b (D*m^2)‖^2/Real.sqrt (D*m^2:ℕ) =
      c*F.bsdInvariants.centralValue (twistAt E (a:ℤ))*
        lastSquareWeight F.paperDoubleDirichlet.inputs E (a:ℤ) m := by
  let W := twistAt E (-1)
  have htw : twistAt W (-(a:ℤ)) = twistAt E (a:ℤ) := by
    rw [show W = _ from rfl,twistAt_twistAt_eq_product E (by decide)
      (neg_ne_zero.mpr (Int.natCast_ne_zero.mpr ha.ne_zero))]
    simp
  have hdiv := auxiliaryTwist_residueClassModulus_dvd F E (κ := -1) (by simp) (by simp)
  have hcW := (DirichletSide.coprime_residueClassModulus_iff (I := F.bsdInvariants) W m).mp
    (((DirichletSide.coprime_residueClassModulus_iff (I := F.bsdInvariants) E m).mpr hc).coprime_dvd_right hdiv)
  have h := negative_twist_waldspurger_weight F.paperDoubleDirichlet.inputs W ha b hT
    (htw.symm ▸ hW) m hm hcW
  simpa only [htw,lastSquareWeight_neg_twist F E (a:ℤ) m hm hc,W] using h

/-- Changing the denominator from |d|m² to |D|m² and restoring the omitted
Euler factors in §3.4, with complex exponent w and either sign of d. -/
theorem discriminant_weight_comparison {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {d : ℤ} (hd : TwistAdmissible (I.conductor E) d)
    (m : ℕ) (w : ℂ) :
    let a := d.natAbs
    let D := negativeTwistDiscriminantAbs a
    P.incompleteL E d (1/2) / ((a*m^2 : ℕ):ℂ)^w =
      ((D:ℂ)/a)^w * (I.lFunction (twistAt E d) 1 / ((D*m^2 : ℕ):ℂ)^w) *
        rationalOmittedPolynomialProduct (twistAt E d) (2*I.conductor E) 1 := by
  let a := d.natAbs
  let D := negativeTwistDiscriminantAbs a
  have ha : a ≠ 0 := Int.natAbs_ne_zero.mpr hd.1
  have hD : D ≠ 0 := by unfold D negativeTwistDiscriminantAbs; split <;> simp [ha]
  have hDpow : (D:ℂ)^w ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hD))
  change _ = ((D:ℂ)/a)^w * (_ / ((D*m^2:ℕ):ℂ)^w) * _
  rw [P.incompleteL_eq_rational E hd,rationalIncompleteL,show (1/2:ℂ)+1/2=1 by norm_num]
  have hratio : ((D:ℂ) / a)^w = (D:ℂ)^w / (a:ℂ)^w := by
    simpa only [Complex.ofReal_natCast] using
      Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg D) (Nat.cast_nonneg a) w
  simp only [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, hratio]
  field_simp [hDpow]
  ring

end
end AbcLFunctions.RankinSelberg
