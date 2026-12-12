import AbcLFunctions.DoubleDirichlet

/-! The summand and class recombination for the s-reflection. -/

namespace AbcLFunctions

/-- The one-variable twist equation and the proved correction equation combine
to give exactly the change of the second exponent in the s-reflection. -/
theorem DirichletInputs.term_reflectA {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (s w : ℂ) (i : ℤ × ℕ) (B : ℂ)
    (hL : TwistAdmissible (I.conductor E) i.1 →
      P.incompleteL E i.1 s = B * (i.1.natAbs : ℂ) ^ (1 - 2 * s) * P.incompleteL E i.1 (1 - s)) :
    P.term E s w i = B * P.term E (LocalFactors.reflectA (s, w)).1 (LocalFactors.reflectA (s, w)).2 i := by
  classical
  by_cases hi : SeriesIndex (I.conductor E) i
  · have hd : i.1.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hi.1.1
    have hm : i.2 ≠ 0 := hi.2.1.ne'
    let x : ℂ := ((i.1.natAbs * i.2 ^ 2 : ℕ) : ℂ)
    have hx : x ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero hd (pow_ne_zero _ hm))
    have hpow : (i.1.natAbs : ℂ) ^ (1 - 2 * s) * (i.2 : ℂ) ^ (2 * (1 - 2 * s)) =
        x ^ (1 - 2 * s) := by
      have hmPow : (i.2 : ℂ) ^ (2 * (1 - 2 * s)) = ((i.2 : ℂ) ^ (2 : ℕ)) ^ (1 - 2 * s) := by
        simpa only [Nat.cast_ofNat] using Complex.natCast_cpow_natCast_mul i.2 2 (1 - 2 * s)
      have hmCast : ((i.2 ^ (2 : ℕ) : ℕ) : ℂ) = (i.2 : ℂ) ^ (2 : ℕ) := Nat.cast_pow _ _
      rw [hmPow, ← hmCast]
      simpa only [x, Nat.cast_mul] using
        (Complex.natCast_mul_natCast_cpow i.1.natAbs (i.2 ^ 2) (1 - 2 * s)).symm
    have hexp : x ^ w = x ^ (w + 2 * s - 1) * x ^ (1 - 2 * s) := by
      rw [← Complex.cpow_add _ _ hx, show w + 2 * s - 1 + (1 - 2 * s) = w by ring]
    have hxpow : x ^ (1 - 2 * s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hx)
    simp only [DirichletInputs.term, ite_eq_left hi, LocalFactors.reflectA]
    rw [hL hi.1, P.correction_functionalEquation E i.1 hm]
    change (B * (i.1.natAbs : ℂ) ^ (1 - 2 * s) * P.incompleteL E i.1 (1 - s)) *
      ((i.2 : ℂ) ^ (2 * (1 - 2 * s)) * P.correction E i.1 i.2 (1 - s)) / x ^ w =
        B * (P.incompleteL E i.1 (1 - s) * P.correction E i.1 i.2 (1 - s) / x ^ (w + 2 * s - 1))
    rw [show (B * (i.1.natAbs : ℂ) ^ (1 - 2 * s) * P.incompleteL E i.1 (1 - s)) *
        ((i.2 : ℂ) ^ (2 * (1 - 2 * s)) * P.correction E i.1 i.2 (1 - s)) =
        (B * (P.incompleteL E i.1 (1 - s) * P.correction E i.1 i.2 (1 - s))) *
          ((i.1.natAbs : ℂ) ^ (1 - 2 * s) * (i.2 : ℂ) ^ (2 * (1 - 2 * s))) by ring,
      hpow, hexp, mul_div_mul_right _ _ hxpow, mul_div_assoc]
  · simp [DirichletInputs.term, hi]

end AbcLFunctions
