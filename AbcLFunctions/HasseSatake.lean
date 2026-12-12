import AbcLFunctions.IncompleteFromFull
import AbcLFunctions.TwistEulerCoefficients

/-! Identification of the good local Hasse trace with the coefficient of the
formal elliptic Euler product. The bad local polynomials already satisfy the
trace bound, so the comparison does not use a conductor convention. -/

namespace AbcLFunctions

open WeierstrassCurve

theorem rationalLFunction_primePower (E : RationalCurve) (v : RationalEulerPlace) (k : ℕ) :
    E.val.LFunction (rationalPlacePrime v ^ k) =
      PowerSeries.coeff k (PowerSeries.invOfUnit (rationalPlacePolynomial E v : PowerSeries ℤ) 1) := by
  rw [← primeExpansion_coeff (rationalPlacePrime_prime v), primeExpansion_rationalLFunction]

theorem rationalLFunction_prime (E : RationalCurve) (v : RationalEulerPlace) :
    E.val.LFunction (rationalPlacePrime v) = -(rationalPlacePolynomial E v).coeff 1 := by
  rw [← pow_one (rationalPlacePrime v), rationalLFunction_primePower,
    PowerSeries.coeff_invOfUnit]
  have hdiag : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  norm_num [hdiag, PowerSeries.coeff_zero_eq_constantCoeff]

theorem rationalLFunction_prime_of_goodReduction (E : RationalCurve) (v : RationalEulerPlace)
    (hv : rationalPlaceGoodAt E v) :
    E.val.LFunction (rationalPlacePrime v) = (rationalPlacePrime v : ℤ) + 1 -
      Nat.card ((reduction (v.adicCompletionIntegers ℚ)
        ((E.val.baseChange (v.adicCompletion ℚ)).minimal
          (v.adicCompletionIntegers ℚ))).toAffine.Point) := by
  rw [rationalLFunction_prime]
  unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
  unfold rationalPlaceGoodAt at hv
  rw [ite_eq_left hv, rationalPlace_residue_card]
  norm_num [Polynomial.coeff_one]

/-- The finite-field Hasse theorem in the integer form of the trace square. -/
def FiniteFieldHasseBound : Prop :=
  ∀ (F : Type) [Field F] [Finite F] (W : WeierstrassCurve F) [W.IsElliptic],
    ((Nat.card W.toAffine.Point : ℤ) - ((Nat.card F : ℤ) + 1)) ^ 2 ≤ 4 * (Nat.card F : ℤ)

theorem rationalLFunction_prime_sq_le_of_hasse (hHasse : FiniteFieldHasseBound)
    (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    (E.val.LFunction p : ℝ) ^ 2 ≤ 4 * (p : ℝ) := by
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
  let R := v.adicCompletionIntegers ℚ
  let W := (E.val.baseChange (v.adicCompletion ℚ)).minimal R
  have hq : 2 ≤ rationalPlacePrime v := (rationalPlacePrime_prime v).two_le
  by_cases hv : rationalPlaceGoodAt E v
  · let : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero ((rationalPlace_residue_card v).symm ▸
        (rationalPlacePrime_prime v).ne_zero)
    let : (W.reduction R).IsElliptic :=
      (hasGoodReduction_iff_isElliptic_reduction R).mp hv
    have h := hHasse (IsLocalRing.ResidueField R) (W.reduction R)
    change ((_ : ℤ) - ((Nat.card (IsLocalRing.ResidueField R) : ℤ) + 1)) ^ 2 ≤
      4 * (Nat.card (IsLocalRing.ResidueField R) : ℤ) at h
    rw [show Nat.card (IsLocalRing.ResidueField R) = rationalPlacePrime v from
      rationalPlace_residue_card v, sub_sq_comm] at h
    rw [rationalLFunction_prime_of_goodReduction E v hv]
    exact_mod_cast h
  · rw [rationalLFunction_prime]
    unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
    unfold rationalPlaceGoodAt at hv
    rw [ite_eq_right hv]
    have hq' : (2 : ℝ) ≤ rationalPlacePrime v := by exact_mod_cast hq
    split_ifs <;> norm_num [Polynomial.coeff_one] <;> linarith

/-- The Hasse bound over finite fields supplies the actual Satake parameters
used by the elliptic Euler product. -/
noncomputable def rationalSatakeData (hHasse : FiniteFieldHasseBound) (I : CurveInvariants) :
    SatakeData I :=
  SatakeData.ofHasse I (fun E _ hp _ => rationalLFunction_prime_sq_le_of_hasse hHasse E hp)

end AbcLFunctions

