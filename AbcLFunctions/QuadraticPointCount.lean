import AbcLFunctions.LocalEuler
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-! Finite-field point counts and the Frobenius trace of a quadratic twist. -/

open WeierstrassCurve

namespace AbcLFunctions

variable {F : Type*} [Field F]

/-- The quadratic character is unchanged by an isomorphism of finite fields. -/
theorem quadraticChar_ringEquiv [Fintype F] [DecidableEq F] {K : Type*} [Field K]
    [Fintype K] [DecidableEq K] (e : F ≃+* K) (a : F) :
    quadraticChar K (e a) = quadraticChar F a := by
  have hs : IsSquare (e a) ↔ IsSquare a :=
    ⟨fun h => by simpa only [RingEquiv.symm_apply_apply] using h.map e.symm,
      fun h => h.map e⟩
  simp only [quadraticChar_apply, quadraticCharFun, e.map_eq_zero_iff, hs]

private theorem two_ne_zero_of_ringChar_ne_two (hF : ringChar F ≠ 2) : (2 : F) ≠ 0 := by
  intro h
  apply Ring.neg_one_ne_one_of_char_ne_two hF
  linear_combination -h

/-- The cubic on the right-hand side after completing the square. -/
private def squareCubic (W : WeierstrassCurve F) (x : F) : F :=
  x ^ 3 + W.b₂ / 4 * x ^ 2 + W.b₄ / 2 * x + W.b₆ / 4

private theorem equation_iff_squareCubic (W : WeierstrassCurve F) (hF : ringChar F ≠ 2)
    (x y : F) : W.toAffine.Equation x y ↔
      (y + (W.a₁ * x + W.a₃) / 2) ^ 2 = squareCubic W x := by
  have h₂ : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  have h₄ : (4 : F) ≠ 0 := by
    simpa only [show (4 : F) = 2 ^ (2 : ℕ) by ring] using pow_ne_zero (2 : ℕ) h₂
  have hdiff : (y + (W.a₁ * x + W.a₃) / 2) ^ 2 - squareCubic W x =
      y ^ 2 + W.a₁ * x * y + W.a₃ * y - (x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆) := by
    simp only [squareCubic, b₂, b₄, b₆]
    field_simp [h₂, h₄]
    ring
  rw [Affine.equation_iff]
  exact ⟨fun h => sub_eq_zero.mp (hdiff.trans (sub_eq_zero.mpr h)),
    fun h => sub_eq_zero.mp (hdiff.symm.trans (sub_eq_zero.mpr h))⟩

private def completedSquareFibreEquiv (W : WeierstrassCurve F) (hF : ringChar F ≠ 2) (x : F) :
    {y : F // W.toAffine.Equation x y} ≃ {y : F // y ^ 2 = squareCubic W x} where
  toFun y := ⟨y + (W.a₁ * x + W.a₃) / 2,
    (equation_iff_squareCubic W hF x y).mp y.property⟩
  invFun y := ⟨y - (W.a₁ * x + W.a₃) / 2,
    (equation_iff_squareCubic W hF x _).mpr (by simpa only [sub_add_cancel] using y.property)⟩
  left_inv y := Subtype.ext (add_sub_cancel_right _ _)
  right_inv y := Subtype.ext (sub_add_cancel _ _)

private theorem trace_eq_neg_sum [Fintype F] [DecidableEq F] (W : WeierstrassCurve F) [W.IsElliptic]
    (hF : ringChar F ≠ 2) :
    (Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) =
      -(∑ x : F, quadraticChar F (squareCubic W x)) := by
  classical
  have hcount : Nat.card W.toAffine.Point =
      (∑ x : F, Nat.card {y : F // W.toAffine.Equation x y}) + 1 := by
    rw [Nat.card_congr (W.toAffine.pointEquiv)]
    change Nat.card (Option {xy : F × F // W.toAffine.Equation xy.1 xy.2}) = _
    rw [Finite.card_option,
      Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype W.toAffine.Equation)]
    simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hFib (x : F) : (Nat.card {y : F // W.toAffine.Equation x y} : ℤ) =
      quadraticChar F (squareCubic W x) + 1 := by
    rw [Nat.card_congr (completedSquareFibreEquiv W hF x)]
    change (Nat.card ↥{y : F | y ^ 2 = squareCubic W x} : ℤ) = _
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
    exact quadraticChar_card_sqrts hF (squareCubic W x)
  rw [hcount, Nat.card_eq_fintype_card (α := F), Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  simp_rw [hFib]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

/-- The trace of a short nonsingular equation over an odd finite field,
written as a character sum in its two coefficients. -/
theorem short_trace_eq_neg_quadraticChar_sum [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F) [W.IsElliptic] [W.IsShortNF] (hF : ringChar F ≠ 2) :
    (Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ) =
      -∑ x : F, quadraticChar F (x^3 + W.a₄*x + W.a₆) := by
  rw [trace_eq_neg_sum W hF]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  have h₂ := two_ne_zero_of_ringChar_ne_two hF
  have h₄ : (4:F) ≠ 0 := by
    rw [show (4:F) = 2^2 by ring]
    exact pow_ne_zero _ h₂
  simp only [squareCubic, b₂_of_isShortNF, b₄_of_isShortNF, b₆_of_isShortNF,
    zero_div, zero_mul, add_zero]
  field_simp

private theorem squareCubic_twist_mul (W : WeierstrassCurve F) (hF : ringChar F ≠ 2) (d x : F) :
    squareCubic (completedSquareTwist W d) (d * x) = d ^ 3 * squareCubic W x := by
  have h₂ : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hF
  have h₄ : (4 : F) ≠ 0 := by
    simpa only [show (4 : F) = 2 ^ (2 : ℕ) by ring] using pow_ne_zero (2 : ℕ) h₂
  simp only [squareCubic, completedSquareTwist, b₂, b₄, b₆, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_add, add_zero]
  field_simp [h₂, h₄]

/-- Twisting an elliptic Weierstrass model over a finite field of odd characteristic
multiplies its Frobenius trace by the quadratic character of the twisting parameter. -/
theorem finiteFieldFrobeniusTrace_completedSquareTwist [Fintype F] [DecidableEq F]
    (W : WeierstrassCurve F)
    [W.IsElliptic] (hF : ringChar F ≠ 2) (d : F) (hd : d ≠ 0) :
    (Nat.card F : ℤ) + 1 - (Nat.card (completedSquareTwist W d).toAffine.Point : ℤ) =
      quadraticChar F d * ((Nat.card F : ℤ) + 1 - (Nat.card W.toAffine.Point : ℤ)) := by
  classical
  have : (completedSquareTwist W d).IsElliptic := ⟨by
    rw [completedSquareTwist_discriminant W d (two_ne_zero_of_ringChar_ne_two hF)]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hd)).mul W.isUnit_Δ⟩
  rw [trace_eq_neg_sum _ hF, trace_eq_neg_sum W hF]
  have hchange : (∑ x : F, quadraticChar F (squareCubic (completedSquareTwist W d) (d * x))) =
      ∑ x : F, quadraticChar F (squareCubic (completedSquareTwist W d) x) :=
    Equiv.sum_comp (Units.mk0 d hd).mulLeft
      (fun x => quadraticChar F (squareCubic (completedSquareTwist W d) x))
  rw [← hchange, mul_neg]
  simp_rw [squareCubic_twist_mul W hF, map_mul, map_pow, pow_succ _ 2,
    quadraticChar_sq_one hd, one_mul, Finset.mul_sum]

end AbcLFunctions
