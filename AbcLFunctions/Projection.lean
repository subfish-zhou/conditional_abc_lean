import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Finite character projection in §2.2

The projection identity holds for every finite abelian group. For the square
class application, the additional exponent-two property makes each character
equal to its complex conjugate. Projection applies to finite truncations and,
when the character-twisted sums are summable, to the full series.
-/

namespace AbcLFunctions

open scoped BigOperators ComplexConjugate

/-- Complex-valued characters on a finite abelian group. The additive type
tag lets us use Mathlib's finite Pontryagin duality. -/
abbrev ProjectionChar (G : Type*) [CommGroup G] := AddChar (Additive G) ℂ

section Projection

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]

/-- The unnormalized character orthogonality used in (2.5). -/
theorem sum_projection_char (g C : G) :
    ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C⁻¹) * ψ (Additive.ofMul g) =
      if g = C then (Fintype.card G : ℂ) else 0 := by
  have heq : Additive.ofMul C⁻¹ + Additive.ofMul g = 0 ↔ g = C := by
    change C⁻¹ * g = 1 ↔ g = C
    exact inv_mul_eq_one.trans eq_comm
  simpa only [ofMul_mul, AddChar.map_add_eq_mul, heq, Fintype.card_additive] using
    AddChar.sum_apply_eq_ite (Additive.ofMul (C⁻¹ * g))

/-- Equation (2.5), expressing the indicator of a single class as an average. -/
theorem class_indicator_eq_character_average (g C : G) :
    (if g = C then (1 : ℂ) else 0) = (Fintype.card G : ℂ)⁻¹ *
      ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C⁻¹) * ψ (Additive.ofMul g) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [sum_projection_char]
  split_ifs <;> simp [hcard]

/-- The conjugate version of (2.5) as written in the paper. -/
theorem class_indicator_eq_character_average_conj (g C : G) :
    (if g = C then (1 : ℂ) else 0) = (Fintype.card G : ℂ)⁻¹ *
      ∑ ψ : ProjectionChar G, conj (ψ (Additive.ofMul C)) * ψ (Additive.ofMul g) := by
  simpa only [ofMul_inv, AddChar.map_neg_eq_conj] using
    class_indicator_eq_character_average g C

variable {ι : Type*}

/-- Apply the class indicator to a finite sum and interchange the two sums. -/
theorem project_finite_sum (indices : Finset ι) (classOf : ι → G) (value : ι → ℂ) (C : G) :
    (∑ i ∈ indices.filter (fun i => classOf i = C), value i) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C⁻¹) *
        (∑ i ∈ indices, ψ (Additive.ofMul (classOf i)) * value i) := by
  calc
    (∑ i ∈ indices.filter (fun i => classOf i = C), value i) =
        ∑ i ∈ indices, (if classOf i = C then (1 : ℂ) else 0) * value i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs <;> simp
    _ = ∑ i ∈ indices, ((Fintype.card G : ℂ)⁻¹ *
          ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C⁻¹) *
            ψ (Additive.ofMul (classOf i))) * value i := by
      simp_rw [class_indicator_eq_character_average]
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ i ∈ indices, ∑ ψ : ProjectionChar G,
          ψ (Additive.ofMul C⁻¹) * (ψ (Additive.ofMul (classOf i)) * value i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, Finset.sum_mul]
      simp_rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]

/-- Equation (2.8) for a finite truncation, with real-valued characters on
an elementary abelian two-group. -/
theorem project_finite_sum_of_exponent_two (hG : ∀ g : G, g ^ (2 : ℕ) = 1)
    (indices : Finset ι) (classOf : ι → G) (value : ι → ℂ) (C : G) :
    (∑ i ∈ indices.filter (fun i => classOf i = C), value i) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) *
        (∑ i ∈ indices, ψ (Additive.ofMul (classOf i)) * value i) := by
  have hC : C⁻¹ = C := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hG C)
  simpa only [hC] using project_finite_sum indices classOf value C

/-- Equation (2.8) wherever the character-twisted summands are summable. -/
theorem project_tsum_of_exponent_two (hG : ∀ g : G, g ^ (2 : ℕ) = 1)
    (classOf : ι → G) (value : ι → ℂ) (C : G)
    (hs : ∀ ψ : ProjectionChar G,
      Summable (fun i => ψ (Additive.ofMul (classOf i)) * value i)) :
    (∑' i, if classOf i = C then value i else 0) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) *
        (∑' i, ψ (Additive.ofMul (classOf i)) * value i) := by
  classical
  have hpoint (i : ι) : (if classOf i = C then value i else 0) =
      (Fintype.card G : ℂ)⁻¹ * ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) *
        (ψ (Additive.ofMul (classOf i)) * value i) := by
    have h := project_finite_sum_of_exponent_two hG ({i} : Finset ι) classOf value C
    simpa only [Finset.sum_filter, Finset.sum_singleton] using h
  have hscaled (ψ : ProjectionChar G) (_ : ψ ∈ Finset.univ) :
      Summable (fun i => ψ (Additive.ofMul C) * (ψ (Additive.ofMul (classOf i)) * value i)) :=
    (hs ψ).mul_left _
  calc
    (∑' i, if classOf i = C then value i else 0) =
      ∑' i, (Fintype.card G : ℂ)⁻¹ * ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) *
        (ψ (Additive.ofMul (classOf i)) * value i) := tsum_congr hpoint
    _ = _ := by
      rw [tsum_mul_left, Summable.tsum_finsetSum hscaled]
      simp_rw [tsum_mul_left]

omit [Fintype G] [DecidableEq G] in
/-- A character on the local square-class group sees the class of the
squarefree part in a factorization of the form `n₀m²`. -/
theorem character_mul_square (hG : ∀ g : G, g ^ (2 : ℕ) = 1)
    (ψ : ProjectionChar G) (g m : G) :
    ψ (Additive.ofMul (g * m ^ (2 : ℕ))) = ψ (Additive.ofMul g) := by
  rw [hG, mul_one]

omit [DecidableEq G] in
/-- A uniform bound for the character-twisted sums also bounds their projection. -/
theorem norm_character_average_le (C : G) (z : ProjectionChar G → ℂ) {B : ℝ}
    (h : ∀ ψ, ‖z ψ‖ ≤ B) :
    ‖(Fintype.card G : ℂ)⁻¹ *
      ∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) * z ψ‖ ≤ B := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ ψ : ProjectionChar G,
          ‖ψ (Additive.ofMul C) * z ψ‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard.le)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _ψ : ProjectionChar G, B := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hcard.le)
      apply Finset.sum_le_sum
      intro ψ _
      simpa only [norm_mul, AddChar.norm_apply, one_mul] using h ψ
    _ = B := by
      rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, Fintype.card_additive,
        nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hcard.ne', one_mul]

end Projection

end AbcLFunctions

