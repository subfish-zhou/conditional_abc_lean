import AbcLFunctions.CharacterFirstMatrix

/-! The Fourier matrix bounds and central reflection in Proposition 3.5. -/

namespace AbcLFunctions.DirichletSide

open scoped BigOperators

variable {G : Type*} [CommGroup G] [Fintype G]

/-- The normalized character matrix contributes only one factor of the
class number in maximum norm, uniformly in the underlying finite group. -/
theorem wReflectionMatrix_row_bound (A : ProjectionChar G → G → ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) {a b : ℝ}
    (ψ ξ : ProjectionChar G) (hA : ∀ C, ‖A ψ C‖ ≤ a) (hu : ∀ η, ‖u ψ η‖ ≤ b) :
    ‖wReflectionMatrix A u ψ ξ‖ ≤ (Fintype.card G : ℝ) * a * b := by
  classical
  have hc : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha := (norm_nonneg (A ψ 1)).trans (hA 1)
  rw [wReflectionMatrix, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ C : G, ∑ η : ProjectionChar G,
        ‖A ψ C * η (Additive.ofMul C) * u ψ (ξ + η)‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _C : G, ∑ _η : ProjectionChar G, a*b := by
      gcongr with C _ η _
      simp only [norm_mul, AddChar.norm_apply, mul_one]
      exact mul_le_mul (hA C) (hu (ξ+η)) (norm_nonneg _) ha
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, AddChar.card_eq,
        Fintype.card_additive]
      field_simp

/-- The normalized character matrix contributes only one factor of the
class number in maximum norm, uniformly in the underlying finite group. -/
theorem wReflectionMatrix_entry_bound (A : ProjectionChar G → G → ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) {a b : ℝ}
    (hA : ∀ ψ C, ‖A ψ C‖ ≤ a) (hu : ∀ ψ ξ, ‖u ψ ξ‖ ≤ b)
    (ψ ξ : ProjectionChar G) :
    ‖wReflectionMatrix A u ψ ξ‖ ≤ (Fintype.card G : ℝ) * a * b :=
  wReflectionMatrix_row_bound A u ψ ξ (hA ψ) (hu ψ)

/-- The elliptic matrix acts on the other character index with the same bound. -/
theorem sReflectionMatrix_entry_bound (A : ProjectionChar G → G → ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) {a b : ℝ}
    (hA : ∀ ψ C, ‖A ψ C‖ ≤ a) (hu : ∀ ψ ξ, ‖u ψ ξ‖ ≤ b)
    (ψ ξ : ProjectionChar G) :
    ‖sReflectionMatrix A u ψ ξ‖ ≤ (Fintype.card G : ℝ) * a * b :=
  wReflectionMatrix_entry_bound A _ hA (fun χ η => hu η χ) ξ ψ

/-- The three reflections act at exactly the same complex argument, including
its imaginary part. The hypotheses are the two functional equations on their
respective half-planes, as furnished by the vector continuation. -/
theorem central_bab_reflection {V : Type*} (H : ℂ × ℂ → V) (a b : ℂ → V → V)
    (ha : ∀ z : ℂ × ℂ, z.1.re < 3/4 → H z = a z.1 (H (LocalFactors.reflectA z)))
    (hb : ∀ z : ℂ × ℂ, z.2.re < 3/4 → H z = b z.2 (H (LocalFactors.reflectB z)))
    (w : ℂ) (hw : w.re < 3/4) :
    H (1/2,w) = b w (a w (b w (H (1/2,1-w)))) := by
  have h₁ : LocalFactors.reflectB (1/2,w) = (w,1-w) := by
    unfold LocalFactors.reflectB; congr 1; ring
  have h₂ : LocalFactors.reflectA (w,1-w) = (1-w,w) := by
    unfold LocalFactors.reflectA; congr 1; ring
  have h₃ : LocalFactors.reflectB (1-w,w) = (1/2,1-w) := by
    unfold LocalFactors.reflectB; congr 1; ring
  rw [hb (1/2,w) hw, h₁, ha (w,1-w) hw, h₂, hb (1-w,w) hw, h₃]

end AbcLFunctions.DirichletSide
