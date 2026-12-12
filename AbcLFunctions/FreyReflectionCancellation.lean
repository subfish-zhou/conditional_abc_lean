import AbcLFunctions.RankinReflectionBounds

namespace AbcLFunctions.DirichletSide

open scoped BigOperators Classical

variable {G : Type*} [CommGroup G] [Fintype G]

/-- Translation of a class in a local subgroup kills the Fourier coefficient
whenever that translation leaves the multiplier unchanged and changes the character. -/
theorem reflection_fourier_sum_eq_zero (a : G → ℂ) (χ : ProjectionChar G) (h : G)
    (ha : ∀ C, a (h*C) = a C) (hχ : χ (Additive.ofMul h) ≠ 1) :
    ∑ C : G, a C * χ (Additive.ofMul C) = 0 := by
  apply eq_zero_of_mul_eq_self_left hχ
  rw [Finset.mul_sum]
  calc
    _ = ∑ C : G, a (h*C) * χ (Additive.ofMul (h*C)) := by
      apply Finset.sum_congr rfl
      intro C _
      rw [ha, ofMul_mul, AddChar.map_add_eq_mul]
      ring
    _ = _ := Equiv.sum_comp (Equiv.mulLeft h) (fun C => a C * χ (Additive.ofMul C))

/-- The middle reflection in §4.2 receives contributions only from characters
trivial on the local subgroup along which its multiplier is invariant. -/
theorem sReflectionMatrix_eq_sum_trivial_on (A : ProjectionChar G → G → ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) (ψ ξ : ProjectionChar G) (H : Subgroup G)
    (hA : ∀ h ∈ H, ∀ C, A ξ (h*C) = A ξ C) :
    sReflectionMatrix A u ψ ξ = (Fintype.card G : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.filter (fun χ : ProjectionChar G => ∀ h ∈ H, χ (Additive.ofMul h) = 1),
        (∑ C : G, A ξ C * χ (Additive.ofMul C)) * u (ψ+χ) ξ := by
  rw [sReflectionMatrix, wReflectionMatrix, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  congr 1
  apply (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
  intro χ hmem hχ
  obtain ⟨h,hh,hne⟩ : ∃ h ∈ H, χ (Additive.ofMul h) ≠ 1 := by
    simpa using hχ
  rw [reflection_fourier_sum_eq_zero _ _ h (hA h hh) hne, zero_mul]

/-- After cancellation the bound on the reflected vector need only hold for
the surviving characters; the prefactor counts exactly those characters. -/
theorem sReflectionMatrix_bound_trivial_on (A : ProjectionChar G → G → ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) (ψ ξ : ProjectionChar G) (H : Subgroup G)
    (hA : ∀ h ∈ H, ∀ C, A ξ (h*C) = A ξ C) {a b : ℝ} (hbound : ∀ C, ‖A ξ C‖ ≤ a)
    (hu : ∀ χ : ProjectionChar G, (∀ h ∈ H, χ (Additive.ofMul h) = 1) → ‖u (ψ+χ) ξ‖ ≤ b) :
    ‖sReflectionMatrix A u ψ ξ‖ ≤
      ((Finset.univ.filter (fun χ : ProjectionChar G => ∀ h ∈ H, χ (Additive.ofMul h) = 1)).card : ℝ)
        * a * b := by
  let s := Finset.univ.filter (fun χ : ProjectionChar G => ∀ h ∈ H, χ (Additive.ofMul h) = 1)
  have hc : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha := (norm_nonneg _).trans (hbound 1)
  have hcχ (χ : ProjectionChar G) : ‖∑ C : G, A ξ C * χ (Additive.ofMul C)‖ ≤ Fintype.card G * a := by
    calc
      _ ≤ _ := norm_sum_le _ _
      _ ≤ ∑ _ : G, a := by
        apply Finset.sum_le_sum
        intro C _
        simpa only [norm_mul,AddChar.norm_apply,mul_one] using hbound C
      _ = _ := by simp
  rw [sReflectionMatrix_eq_sum_trivial_on A u ψ ξ H hA, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ∑ _χ ∈ s, (Fintype.card G*a*b) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hc.le)
      apply (norm_sum_le ..).trans (Finset.sum_le_sum ?_)
      intro χ hχ
      rw [norm_mul]
      exact mul_le_mul (hcχ χ) (hu χ (Finset.mem_filter.mp hχ).2) (norm_nonneg _) (mul_nonneg hc.le ha)
    _ = _ := by
      change _ = (s.card:ℝ)*a*b
      simp only [Finset.sum_const,nsmul_eq_mul]
      field_simp

end AbcLFunctions.DirichletSide
