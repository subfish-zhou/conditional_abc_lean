/-
The square-fibre formula is from Tau Ceti, d91980bd, and the quartic character
identity is from PaperLib's JacobsthalSum/KatreRajwade, 73c76b4b (Apache 2.0).
-/
import AbcLFunctions.QuadraticPointCount
import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.NumberTheory.MulChar.Lemmas

/-! Quartic Jacobi sums for every nonzero coefficient of y² = x³ + A x. -/

namespace AbcLFunctions
open WeierstrassCurve Finset
noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem sum_comp_mul_sq {M : Type*} [AddCommGroup M] (hF : ringChar F ≠ 2) {a : F} (ha : a ≠ 0)
    (g : F → M) : ∑ t : F, g (a * t ^ 2) = ∑ u : F, (1 + quadraticChar F (a * u)) • g u := by
  -- Group by `s = t²`, which has `χ s + 1` square roots, then substitute `u = a s`.
  have hfib : ∑ t : F, g (a * t ^ 2) = ∑ s : F, (quadraticChar F s + 1) • g (a * s) := by
    rw [← sum_fiberwise univ (fun t : F ↦ t ^ 2) (fun t ↦ g (a * t ^ 2))]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [sum_congr rfl fun t ht ↦ by rw [(mem_filter.1 ht).2], sum_const,
      ← natCast_zsmul, ← quadraticChar_card_sqrts hF s, Set.toFinset_ofPred]
  rw [hfib]
  refine Fintype.sum_bijective (a * ·) (mulLeft_bijective₀ a ha) _ _ fun s ↦ ?_
  rw [← mul_assoc, ← sq, map_mul, quadraticChar_sq_one' ha, one_mul, add_comm (1 : ℤ)]

private lemma mulChar_sq_eq_quadraticChar_complex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {χ : MulChar F ℂ} (hχ : orderOf χ = 4) :
    χ ^ 2 = (quadraticChar F).ringHomComp (Int.castRingHom ℂ) := by
  let qχ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  rw [MulChar.eq_iff hg]
  have hχ2_ne : χ ^ 2 ≠ 1 := pow_ne_one_of_lt_orderOf (by decide) (by omega)
  have hχ2_sq : ((χ ^ 2) (g : F)) ^ 2 = 1 := by
    have h4 : χ ^ 4 = 1 := hχ ▸ pow_orderOf_eq_one χ
    calc ((χ ^ 2) (g : F)) ^ 2 = ((χ ^ 2) ^ 2) (g : F) :=
          (MulChar.pow_apply' (χ ^ 2) (by decide : 2 ≠ 0) (g : F)).symm
      _ = (χ ^ 4) (g : F) := by rw [← pow_mul]
      _ = 1 := by rw [h4]; exact MulChar.one_apply g.isUnit
  have hχ2_val : (χ ^ 2) (g : F) = -1 := by
    rcases sq_eq_one_iff.mp hχ2_sq with h1 | hm1
    · exfalso
      apply hχ2_ne
      rw [MulChar.eq_iff hg, MulChar.one_apply g.isUnit]
      exact h1
    · exact hm1
  have hq_sq : (qχ (g : F)) ^ 2 = 1 := by
    change ((quadraticChar F (g : F) : ℂ)) ^ 2 = 1
    exact_mod_cast quadraticChar_sq_one g.ne_zero
  have hq_val : qχ (g : F) = -1 := by
    rcases sq_eq_one_iff.mp hq_sq with h1 | hm1
    · exfalso
      apply quadraticChar_ne_one hF
      rw [MulChar.eq_iff hg, MulChar.one_apply g.isUnit]
      exact Int.cast_injective (α := ℂ) (by simpa [qχ] using h1)
    · exact hm1
  rw [hχ2_val, hq_val]

/-- For odd characteristic and an order-four character χ, the Frobenius trace
of every nonsingular short quartic twist is the negative of a Jacobi sum
and its conjugate. The coefficient A can be any nonzero field element. -/
theorem quartic_jacobi_trace (W : WeierstrassCurve F) [W.IsElliptic] [W.IsShortNF]
    (hF : ringChar F ≠ 2) (h₆ : W.a₆ = 0) (hA : W.a₄ ≠ 0)
    (χ : MulChar F ℂ) (hχ : orderOf χ = 4) :
    let η := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
    let z := χ (-W.a₄) * η W.a₄ * jacobiSum χ η
    (W.frobeniusTrace : ℂ) = -(z + star z) := by
  let A := W.a₄
  let η := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hA₀ : A ≠ 0 := hA
  have hχ2 : χ^2 = η := mulChar_sq_eq_quadraticChar_complex hF hχ
  have hχ4 : χ^4 = 1 := hχ ▸ pow_orderOf_eq_one χ
  have hcube : η * χ = χ⁻¹ := by
    rw [← hχ2, eq_inv_iff_mul_eq_one]
    calc χ^2 * χ * χ = χ^4 := by group
         _ = 1 := hχ4
  have hηinv : η⁻¹ = η := by
    rw [← hχ2, inv_eq_iff_mul_eq_one]
    simpa only [← pow_add] using hχ4
  have hi : (-A)⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hA)
  let z := χ (-A) * η A * jacobiSum χ η
  have hs (x : F) : χ (x^2) = η x := by
    rw [map_pow, ← MulChar.pow_apply' χ (by decide : 2 ≠ 0), hχ2]
  have hq (t : F) : (quadraticChar F t : ℂ) = η t := rfl
  have hneg : η (-1 : F) = 1 := by
    have hd := MulChar.orderOf_dvd_card_sub_one F χ
    rw [hχ] at hd
    have hc := Fintype.one_lt_card (α := F)
    have hsq := FiniteField.isSquare_neg_one_iff (F := F)
    have hh : quadraticChar F (-1 : F) = 1 :=
      (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr (hsq.mpr (by omega))
    rw [← hq, hh, Int.cast_one]
  let f (y : F) := χ (-A * y) * η (A * (1-y))
  have ft (x : F) : f ((-A)⁻¹ * x^2) = η (x^3 + A*x) := by
    have h₁ : -A * ((-A)⁻¹*x^2) = x^2 := by field_simp [hA₀]
    have h₂ : A * (1 - (-A)⁻¹*x^2) = x^2 + A := by field_simp [hA₀]; ring
    rw [show x^3 + A*x = x*(x^2 + A) by ring, map_mul]
    dsimp only [f]
    rw [h₁, h₂, hs]
  have hscale : η ((-A)⁻¹) = η A := by
    rw [← MulChar.inv_apply', hηinv, show -A = -1 * A by ring, map_mul, hneg, one_mul]
  have hj : star (jacobiSum χ η) = jacobiSum χ⁻¹ η := by
    rw [← starRingEnd_apply, ← jacobiSum_ringHomComp]
    congr 1
    exact MulChar.star_eq_inv _
  have hc (t : F) : star (χ t) = χ⁻¹ t := MulChar.star_apply' χ t
  have he (t : F) : star (η t) = η t := (MulChar.star_apply' η t).trans (DFunLike.congr_fun hηinv t)
  have hsum : (∑ x : F, η (x^3 + A*x)) = z + star z := by
    simp_rw [← ft]
    rw [sum_comp_mul_sq hF hi f]
    dsimp only [z]
    rw [star_mul, star_mul, hj, hc, he, jacobiSum, jacobiSum]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    have hy : η y * χ y = χ⁻¹ y := DFunLike.congr_fun hcube y
    have ha : η A * χ (-A) = χ⁻¹ (-A) := by
      have h : η (-A) * χ (-A) = χ⁻¹ (-A) := DFunLike.congr_fun hcube _
      have hηA : η (-A) = η A := by rw [show -A = -1 * A by ring, map_mul, hneg, one_mul]
      rwa [hηA] at h
    rw [zsmul_eq_mul, Int.cast_add, Int.cast_one, hq]
    simp only [f, map_mul, hscale]
    rw [← hy, ← ha]
    ring
  rw [W.frobeniusTrace_eq_card_point, short_trace_eq_neg_quadraticChar_sum W hF,
    Int.cast_neg, Int.cast_sum]
  simp only [h₆, add_zero, hq]
  exact congrArg Neg.neg hsum

end
end AbcLFunctions
