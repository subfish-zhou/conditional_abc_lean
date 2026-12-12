import AbcLFunctions.IncompleteFromFull
import AbcLFunctions.InitialTube

/-! The twist-series coefficients and the Lindelöf hypothesis are independent
of the ordering of the Satake roots and of the choice of continuation. -/

namespace AbcLFunctions

open PowerSeries

private theorem localCorrectionSeries_swap (p : ℕ) (α β γ u : ℂ) :
    localCorrectionSeries p α β γ u = localCorrectionSeries p β α γ u := by
  unfold localCorrectionSeries
  dsimp only
  rw [add_comm β α,
    mul_right_comm (1 - X) (1 - C (β ^ 2 * u ^ 2) * X) (1 - C (α ^ 2 * u ^ 2) * X)]

private theorem eq_or_swap_of_sum_product {α β α' β' : ℂ}
    (hs : α + β = α' + β') (hp : α * β = 1) (hp' : α' * β' = 1) :
    (α = α' ∧ β = β') ∨ (α = β' ∧ β = α') := by
  have h : (α - α') * (α - β') = 0 := by
    linear_combination α * hs - hp + hp'
  rcases mul_eq_zero.mp h with h | h
  · have he := sub_eq_zero.mp h
    exact Or.inl ⟨he, by linear_combination hs - he⟩
  · have he := sub_eq_zero.mp h
    exact Or.inr ⟨he, by linear_combination hs - he⟩

/-- The correction polynomial in (2.2) depends on the elliptic trace and the
unordered Satake pair at each prime retained in the series. -/
theorem DirichletInputs.correction_eq_of_admissible {I : CurveInvariants} (P Q : DirichletInputs I)
    (E : RationalCurve) (s : ℂ) {i : ℤ × ℕ} (hi : SeriesIndex (I.conductor E) i) :
    P.correction E i.1 i.2 s = Q.correction E i.1 i.2 s := by
  unfold DirichletInputs.correction
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hc := hi.2.2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  have hq : (Real.sqrt p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp'.pos)).ne'
  have hsum := mul_left_cancel₀ hq ((P.satake_trace E p hp' hc).trans
    (Q.satake_trace E p hp' hc).symm)
  rcases eq_or_swap_of_sum_product hsum (P.satake_product E p hp' hc)
      (Q.satake_product E p hp' hc) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [ha, hb]
  · rw [ha, hb, localCorrectionSeries_swap p (Q.beta E p) (Q.alpha E p)]

theorem DirichletInputs.term_eq {I : CurveInvariants} (P Q : DirichletInputs I)
    (E : RationalCurve) (s w : ℂ) (i : ℤ × ℕ) :
    P.term E s w i = Q.term E s w i := by
  unfold DirichletInputs.term
  by_cases hi : SeriesIndex (I.conductor E) i
  · rw [ite_eq_left hi, ite_eq_left hi, P.correction_eq_of_admissible Q E s hi,
      P.incompleteL_eq_rational E hi.1, Q.incompleteL_eq_rational E hi.1]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- Every continuation of the genuine double series gives the same off-pole
values for a fixed conductor, even when its auxiliary inputs differ. -/
theorem DoubleDirichlet.z_eq_canonical {I : CurveInvariants} (D D' : DoubleDirichlet I)
    (E : RationalCurve) {z : ℂ × ℂ} (hz : LocalFactors.polarFactor z ≠ 0) :
    D.Z E z.1 z.2 = D'.Z E z.1 z.2 :=
  D.z_eq_off_poles_of_term_eq D' E (D.inputs.term_eq D'.inputs E) hz

theorem DoubleDirichlet.lindelofBound_iff {I : CurveInvariants}
    (D D' : DoubleDirichlet I) (θ : ℝ) :
    LindelofBound D θ ↔ LindelofBound D' θ := by
  have heq (E : RationalCurve) (t : ℝ) :
      D.Z E (1 / 2) (criticalLine t) = D'.Z E (1 / 2) (criticalLine t) := by
    apply D.z_eq_canonical D' E (z := (1 / 2, criticalLine t))
    have hv : LocalFactors.polarCoordinate (1 / 2, criticalLine t) = criticalLine t := by
      unfold LocalFactors.polarCoordinate
      ring
    have h₀ : criticalLine t ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      norm_num at h'
    have h₁ : 1 - criticalLine t ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      norm_num at h'
    unfold LocalFactors.polarFactor
    rw [hv]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₁) h₀) h₁
  unfold LindelofBound
  simp only [heq]

end AbcLFunctions
