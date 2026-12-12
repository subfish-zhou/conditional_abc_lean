import AbcLFunctions.IncompleteFromFull

/-! Compact bounds for the incomplete functions used in the first moment. -/

namespace AbcLFunctions

open scoped BigOperators

/-- A compact power bound in the conductor for the full Hasse–Weil L-function
and a polynomial conductor bound imply the polynomial twist bound for the
actual incomplete continuation. The omitted primes depend only on `E`. -/
theorem DirichletInputs.incomplete_compact_growth_of_conductor {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) (r : ℕ)
    (hFull : ∀ A : ℝ, 0 < A → ∃ C κ : ℝ, 0 ≤ C ∧ 0 ≤ κ ∧ ∀ (d : ℤ) (u : ℂ),
      TwistAdmissible (I.conductor E) d → 1 ≤ u.re → ‖u‖ ≤ A →
      ‖I.lFunction (twistAt E d) u‖ ≤ C * (I.conductor (twistAt E d) : ℝ) ^ κ)
    (hLevel : ∃ B : ℝ, 0 < B ∧ ∀ d : ℤ, TwistAdmissible (I.conductor E) d →
      (I.conductor (twistAt E d) : ℝ) ≤ B * (d.natAbs : ℝ) ^ r) :
    ∀ A : ℝ, 0 < A → ∃ C κ : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ A → ∀ d : ℤ, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ κ := by
  intro A hA
  obtain ⟨C, κ, hC, hκ, hFull⟩ := hFull (A + 1) (by positivity)
  obtain ⟨B, hB, hLevel⟩ := hLevel
  let M := 2 * I.conductor E
  let F : ℝ := ∏ v ∈ rationalOmittedPlaces M,
    (1 + (rationalPlacePrime v : ℝ) ^ 2 + (rationalPlacePrime v : ℝ))
  have hF : 0 ≤ F := by
    dsimp only [F]
    positivity
  refine ⟨C * B ^ κ * F, (r : ℝ) * κ, by positivity, fun s hs hsA d hd => ?_⟩
  let u : ℂ := s + 1 / 2
  have hhalf : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by
    norm_num [Complex.div_re, Complex.normSq_apply]
  have hure : 1 ≤ u.re := by
    dsimp only [u]
    rw [Complex.add_re, hhalf]
    linarith
  have huA : ‖u‖ ≤ A + 1 := by
    exact (norm_add_le s (1 / 2)).trans (add_le_add hsA (by norm_num [norm_div]))
  rw [P.incompleteL_eq_rational E hd]
  change ‖I.lFunction (twistAt E d) u * rationalOmittedPolynomialProduct (twistAt E d) M u‖ ≤ _
  rw [norm_mul]
  have hfull := hFull d u hd hure huA
  have hfinite := norm_rationalOmittedPolynomialProduct_le (twistAt E d) M (zero_le_one.trans hure)
  have hN : (0 : ℝ) ≤ I.conductor (twistAt E d) := Nat.cast_nonneg _
  refine (mul_le_mul hfull hfinite (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ ≤ (C * (B * (d.natAbs : ℝ) ^ r) ^ κ) * F :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN (hLevel d hd) hκ) hC) hF
    _ = _ := by
      rw [Real.mul_rpow hB.le (by positivity), ← Real.rpow_natCast_mul (by positivity)]
      ring

end AbcLFunctions
