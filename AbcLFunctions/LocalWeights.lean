import AbcLFunctions.AnalyticCoefficients
import AbcLFunctions.DoubleDirichlet

/-! Connecting the formal coefficient proofs to the double Dirichlet series (1.2). -/

open scoped BigOperators

namespace AbcLFunctions

noncomputable section

/-- At `s = 1/2`, the formal quotient (2.2) has the square-sum coefficients (3.3). -/
theorem localCorrectionSeries_one (p : ℕ) (α β γ : ℂ) (hαβ : α * β = 1) :
    localCorrectionSeries p α β γ 1 =
      PowerSeries.mk (centralCorrection (satakeCoefficient α β) (γ / (Real.sqrt p : ℂ))) := by
  let X : PowerSeries ℂ := PowerSeries.X
  let C := PowerSeries.C (R := ℂ)
  let V := (1 - X) * (1 - C (α ^ 2) * X) * (1 - C (β ^ 2) * X) * (1 - X)
  let t : ℂ := γ / (Real.sqrt p : ℂ)
  let S := PowerSeries.mk (centralCorrection (satakeCoefficient α β) t)
  have hV : PowerSeries.constantCoeff V = (1 : ℂ) := by simp [V, X, C]
  have hVS : V * S = (1 + X) * (1 + C (t ^ 2) * X) - C (2 * t * (α + β)) * X :=
    satake_centralCorrection_powerSeries α β hαβ t
  have hsq : t ^ (2 : ℕ) = γ ^ 2 / (p : ℂ) := by
    dsimp only [t]
    rw [div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have hlin : 2 * t * (α + β) = γ * (α + β) * (1 + 1) / (Real.sqrt p : ℂ) := by
    dsimp only [t]
    ring
  calc
    _ = (V * S) * PowerSeries.invOfUnit V 1 := by
      rw [hVS, hsq, hlin]
      simp [localCorrectionSeries, V, X, C]
    _ = S * (V * PowerSeries.invOfUnit V 1) := by ac_rfl
    _ = S := by rw [PowerSeries.mul_invOfUnit V 1 hV, mul_one]

/-- The central correction product is the complex embedding of the real product of
its local square sums. -/
theorem correction_eq_ofReal_prod {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {i : ℤ × ℕ} (hi : SeriesIndex (I.conductor E) i) :
    P.correction E i.1 i.2 (1 / 2) =
      ((∏ p ∈ i.2.primeFactors, centralCorrection
        (fun n => (satakeCoefficient (P.alpha E p) (P.beta E p) n).re)
        ((jacobiSym i.1 p : ℝ) / Real.sqrt (p : ℝ)) (i.2.factorization p) : ℝ) : ℂ) := by
  let m := i.2
  let d := i.1
  let coeff := fun p n => (satakeCoefficient (P.alpha E p) (P.beta E p) n).re
  let ratio := fun p : ℕ => (jacobiSym d p : ℝ) / Real.sqrt (p : ℝ)
  let q := fun p => centralCorrection (coeff p) (ratio p) (m.factorization p)
  have hp_good (p : ℕ) (hp : p ∈ m.primeFactors) :
      p.Prime ∧ p.Coprime (2 * I.conductor E) :=
    ⟨Nat.prime_of_mem_primeFactors hp, hi.2.2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩
  have hform (p : ℕ) (hp : p ∈ m.primeFactors) :
      PowerSeries.coeff (m.factorization p)
        (localCorrectionSeries p (P.alpha E p) (P.beta E p) (jacobiSym d p) 1) =
        (q p : ℂ) := by
    have ⟨hp', hpS⟩ := hp_good p hp
    have hab := P.satake_product E p hp' hpS
    rw [localCorrectionSeries_one _ _ _ _ hab, PowerSeries.coeff_mk]
    simpa [q, coeff, ratio] using
      (centralCorrection_satake_eq_ofReal _ _ hab (P.satake_norm E p hp' hpS).1
        (ratio p) (m.factorization p)).symm
  change P.correction E d m (1 / 2) = ((∏ p ∈ m.primeFactors, q p : ℝ) : ℂ)
  unfold DirichletInputs.correction
  simp only [sub_self, Complex.cpow_zero]
  rw [show ((∏ p ∈ m.primeFactors, q p : ℝ) : ℂ) =
      ∏ p ∈ m.primeFactors, (q p : ℂ) from map_prod Complex.ofRealHom q _]
  exact Finset.prod_congr rfl hform

theorem correction_im_of_seriesIndex {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {i : ℤ × ℕ} (hi : SeriesIndex (I.conductor E) i) :
    (P.correction E i.1 i.2 (1 / 2)).im = 0 := by
  rw [correction_eq_ofReal_prod P E hi, Complex.ofReal_im]

/-- Lemma 3.2 for the actual coefficients used to define `Z_E`. -/
theorem correction_bounds_of_seriesIndex {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {i : ℤ × ℕ} (hi : SeriesIndex (I.conductor E) i) :
    1 ≤ (P.correction E i.1 i.2 (1 / 2)).re ∧
    (P.correction E i.1 i.2 (1 / 2)).re ≤ (i.2.divisors.card : ℝ) ^ (5 : ℕ) := by
  let m := i.2
  let d := i.1
  let coeff := fun p n => (satakeCoefficient (P.alpha E p) (P.beta E p) n).re
  let ratio := fun p : ℕ => (jacobiSym d p : ℝ) / Real.sqrt (p : ℝ)
  let q := fun p => centralCorrection (coeff p) (ratio p) (m.factorization p)
  have hreal : (P.correction E d m (1 / 2)).re = ∏ p ∈ m.primeFactors, q p := by
    rw [correction_eq_ofReal_prod P E hi, Complex.ofReal_re]
  have hlocal (p : ℕ) (hp : p ∈ m.primeFactors) :
      1 ≤ q p ∧ q p ≤ ((m.factorization p : ℝ) + 1) ^ 5 := by
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hpS := hi.2.2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have ⟨ha, hb⟩ := P.satake_norm E p hp' hpS
    have hjac : |(jacobiSym d p : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy d p with h | h | h <;> rw [h] <;> norm_num
    exact centralCorrection_bounds _ _ (by simp)
      (fun n => (Complex.abs_re_le_norm _).trans (norm_satakeCoefficient_le _ _ ha hb n))
      (correctionParameter_bound _ _ (by exact_mod_cast hp'.one_lt.le) hjac) _
  change 1 ≤ (P.correction E d m (1 / 2)).re ∧
    (P.correction E d m (1 / 2)).re ≤ (m.divisors.card : ℝ) ^ (5 : ℕ)
  rw [hreal]
  constructor
  · simpa using (Finset.prod_le_prod₀ (s := m.primeFactors) (f := fun _ => (1 : ℝ))
      (g := q) (fun _ _ => zero_le_one) fun p hp => (hlocal p hp).1)
  · calc
      _ ≤ ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) ^ 5 :=
        Finset.prod_le_prod₀ (fun p hp => zero_le_one.trans (hlocal p hp).1)
          (fun p hp => (hlocal p hp).2)
      _ = _ := by
        rw [Nat.card_divisors (Nat.ne_of_gt hi.2.1), Nat.cast_prod, Finset.prod_pow]
        simp [m]

theorem correction_nonneg_of_seriesIndex {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (i : ℤ × ℕ) (hi : SeriesIndex (I.conductor E) i) :
    0 ≤ (P.correction E i.1 i.2 (1 / 2)).re :=
  zero_le_one.trans (correction_bounds_of_seriesIndex P E hi).1

end
end AbcLFunctions
