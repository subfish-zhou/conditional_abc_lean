import AbcLFunctions.LocalEulerNonvanishing
import AbcLFunctions.FreyCharacterRamification

namespace AbcLFunctions

private theorem bad_euler_eval_bounds (E : RationalCurve) (v : RationalEulerPlace)
    (hb : ¬ rationalPlaceGoodAt E v) (x : ℂ) :
    let y := (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ) x
    1 - ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 + ‖x‖ := by
  dsimp only
  unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
  unfold rationalPlaceGoodAt at hb
  rw [ite_eq_right hb]
  split_ifs <;> simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub,
    Polynomial.eval₂_one, Polynomial.eval₂_X]
  · exact ⟨by simpa using norm_sub_norm_le (1 : ℂ) x, by simpa using norm_sub_le (1 : ℂ) x⟩
  · exact ⟨by simpa using norm_sub_norm_le (1 : ℂ) (-x), by simpa using norm_add_le (1 : ℂ) x⟩
  · simp [norm_nonneg]

/-- At every bad place, the local polynomial quotient in the elliptic reflection
is uniformly bounded by four on the left boundary of §4.2. -/
theorem bad_euler_reflection_quotient_le_four (E : RationalCurve) (v : RationalEulerPlace)
    (hb : ¬ rationalPlaceGoodAt E v) {s : ℂ} (hlo : -(1/2 : ℝ) ≤ s.re) (hhi : s.re ≤ 0) :
    let p := (rationalPlacePrime v : ℂ)
    let P := (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
    ‖P (p ^ (-(s+1/2))) / P (p ^ (-(1-s+1/2)))‖ ≤ 4 := by
  dsimp only
  let p := rationalPlacePrime v
  let x := (p : ℂ)^(-(s+1/2))
  let y := (p : ℂ)^(-(1-s+1/2))
  have hp := rationalPlacePrime_prime v
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₁ : (1 : ℝ) ≤ p := by linarith
  have hx : ‖x‖ ≤ 1 := by
    rw [show ‖x‖ = _ from Complex.norm_natCast_cpow_of_pos hp.pos (-(s+1/2))]
    apply Real.rpow_le_one_of_one_le_of_nonpos hp₁
    simp
    linarith
  have hy : ‖y‖ ≤ 1/2 := by
    rw [show ‖y‖ = _ from Complex.norm_natCast_cpow_of_pos hp.pos (-(1-s+1/2))]
    calc
      _ ≤ (p : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hp₁ (by simp; linarith)
      _ ≤ 1/2 := by rw [Real.rpow_neg_one]; exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by simpa using hp₂)
  obtain ⟨_, hnum⟩ := bad_euler_eval_bounds E v hb x
  obtain ⟨hden, _⟩ := bad_euler_eval_bounds E v hb y
  rw [norm_div]
  apply (div_le_iff₀ (by linarith : 0 < ‖(rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ) y‖)).mpr
  linarith

/-- All odd bad places of the Frey curve stay bad for every squarefree twist.
This includes the twists occurring in both branches of the left boundary. -/
theorem frey_bad_place_of_squarefree_twist (t : AbcTriple) {d : ℤ} (hd : SquarefreeTwist d)
    (v : RationalEulerPlace) (ho : rationalPlacePrime v ≠ 2)
    (hb : rationalPlacePrime v ∣ curveAlgorithmicConductor (freyCurve t)) :
    ¬ rationalPlaceGoodAt (twistAt (freyCurve t) d) v := by
  let p := rationalPlacePrime v
  have hp := rationalPlacePrime_prime v
  have habc : p ∣ t.a * t.b * t.c := by
    have hh := hp.factorization_pos_of_dvd (curveAlgorithmicConductor_ne_zero _) hb
    rw [freyCurve_algorithmicConductor_factorization_odd t hp ho] at hh
    split_ifs at hh with h
    · exact h
    · omega
  rw [rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor, not_not,
    hp.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero _),
    freyTwist_algorithmicConductor_factorization_odd_general t hd.1 hd.2 hp ho]
  by_cases hpd : p ∣ d.natAbs
  · have hh := hp.factorization_pos_of_dvd hd.2.ne_zero hpd
    change 0 < d.natAbs.factorization p at hh
    change 1 ≤ (if p ∣ t.a*t.b*t.c ∧ ¬p ∣ d.natAbs then 1 else 0) + 2 * d.natAbs.factorization p
    omega
  · change 1 ≤ (if p ∣ t.a*t.b*t.c ∧ ¬p ∣ d.natAbs then 1 else 0) + 2 * d.natAbs.factorization p
    simp [habc, hpd]

end AbcLFunctions
