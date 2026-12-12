import AbcLFunctions.UniformCentralConvexity
import AbcLFunctions.ActualAnalyticMain

namespace AbcLFunctions
noncomputable section

/-- An absolute majorant with its conductor-dependent constant displayed
separately, suitable for summation over a varying family of curves. -/
theorem norm_central_term_le {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {ρ C : ℝ} (hC : 0 ≤ C)
    (w : ℂ) (hσ : 1 ≤ w.re) (i : ℤ × ℕ)
    (hconvexity : TwistAdmissible (I.conductor E) i.1 →
      ‖P.incompleteL E i.1 (1 / 2)‖ ≤ C * (i.1.natAbs : ℝ) ^ ρ) :
    ‖P.term E (1/2) w i‖ ≤
      (C * (i.1.natAbs : ℝ)^(ρ - w.re)) *
      ((i.2.divisors.card : ℝ)^5 / (i.2:ℝ)^2) := by
  by_cases hi : SeriesIndex (I.conductor E) i
  · let d : ℝ := i.1.natAbs
    let m : ℝ := i.2
    let τ : ℝ := (i.2.divisors.card : ℝ) ^ (5 : ℕ)
    have hd : 0 < d := by
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1))
    have hm₁ : 1 ≤ m := by
      change (1 : ℝ) ≤ (i.2 : ℝ)
      exact_mod_cast (show 1 ≤ i.2 from hi.2.1)
    have hm : 0 < m := zero_lt_one.trans_le hm₁
    have hτ : 0 ≤ τ := by dsimp [τ]; positivity
    have hp := correction_bounds_of_seriesIndex P E hi
    have hP : ‖P.correction E i.1 i.2 (1 / 2)‖ ≤ τ := by
      rw [← show ((P.correction E i.1 i.2 (1 / 2)).re : ℂ) =
          P.correction E i.1 i.2 (1 / 2) from
        Complex.ext (Complex.ofReal_re _) (correction_im_of_seriesIndex P E hi).symm,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hp.1)]
      exact hp.2
    have hM : m ^ (2 : ℕ) ≤ (m ^ (2 : ℕ)) ^ w.re := by
      nth_rw 1 [← Real.rpow_one (m ^ (2 : ℕ))]
      exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (m - 1)]) hσ
    unfold DirichletInputs.term
    rw [ite_eq_left hi, norm_div, norm_mul]
    have hbase :
        ((i.1.natAbs * i.2 ^ (2 : ℕ) : ℕ) : ℂ) = ((d * m ^ (2 : ℕ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Real.mul_rpow hd.le (by positivity)]
    calc
      _ ≤ (C * d ^ ρ * τ) / (d ^ w.re * (m ^ (2 : ℕ)) ^ w.re) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hconvexity hi.1) hP (norm_nonneg _) (by positivity))
          (by positivity)
      _ ≤ (C * d ^ ρ * τ) / (d ^ w.re * m ^ (2 : ℕ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = _ := by
        change _ = (C * d ^ (ρ - w.re)) * (τ / m ^ (2 : ℕ))
        rw [Real.rpow_sub hd]
        ring
  · simp only [DirichletInputs.term, ite_eq_right hi, norm_zero]
    positivity

/-- The actual scalar Frey continuation is uniformly bounded in height on
the right line in (3.18), with a conductor power arbitrarily close to 1/4. -/
theorem TateLevelFrickeForms.frey_central_right_outer_bound (F : TateLevelFrickeForms)
    (D : DoubleDirichlet F.bsdInvariants) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (w : ℂ), w.re = 7/4 →
      ‖D.Z (freyCurve t) (1/2) w‖ ≤ C*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/4+ε) := by
  let e := min ε (1/8 : ℝ)
  have he : 0 < e := lt_min hε (by norm_num)
  let ρ := 1/2+e
  have hρ : ρ+1 < 7/4 := by dsimp [ρ]; linarith [show e ≤ 1/8 from min_le_right _ _]
  let b (d : ℤ) := (d.natAbs:ℝ)^(ρ-7/4)
  let c (m : ℕ) := (m.divisors.card:ℝ)^5/(m:ℝ)^2
  let v (i : ℤ × ℕ) := b i.1 * c i.2
  have hb : Summable b := by
    have hcast (d : ℤ) : (d.natAbs:ℝ) = |(d:ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    simpa only [b,hcast,neg_sub] using Real.summable_abs_int_rpow (b := 7/4-ρ) (by linarith)
  have hc : Summable c := summable_divisorCard_pow_five_div_sq
  have hv : Summable v := hb.mul_of_nonneg hc (fun d => by dsimp [b]; positivity)
    (fun m => by dsimp [c]; positivity)
  have hv₀ (i : ℤ × ℕ) : 0 ≤ v i := by dsimp [v,b,c]; positivity
  have hZ : 0 ≤ ∑' i, v i := tsum_nonneg hv₀
  obtain ⟨A,hA,hfull⟩ := F.bsdFrickeForms.frey_incomplete_central_convexity
    (F.freyEstimates _ _ _) D.inputs he
  refine ⟨A*(1+∑' i, v i), by positivity, fun t w hw => ?_⟩
  let E := freyCurve t
  let N := (curveAlgorithmicConductor E : ℝ)
  have hN : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E)
  let K := A*N^(1/4+e)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htw (d : ℤ) (hd : TwistAdmissible (F.bsdInvariants.conductor E) d) :
      ‖D.inputs.incompleteL E d (1/2)‖ ≤ K*(d.natAbs:ℝ)^ρ := hfull t d hd
  have hfar := central_far_right_of_uniform_twist_bounds D E
    (F.bsdFrickeForms.incomplete_compact_growth curveAlgorithmicConductor_dvd_leastIntegralDiscriminant D.inputs E)
  rw [centralSeries_eq_of_eq_farRight D E hK htw hfar w (by rw [hw]; norm_num)
    (by rw [hw]; exact hρ),norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  have hm (i : ℤ × ℕ) : ‖D.inputs.term E (1/2) w i‖ ≤ K*v i := by
    simpa only [hw,v,b,c,mul_assoc] using norm_central_term_le D.inputs E hK w
      (by rw [hw]; norm_num) i (htw i.1)
  have hs := (hv.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) hm
  have hsum := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hm (hv.mul_left K))
  rw [tsum_mul_left] at hsum
  have hp := Real.rpow_le_rpow_of_exponent_le hN (show 1/4+e ≤ 1/4+ε by linarith [show e ≤ ε from min_le_left _ _])
  calc
    _ ≤ K * ∑' i, v i := (div_le_self (norm_nonneg _) (by norm_num)).trans hsum
    _ ≤ A*(1+∑' i, v i)*N^(1/4+e) := by dsimp [K]; nlinarith [show 0 ≤ A*N^(1/4+e) by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

end
end AbcLFunctions
