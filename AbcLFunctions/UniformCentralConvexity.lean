import AbcLFunctions.FullCoefficientBound
import AbcLFunctions.ControlledEulerBounds
import AbcLFunctions.GeometricMain
import EllipticTwistGrowthBridge

namespace AbcLFunctions
noncomputable section

private theorem power_mul_decay_le_one {y a : ℝ} (hy : 0 < y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : y^a * Real.exp (-y) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  rcases le_total y 1 with h | h
  · exact (Real.rpow_le_one hy.le h ha).trans (Real.one_le_exp hy.le)
  · calc
      _ ≤ y^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le h ha'
      _ ≤ _ := by rw [Real.rpow_one]; linarith [Real.add_one_le_exp y]

/-- Conductor-uniform convexity at the center follows directly by absolute
summation of the full weight-two exponential expansion. -/
theorem RationalFrickeForms.uniform_central_convexity {I : CurveInvariants}
    (F : RationalFrickeForms I) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E, ‖I.lFunction E 1‖ ≤ C * (I.conductor E : ℝ)^(1/4+δ) := by
  let e := min δ (1/4 : ℝ)
  have he : 0 < e := lt_min hδ (by norm_num)
  have hem : e ≤ 1/4 := min_le_right _ _
  let a := 1/2 + 2*e
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a ≤ 1 := by dsimp [a]; linarith
  obtain ⟨A,hA,hdiv⟩ := cardDivisors_le_rpow he
  let f (n : ℕ) := (n:ℝ)^(-1-e)
  have hs : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hf (n : ℕ) : 0 ≤ f n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hZ : 0 ≤ ∑' n, f n := tsum_nonneg hf
  refine ⟨2*A*(1+∑' n, f n),by positivity,fun E => ?_⟩
  let Q := Real.sqrt (I.conductor E)
  have hN : (1:ℝ) ≤ I.conductor E := by exact_mod_cast I.conductor_pos E
  have hQ : 0 < Q := Real.sqrt_pos.mpr (by linarith)
  let v (n : ℕ) : ℂ := (E.val.LFunction n : ℂ) / n *
    (Real.exp (-(2*Real.pi/Q)*n) : ℝ)
  have hv (n : ℕ) : ‖v n‖ ≤ (A*Q^a) * f n := by
    by_cases hn : n = 0
    · simp [v, hn]; positivity
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hy : 0 < (n:ℝ)/Q := div_pos hn' hQ
    have hex : Real.exp (-(2*Real.pi/Q)*n) ≤ Real.exp (-(n/Q:ℝ)) := by
      apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_right (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three]) hy.le
      linarith only [show (2*Real.pi/Q)*(n:ℝ) = 2*Real.pi*(n/Q) by ring, this]
    have hd : Real.exp (-(n/Q:ℝ)) ≤ Q^a/(n:ℝ)^a := by
      have h := power_mul_decay_le_one hy ha.le ha'
      rw [Real.div_rpow hn'.le hQ.le] at h
      have hc := (div_le_iff₀ (Real.rpow_pos_of_pos hQ a)).mp (show
          ((n:ℝ)^a * Real.exp (-(n/Q:ℝ)))/Q^a ≤ 1 by
        convert h using 1
        ring)
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hn' a)).mpr
      simpa [mul_comm] using hc
    simp only [v,norm_mul,norm_div,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,
      Real.abs_exp]
    calc
      _ ≤ (A*(n:ℝ)^e*Real.sqrt n / n) * (Q^a / (n:ℝ)^a) := by
        apply mul_le_mul _ (hex.trans hd) (Real.exp_pos _).le (by positivity)
        apply div_le_div_of_nonneg_right _ hn'.le
        exact (norm_rationalLFunction_le_divisors_sqrt E n).trans
          (mul_le_mul_of_nonneg_right (hdiv n) (Real.sqrt_nonneg _))
      _ = _ := by
        have hpow : (n:ℝ)^e * Real.sqrt n / n / (n:ℝ)^a = f n := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn', ← Real.rpow_one (n:ℝ)]
          simp only [Real.rpow_one]
          conv_lhs => enter [1,2]; rw [← Real.rpow_one (n:ℝ)]
          rw [← Real.rpow_sub hn', ← Real.rpow_sub hn']
          dsimp [f,a]
          congr 1
          ring
        rw [← hpow]
        ring
  have hscale : Q^a ≤ (I.conductor E : ℝ)^(1/4+δ) := by
    dsimp [Q]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg _)]
    apply Real.rpow_le_rpow_of_exponent_le hN
    dsimp [a]
    linarith [show e ≤ δ from min_le_left _ _]
  have hnorm := (hs.mul_left (A*Q^a)).of_nonneg_of_le (fun n => norm_nonneg (v n)) hv
  have hts := (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hv (hs.mul_left _))
  rw [tsum_mul_left] at hts
  have hε : ‖1-F.eigenvalue E‖ ≤ 2 := by
    have := norm_sub_le (1:ℂ) (F.eigenvalue E)
    norm_num [F.norm_eigenvalue] at this ⊢
    exact this
  rw [F.centralValue_eq_smoothed_series,norm_mul]
  calc
    _ ≤ 2*((A*Q^a)*∑' n, f n) := mul_le_mul hε hts (norm_nonneg _) (by norm_num)
    _ ≤ 2*A*(1+∑' n, f n) * Q^a := by
      nlinarith [show 0 ≤ 2*A*Q^a by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_left hscale (by positivity)

/-- Uniform convexity of the incomplete central twists used in the scalar
Frey series, including all discarded factors at 2N. -/
theorem RationalFrickeForms.frey_incomplete_central_convexity {I : CurveInvariants}
    (F : RationalFrickeForms I) (G : FreyEstimates I) (P : DirichletInputs I)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (d : ℤ),
      TwistAdmissible (I.conductor (freyCurve t)) d →
      ‖P.incompleteL (freyCurve t) d (1/2)‖ ≤
        C * (I.conductor (freyCurve t) : ℝ)^(1/4+δ) * (d.natAbs : ℝ)^(1/2+δ) := by
  let a := 1/4 + δ/2
  obtain ⟨A,hA,hv⟩ := F.uniform_central_convexity (half_pos hδ)
  obtain ⟨B,hB,hc⟩ := G.twistConductor
  obtain ⟨K,hK,hk⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower (half_pos hδ)
  refine ⟨A*B^a*K⁻¹, by positivity, fun t d hd => ?_⟩
  let E := freyCurve t
  let N := I.conductor E
  let T := twistAt E d
  let V := rationalCanonicalOmittedEulerProduct T (2*N)
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (I.conductor_pos E)
  have hdpos : 0 < (d.natAbs : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd.1)
  have hV : K*(N:ℝ)^(-(δ/2)) ≤ V := hk T N (I.conductor_pos E)
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hprod := congrArg norm (rationalOmittedPolynomial_one_mul T (2*N))
  rw [norm_mul, norm_one, Complex.norm_of_nonneg hVpos.le] at hprod
  have hO : ‖rationalOmittedPolynomialProduct T (2*N) 1‖ ≤ K⁻¹*(N:ℝ)^(δ/2) := by
    change ‖_‖ * V = 1 at hprod
    have hh := inv_anti₀ (by positivity : 0 < K*(N:ℝ)^(-(δ/2))) hV
    rw [Real.rpow_neg hN.le, mul_inv_rev, inv_inv, mul_comm] at hh
    apply le_trans _ hh
    rw [← one_div, le_div_iff₀ hVpos, hprod]
  have hQ := hc t d ⟨hd.1,hd.2.1⟩
  have hfull : ‖I.lFunction T 1‖ ≤ A * (B*(N:ℝ)*(d.natAbs:ℝ)^2)^a :=
    (hv T).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ (by positivity)) hA.le)
  rw [P.incompleteL_eq_rational _ hd, rationalIncompleteL, show (1/2:ℂ)+1/2 = 1 by norm_num, norm_mul]
  apply (mul_le_mul hfull hO (norm_nonneg _) (by positivity)).trans_eq
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hB.le hN.le,
    ← Real.rpow_natCast (d.natAbs:ℝ), ← Real.rpow_mul hdpos.le]
  have hpow : (N:ℝ)^a * (N:ℝ)^(δ/2) = (N:ℝ)^(1/4+δ) := by
    rw [← Real.rpow_add hN]; congr 1; dsimp [a]; ring
  change _ = A*B^a*K⁻¹ * (N:ℝ)^(1/4+δ) * (d.natAbs:ℝ)^(1/2+δ)
  rw [← hpow, show (↑(2:ℕ):ℝ)*a = 1/2+δ by dsimp [a]; ring]
  ring

end
end AbcLFunctions
