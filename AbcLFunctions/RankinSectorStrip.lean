import AbcLFunctions.RankinZetaBounds
import AbcLFunctions.SectorContinuationAssembly

/-! Specialize Proposition 3.5 to actual sector continuations. -/

namespace AbcLFunctions.RankinSelberg
open Complex Continuation Set Complex.HadamardThreeLines
noncomputable section

private def shifted (z : ℂ) : ℂ := 1/2 + z

private lemma shifted_polar (z : ℂ) (hz : |z.re| < 1/2) :
    LocalFactors.polarFactor ((1/2:ℂ),shifted z) ≠ 0 := by
  have hre : (shifted z).re = 1/2 + z.re := by simp [shifted]
  have ⟨hl,hr⟩ := abs_lt.mp hz
  have h₀ : shifted z ≠ 0 := by intro he; rw [he, zero_re] at hre; linarith
  have h₁ : shifted z - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he,one_re] at hre
    linarith
  rw [central_polarFactor]
  exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ h₁)

private def damped (F : ℂ × ℂ → ℂ) (z : ℂ) : ℂ :=
  exp (z^2) * z * F ((1/2:ℂ),shifted z)

private lemma damped_entire {F : ℂ × ℂ → ℂ} (hF : Differentiable ℂ F) :
    Differentiable ℂ (damped F) := by
  unfold damped shifted
  fun_prop

/-- Gaussian damping absorbs a fixed polynomial in the height near the center strip. -/
private lemma gaussian_times_height (z : ℂ) (hz : |z.re| ≤ 5/4) (k : ℕ) :
    ‖exp (z^2)‖ * (4+|z.im|)^k ≤ 4^k * Real.exp (25/16 + (k:ℝ)^2/4) := by
  let t := |z.im|
  have ht : 0 ≤ t := abs_nonneg _
  have hbase : 4+t ≤ 4*Real.exp t := by linarith [Real.add_one_le_exp t]
  have hre : (z^2).re ≤ 25/16 - t^2 := by
    rw [pow_two,mul_re]
    have hh : |z.re|^2 ≤ (5/4:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg _) hz _
    rw [sq_abs] at hh
    dsimp [t]
    rw [sq_abs]
    linarith only [hh, show z.re*z.re=z.re^2 by ring, show z.im*z.im=z.im^2 by ring]
  rw [Complex.norm_exp]
  change Real.exp (z^2).re * (4+t)^k ≤ _
  calc
    _ ≤ Real.exp (25/16 - t^2) * (4*Real.exp t)^k := by
      exact mul_le_mul (Real.exp_le_exp.mpr hre)
        (pow_le_pow_left₀ (by positivity) hbase _) (by positivity) (by positivity)
    _ = 4^k * Real.exp (25/16 - t^2 + k*t) := by
      rw [mul_pow,← Real.exp_nat_mul, Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (t-(k:ℝ)/2)])

private lemma damped_bddAbove {F : ℂ × ℂ → ℂ} (hF : TubePolynomialGrowth F univ) :
    BddAbove ((norm ∘ damped F) '' verticalClosedStrip (-(5/4)) (5/4)) := by
  let K : Set (ℝ × ℝ) := ({0}:Set ℝ) ×ˢ Icc (-(5/4)) (5/4)
  obtain ⟨C,hC,k,hbound⟩ := hF K (isCompact_singleton.prod isCompact_Icc) (subset_univ _)
  refine ⟨C * (4^(k+1) * Real.exp (25/16 + ((k+1:ℕ):ℝ)^2/4)), ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  change ‖exp (z^2) * z * F (1/2,shifted z)‖ ≤ _
  have hz' : |z.re| ≤ 5/4 := abs_le.mpr hz
  let T := 4+|z.im|
  have hzT : ‖z‖ ≤ T := (norm_le_abs_re_add_abs_im z).trans (by dsimp [T]; linarith)
  have hpT : 1+‖((1/2:ℂ),shifted z)‖ ≤ T := by
    change 1+max ‖(1/2:ℂ)‖ ‖shifted z‖ ≤ T
    have hwle := norm_le_abs_re_add_abs_im (shifted z)
    have hr : |(shifted z).re| ≤ 2 := by
      change |(1/2+z:ℂ).re| ≤ 2
      simp only [add_re,div_ofNat_re,one_re]
      have hab := abs_add_le (1/2:ℝ) z.re
      norm_num at hab
      linarith
    have him : (shifted z).im = z.im := by simp [shifted]
    rw [him] at hwle
    apply (le_sub_iff_add_le'.mp ?_)
    apply max_le
    · norm_num [norm_div,T]
      linarith [abs_nonneg z.im]
    · dsimp [T]; linarith
  have hmem : ((1/2:ℂ),shifted z) ∈ tube K := by
    change ((1/2:ℂ).re - 1/2,(shifted z).re - 1/2) ∈ K
    exact ⟨by norm_num, by simpa [shifted] using (abs_le.mp hz')⟩
  have hf : ‖F (1/2,shifted z)‖ ≤ C*T^k := (hbound _ hmem).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hpT _) hC)
  rw [norm_mul,norm_mul]
  calc
    _ ≤ (‖exp (z^2)‖ * T) * (C*T^k) := by gcongr
    _ = C * (‖exp (z^2)‖ * T^(k+1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (gaussian_times_height z hz' _) hC

private lemma actual_shifted_rankin {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (t : ℝ) (ht : t ≠ 0) :
    D.Z E (1/2) (1/2+line t) =
      incompleteZeta (2*I.conductor E) (1+line (2*t)) * actualRankinContinuation D E (1/2+line t) := by
  have he : 2*((1/2:ℂ)+line t) = 1+line (2*t) := by apply Complex.ext <;> simp [mul_re,mul_im]
  have hn : 2*((1/2:ℂ)+line t) ≠ 1 := by
    rw [he]
    intro hh
    have := congrArg Complex.im hh
    simp [ht] at this
  rw [← he]
  exact centralSlice_eq_zeta_mul_actualRankinContinuation D E hn (by simp)

/-- The implication from the double Dirichlet bound to the Rankin bound has no
additional analytic assumptions and holds in any subfamily. -/
theorem actual_rankinBound_of_doubleBound {ι : Type*} {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : ι → RationalCurve) {θ : ℝ} :
    LineBound (fun i => (I.conductor (E i):ℝ)) (fun i z => D.Z (E i) (1/2) (1/2+z)) θ →
    LineBound (fun i => (I.conductor (E i):ℝ)) (fun i z => actualRankinContinuation D (E i) (1/2+z)) θ :=
  rankinBound_of_doubleBound (fun i => by exact_mod_cast I.conductor_pos (E i))
    (incompleteZeta_line_bounds _ (fun i => I.conductor_pos (E i)))
    (fun i => actual_shifted_rankin D (E i)) (fun i => by simpa using actualRankinContinuation_center D (E i))

private lemma damped_polynomial_bound (z : ℂ) (hz : |z.re| ≤ 5/4) (k : ℕ) {v : ℂ} {D : ℝ}
    (hD : 0 ≤ D) (hv : ‖v‖ ≤ D*(1+|z.im|)^k) :
    ‖gaussianFactor z * z * v‖ ≤ (4^(k+5) * Real.exp (25/16+((k+5:ℕ):ℝ)^2/4)) * D := by
  let T := 4+|z.im|
  have hn := norm_le_abs_re_add_abs_im z
  have hn' : ‖z‖ ≤ T := by dsimp [T]; linarith
  have hhalf : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by norm_num [norm_div]
  have hp := norm_add_le z (1/2:ℂ)
  have hm := norm_sub_le (1/2:ℂ) z
  rw [hhalf] at hp hm
  have hpt : ‖z+1/2‖ ≤ T := by dsimp [T]; linarith
  have hmt : ‖1/2-z‖ ≤ T := by dsimp [T]; linarith
  have ht : 1+|z.im| ≤ T := by dsimp [T]; linarith
  simp only [gaussianFactor,norm_mul,norm_pow]
  calc
    _ ≤ ‖exp (z^2)‖*T^2*T^2*T*(D*T^k) := by
      have hVT : ‖v‖ ≤ D*T^k := hv.trans (by gcongr)
      gcongr
    _ = (‖exp (z^2)‖ * T^(k+5)) * D := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (gaussian_times_height z hz (k+5)) hD

set_option maxHeartbeats 600000 in
/-- The equivalence in a family of actual curves assuming only (3.18) on its two
outer lines. All the regularization, strip growth and zeta estimates are supplied. -/
theorem sector_rankin_equivalence_with_loss {ι : Type*} {I : CurveInvariants}
    (S : ActualSectorContinuations I)
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (family : ι → RationalCurve) {θ : ℝ} (hθ : 0 ≤ θ)
    (houter : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ i (w : ℂ), w.re = -(3/4) ∨ w.re = 7/4 →
      ‖(S.doubleDirichlet hN).Z (family i) (1/2) w‖ ≤
        C * (I.conductor (family i):ℝ)^(10:ℕ) * (1+|w.im|)^k) :
    let D := S.doubleDirichlet hN
    LineBound (fun i => (I.conductor (family i):ℝ)) (fun i z => D.Z (family i) (1/2) (1/2+z)) θ ↔
    LineBound (fun i => (I.conductor (family i):ℝ))
      (fun i z => actualRankinContinuation D (family i) (1/2+z)) θ := by
  let D := S.doubleDirichlet hN
  let N := fun i => (I.conductor (family i):ℝ)
  let Z := fun i z => D.Z (family i) (1/2) (shifted z)
  let F := fun i => S.clearedAverage (family i)
  have hF (i : ι) (z : ℂ) (hz : LocalFactors.polarFactor ((1/2:ℂ),shifted z) ≠ 0) :
      F i (1/2,shifted z) = LocalFactors.polarFactor ((1/2:ℂ),shifted z) * Z i z :=
    S.clearedAverage_eq (family i) _ hz
  have hGauss (i : ι) (z : ℂ) (hz : LocalFactors.polarFactor ((1/2:ℂ),shifted z) ≠ 0) :
      damped (F i) z = gaussianFactor z * z * Z i z := by
    rw [damped,hF i z hz,central_polarFactor,gaussianFactor,shifted]
    ring
  have hstrip : StripInputs N Z θ := by
    apply StripInputs.ofGaussian (fun i => damped (F i))
    · intro i z hz
      apply hGauss i z (shifted_polar z ?_)
      rcases hz with he | hle
      · rw [he,abs_zero]; norm_num
      · exact ((abs_re_le_norm z).trans hle).trans_lt (by norm_num)
    · exact fun i => (damped_entire (S.clearedAverage_entire (family i))).diffContOnCl
    · exact fun i => damped_bddAbove (S.clearedAverage_growth (family i))
    · obtain ⟨C,hC,k,h⟩ := houter
      let A := (4:ℝ)^(k+5) * Real.exp (25/16 + ((k+5:ℕ):ℝ)^2/4)
      refine ⟨A*C,by dsimp [A]; positivity,fun i z hz => ?_⟩
      have hw : (shifted z).re = -(3/4) ∨ (shifted z).re = 7/4 := by
        rcases hz with hl | hr
        · left; simp [shifted,hl]; norm_num
        · right; simp [shifted,hr]; norm_num
      have hp : LocalFactors.polarFactor ((1/2:ℂ),shifted z) ≠ 0 := by
        rw [central_polarFactor]
        have h₀ : shifted z ≠ 0 := by intro he; norm_num [he] at hw
        have h₁ : shifted z ≠ 1 := by intro he; norm_num [he] at hw
        exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
      have ha : |z.re| = 5/4 := by rcases hz with hl | hr <;> norm_num [*]
      have hv : ‖Z i z‖ ≤ (C*N i^(10:ℕ))*(1+|z.im|)^k := by
        simpa [N,Z,D,shifted] using h i (shifted z) hw
      rw [hGauss i z hp]
      have hb := damped_polynomial_bound z ha.le k (by dsimp [N]; positivity : 0 ≤ C*N i^(10:ℕ)) hv
      change ‖_‖ ≤ A*C*N i^(θ+10:ℝ)
      have hn : 1 ≤ N i := by dsimp [N]; exact_mod_cast I.conductor_pos (family i)
      have hpow : N i ^ (10:ℕ) ≤ N i ^ (θ+10:ℝ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hn (by push_cast; linarith)
      rw [mul_assoc A C _]
      exact hb.trans (by gcongr)
    · intro i r hr hr'
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      let P := fun z : ℂ => (shifted z)^2*((shifted z)-1)^2
      have hnon (z : ℂ) (hz : z ∈ Metric.closedBall 0 r) :
          LocalFactors.polarFactor ((1/2:ℂ),shifted z) ≠ 0 :=
        shifted_polar z (((abs_re_le_norm z).trans ((mem_closedBall_zero_iff.mp hz).trans hr')).trans_lt (by norm_num))
      have hpair : Differentiable ℂ (fun z : ℂ => ((1/2:ℂ),shifted z)) := by unfold shifted; fun_prop
      have hd := (S.clearedAverage_entire (family i)).comp hpair
      have hP : Differentiable ℂ P := by dsimp [P,shifted]; fun_prop
      apply (hd.differentiableOn.div hP.differentiableOn
        (fun z hz => by simpa only [central_polarFactor] using hnon z hz)).congr
      intro z hz
      change Z i z = F i (1/2,shifted z) / P z
      rw [hF i z (hnon z hz),central_polarFactor]
      exact (mul_div_cancel_left₀ _ (by simpa only [central_polarFactor] using hnon z hz)).symm
  change LineBound N Z θ ↔ LineBound N (fun i z => actualRankinContinuation D (family i) (shifted z)) θ
  exact proposition3_5 (N := N) (Z := Z) (R := fun i z => actualRankinContinuation D (family i) (shifted z))
    (fun i => by dsimp [N]; exact_mod_cast I.conductor_pos (family i))
    (incompleteZeta_line_bounds _ (fun i => I.conductor_pos (family i))) hstrip
    (fun i => actual_shifted_rankin D (family i))
    (fun i => by simpa [shifted] using actualRankinContinuation_center D (family i))

/-- The zero conductor-loss case of Proposition 3.5. -/
theorem sector_proposition3_5_of_polynomial_outer_bound {ι : Type*} {I : CurveInvariants}
    (S : ActualSectorContinuations I)
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (family : ι → RationalCurve)
    (houter : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ i (w : ℂ), w.re = -(3/4) ∨ w.re = 7/4 →
      ‖(S.doubleDirichlet hN).Z (family i) (1/2) w‖ ≤
        C * (I.conductor (family i):ℝ)^(10:ℕ) * (1+|w.im|)^k) :
    let D := S.doubleDirichlet hN
    LineBound (fun i => (I.conductor (family i):ℝ)) (fun i z => D.Z (family i) (1/2) (1/2+z)) 0 ↔
    LineBound (fun i => (I.conductor (family i):ℝ))
      (fun i z => actualRankinContinuation D (family i) (1/2+z)) 0 :=
  sector_rankin_equivalence_with_loss S hN family le_rfl houter

/-- Proposition 3.5 with the height exponent ten used in the paper. -/
theorem sector_proposition3_5_of_outer_bound {ι : Type*} {I : CurveInvariants}
    (S : ActualSectorContinuations I)
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (family : ι → RationalCurve)
    (houter : ∃ C : ℝ, 0 < C ∧ ∀ i (w : ℂ), w.re = -(3/4) ∨ w.re = 7/4 →
      ‖(S.doubleDirichlet hN).Z (family i) (1/2) w‖ ≤
        C * (I.conductor (family i):ℝ)^(10:ℕ) * (1+|w.im|)^(10:ℕ)) :
    let D := S.doubleDirichlet hN
    LineBound (fun i => (I.conductor (family i):ℝ)) (fun i z => D.Z (family i) (1/2) (1/2+z)) 0 ↔
    LineBound (fun i => (I.conductor (family i):ℝ))
      (fun i z => actualRankinContinuation D (family i) (1/2+z)) 0 := by
  obtain ⟨C,hC,h⟩ := houter
  exact sector_proposition3_5_of_polynomial_outer_bound S hN family ⟨C,hC,10,h⟩

private lemma half_add_line (t : ℝ) : (1/2:ℂ)+line t = criticalLine t := by
  apply Complex.ext <;> simp [criticalLine]

/-- Hypothesis 3.4 with the actual continuation of the series (3.13). -/
def Hypothesis34 {I : CurveInvariants} (D : DoubleDirichlet I) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ E t,
    ‖actualRankinContinuation D E (criticalLine t)‖ ≤ C * (I.conductor E:ℝ)^ε * (1+|t|)^A

lemma lineBound_double_iff {I : CurveInvariants} (D : DoubleDirichlet I) :
    LineBound (fun E => (I.conductor E:ℝ)) (fun E z => D.Z E (1/2) (1/2+z)) 0 ↔ Hypothesis12 D := by
  constructor
  · intro h ε hε
    obtain ⟨C,A,hC,hA,h⟩ := h ε hε
    exact ⟨C,hC,A,hA,by simpa only [half_add_line] using h⟩
  · intro h ε hε
    obtain ⟨C,hC,A,hA,h⟩ := h ε hε
    exact ⟨C,A,hC,hA,by simpa only [half_add_line] using h⟩

lemma lineBound_rankin_iff {I : CurveInvariants} (D : DoubleDirichlet I) :
    LineBound (fun E => (I.conductor E:ℝ)) (fun E z => actualRankinContinuation D E (1/2+z)) 0 ↔
    Hypothesis34 D := by
  constructor
  · intro h ε hε
    obtain ⟨C,A,hC,hA,h⟩ := h ε hε
    exact ⟨C,hC,A,hA,by simpa only [half_add_line,zero_add] using h⟩
  · intro h ε hε
    obtain ⟨C,hC,A,hA,h⟩ := h ε hε
    exact ⟨C,A,hC,hA,by simpa only [half_add_line,zero_add] using h⟩

/-- The forward implication in Proposition 3.5 for the exact paper hypotheses. -/
theorem hypothesis34_of_hypothesis12 {I : CurveInvariants} (D : DoubleDirichlet I) :
    Hypothesis12 D → Hypothesis34 D := fun h =>
  (lineBound_rankin_iff D).mp (actual_rankinBound_of_doubleBound D id ((lineBound_double_iff D).mpr h))

set_option maxHeartbeats 900000 in
/-- For a finite set of actual curves the reverse implication needs only
continuity at bounded heights. Compactness supplies a common bound there. -/
theorem proposition3_5_of_finite_range {ι : Type*} {I : CurveInvariants}
    (D : DoubleDirichlet I) (family : ι → RationalCurve) (hfin : (Set.range family).Finite) :
    LineBound (fun i => (I.conductor (family i) : ℝ)) (fun i z => D.Z (family i) (1/2) (1/2+z)) 0 ↔
    LineBound (fun i => (I.conductor (family i) : ℝ))
      (fun i z => actualRankinContinuation D (family i) (1/2+z)) 0 := by
  refine ⟨actual_rankinBound_of_doubleBound D family, ?_⟩
  intro hR ε hε
  have hN (i : ι) : (1 : ℝ) ≤ I.conductor (family i) := by
    exact_mod_cast I.conductor_pos (family i)
  obtain ⟨C, A, hC, hA, haway⟩ := doubleBound_away_of_rankinBound
    (Z := fun i z => D.Z (family i) (1/2) (1/2+z)) hN
    (incompleteZeta_line_bounds _ (fun i => I.conductor_pos (family i)))
    (fun i => actual_shifted_rankin D (family i)) hR ε hε 1 zero_lt_one
  have localBound (E : RationalCurve) :
      ∃ K : ℝ, ∀ t : ℝ, |t| ≤ 1 → ‖D.Z E (1/2) (criticalLine t)‖ ≤ K := by
    obtain ⟨G,hG,hreg⟩ := D.central_regularization E
    have hc : Continuous criticalLine := by
      change Continuous (fun t : ℝ => (⟨1/2, t⟩ : ℂ))
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    have hcont : Continuous (fun t => D.Z E (1/2) (criticalLine t)) := by
      have h₀ (t : ℝ) : criticalLine t ≠ 0 := fun h => by
        have := congrArg Complex.re h
        norm_num at this
      have h₁ (t : ℝ) : criticalLine t ≠ 1 := fun h => by
        have := congrArg Complex.re h
        norm_num at this
      have heq (t : ℝ) : D.Z E (1/2) (criticalLine t) = G (criticalLine t) / (criticalLine t - 1)^2 := by
        rw [hreg _ (h₀ t) (h₁ t)]
        exact (mul_div_cancel_left₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (h₁ t)))).symm
      simp_rw [heq]
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ((hG _ (h₀ t)).continuousAt.comp hc.continuousAt).div
        ((hc.sub continuous_const).pow 2).continuousAt (pow_ne_zero _ (sub_ne_zero.mpr (h₁ t)))
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image hcont.norm.continuousOn
    exact ⟨K, fun t ht => hK ⟨t, abs_le.mp ht, rfl⟩⟩
  choose K hK using localBound
  obtain ⟨B, hB⟩ := (hfin.image K).bddAbove
  let M := max C B
  have hM : 0 < M := hC.trans_le (le_max_left ..)
  refine ⟨M, A, hM, hA, fun i t => ?_⟩
  rcases le_total 1 |t| with ht | ht
  · exact (haway i t ht).trans (by gcongr; exact le_max_left ..)
  · change ‖D.Z (family i) (1/2) (1/2+line t)‖ ≤ M * (I.conductor (family i) : ℝ)^(0+ε) * (1+|t|)^A
    rw [half_add_line, zero_add]
    have h₁ : 1 ≤ (I.conductor (family i) : ℝ)^ε := Real.one_le_rpow (hN i) hε.le
    have h₂ : 1 ≤ (1 + |t|)^A := Real.one_le_rpow (by linarith [abs_nonneg t]) hA
    calc
      _ ≤ K (family i) := hK _ _ ht
      _ ≤ B := hB ⟨family i, ⟨i,rfl⟩, rfl⟩
      _ ≤ M := le_max_right ..
      _ ≤ _ := (le_mul_of_one_le_right hM.le h₁).trans (le_mul_of_one_le_right (by positivity) h₂)

/-- Equivalence of the two paper hypotheses, conditional on (3.18). -/
theorem hypothesis12_iff_hypothesis34_of_outer_bound {I : CurveInvariants}
    (S : ActualSectorContinuations I)
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (houter : ∃ C : ℝ, 0 < C ∧ ∀ E (w : ℂ), w.re = -(3/4) ∨ w.re = 7/4 →
      ‖(S.doubleDirichlet hN).Z E (1/2) w‖ ≤
        C * (I.conductor E:ℝ)^(10:ℕ) * (1+|w.im|)^(10:ℕ)) :
    Hypothesis12 (S.doubleDirichlet hN) ↔ Hypothesis34 (S.doubleDirichlet hN) :=
  (lineBound_double_iff _).symm.trans <|
    (sector_proposition3_5_of_outer_bound S hN id houter).trans (lineBound_rankin_iff _)

private lemma line_half (t : ℝ) : line t / 2 = line (t/2) := by
  apply Complex.ext <;> simp [Complex.div_ofNat_re,Complex.div_ofNat_im]

private lemma half_height (t : ℝ) : 1+|t/2| ≤ 1+|t| := by
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [abs_nonneg t]

private lemma lineBound_half_iff {ι : Type*} {N : ι → ℝ} (hN : ∀ i, 0 ≤ N i)
    (V : ι → ℂ → ℂ) (θ : ℝ) :
    LineBound N (fun i z => V i (z/2)) θ ↔ LineBound N V θ := by
  constructor
  · intro h ε hε
    obtain ⟨C,A,hC,hA,hh⟩ := h ε hε
    refine ⟨C*2^A,A,by positivity,hA,fun i t => ?_⟩
    have h' := hh i (t*2)
    dsimp only at h'
    rw [line_half,mul_div_cancel_right₀ t (by norm_num : (2:ℝ)≠0)] at h'
    refine h'.trans ?_
    have hp : (1+|t*2|)^A ≤ (2*(1+|t|))^A := by
      apply Real.rpow_le_rpow (by positivity) _ hA
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hp
    calc
      _ ≤ C*N i^(θ+ε)*((2:ℝ)^A*(1+|t|)^A) :=
        mul_le_mul_of_nonneg_left hp (mul_nonneg hC.le (Real.rpow_nonneg (hN i) _))
      _ = _ := by ring
  · intro h ε hε
    obtain ⟨C,A,hC,hA,hh⟩ := h ε hε
    refine ⟨C,A,hC,hA,fun i t => ?_⟩
    dsimp only
    rw [line_half]
    exact (hh i (t/2)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (half_height t) hA) (mul_nonneg hC.le (Real.rpow_nonneg (hN i) _)))

private lemma zetaBounds_half {ι : Type*} {N : ι → ℝ} (hN : ∀ i, 0 ≤ N i)
    {ζ : ι → ℝ → ℂ} (h : ZetaBounds N ζ) : ZetaBounds N (fun i t => ζ i (t/2)) where
  nonzero i t ht := h.nonzero i _ (div_ne_zero ht (by norm_num))
  upper := by
    intro ε hε
    obtain ⟨C,A,hC,hA,hh⟩ := h.upper ε hε
    refine ⟨2*C,A,by positivity,hA,fun i t ht => ?_⟩
    have h' := hh i (t/2) (div_ne_zero ht (by norm_num))
    have h'' := h'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (half_height t) hA) (mul_nonneg hC.le (Real.rpow_nonneg (hN i) _)))
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at h''
    linarith only [h'']
  inverse := by
    intro ε hε
    obtain ⟨C,A,hC,hA,hh⟩ := h.inverse ε hε
    refine ⟨C,A,hC,hA,fun i t ht => ?_⟩
    exact (hh i (t/2) (div_ne_zero ht (by norm_num))).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (half_height t) hA) (mul_nonneg hC.le (Real.rpow_nonneg (hN i) _)))

set_option maxHeartbeats 950000 in
/-- The two narrower lines of §4.2 suffice for the reverse implication of Proposition 3.5. -/
theorem sector_proposition3_5_of_narrow_outer_bound {ι : Type*} {I : CurveInvariants}
    (S : ActualSectorContinuations I) (hN : ∀ E, curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (family : ι → RationalCurve) (houter : ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ i (w : ℂ),
      w.re = -(1/8) ∨ w.re = 9/8 →
      ‖(S.doubleDirichlet hN).Z (family i) (1/2) w‖ ≤ C*(I.conductor (family i):ℝ)^10*(1+|w.im|)^k) :
    let D := S.doubleDirichlet hN
    LineBound (fun i => (I.conductor (family i):ℝ)) (fun i z => D.Z (family i) (1/2) (1/2+z)) 0 ↔
    LineBound (fun i => (I.conductor (family i):ℝ)) (fun i z => actualRankinContinuation D (family i) (1/2+z)) 0 := by
  let D := S.doubleDirichlet hN
  let N := fun i => (I.conductor (family i):ℝ)
  let Z := fun i z => D.Z (family i) (1/2) (shifted z)
  let R := fun i z => actualRankinContinuation D (family i) (shifted z)
  let F := fun i => S.clearedAverage (family i)
  have hn (i : ι) : 1 ≤ N i := by dsimp [N]; exact_mod_cast I.conductor_pos (family i)
  have hn₀ (i : ι) : 0 ≤ N i := zero_le_one.trans (hn i)
  have halfNorm (z : ℂ) : ‖z/2‖ = ‖z‖/2 := by rw [norm_div]; norm_num
  have hGauss (i : ι) (z : ℂ) (hz : LocalFactors.polarFactor ((1/2:ℂ),shifted z) ≠ 0) :
      damped (F i) z = gaussianFactor z * z * Z i z := by
    have h := S.clearedAverage_eq (family i) ((1/2:ℂ),shifted z) hz
    change F i (1/2,shifted z) = _ * Z i z at h
    rw [damped,h,central_polarFactor,gaussianFactor,shifted]; ring
  have hstrip : StripInputs N (fun i z => Z i (z/2)) 0 := by
    refine { regularized := fun i z => damped (F i) (z/2)
             analytic_strip := ?_, bounded_strip := ?_, outer_bound := ?_,
             analytic_disc := ?_, damping := ?_, circle_lower := ?_ }
    · exact fun i => ((damped_entire (S.clearedAverage_entire (family i))).comp
        (differentiable_id.div_const (2:ℂ))).diffContOnCl
    · intro i
      obtain ⟨L,hL⟩ := damped_bddAbove (S.clearedAverage_growth (family i))
      refine ⟨L,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      change ‖damped (F i) (z/2)‖ ≤ L
      have hmem : z/2 ∈ verticalClosedStrip (-(5/4)) (5/4) := by
        have ⟨hl,hr⟩ := hz
        change -(5/4) ≤ (z/2).re ∧ (z/2).re ≤ 5/4
        rw [Complex.div_ofNat_re]
        constructor <;> linarith
      exact hL ⟨z/2,hmem,rfl⟩
    · obtain ⟨C,hC,k,h₀⟩ := houter
      let U := (4:ℝ)^(k+5)*Real.exp (25/16+((k+5:ℕ):ℝ)^2/4)
      refine ⟨U*C,by dsimp [U]; positivity,fun i z hz => ?_⟩
      have hw : (shifted (z/2)).re = -(1/8) ∨ (shifted (z/2)).re = 9/8 := by
        rcases hz with h | h <;> norm_num [shifted,Complex.div_ofNat_re,h]
      have hp : LocalFactors.polarFactor ((1/2:ℂ),shifted (z/2)) ≠ 0 := by
        rw [central_polarFactor]
        have h₀ : shifted (z/2) ≠ 0 := by intro he; norm_num [he] at hw
        have h₁ : shifted (z/2) ≠ 1 := by intro he; norm_num [he] at hw
        exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
      have hv : ‖Z i (z/2)‖ ≤ (C*N i^10)*(1+|(z/2).im|)^k := by
        simpa [Z,D,N,shifted] using h₀ i _ hw
      rw [hGauss i _ hp]
      have hab : |(z/2).re| ≤ 5/4 := by rcases hz with he | he <;> norm_num [Complex.div_ofNat_re,he]
      have hb := damped_polynomial_bound _ hab k (by dsimp [N]; positivity : 0 ≤ C*N i^10) hv
      change _ ≤ U*C*N i^(0+10:ℝ)
      rw [zero_add,show (10:ℝ) = ((10:ℕ):ℝ) by norm_num,Real.rpow_natCast,mul_assoc U C _]
      exact hb
    · intro i r hr hr'
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball 0 hr.ne']
      let P := fun z : ℂ => (shifted (z/2))^2*((shifted (z/2))-1)^2
      have hnon (z : ℂ) (hz : z ∈ Metric.closedBall 0 r) :
          LocalFactors.polarFactor ((1/2:ℂ),shifted (z/2)) ≠ 0 := by
        apply shifted_polar (z/2)
        apply (abs_re_le_norm _).trans_lt
        rw [halfNorm]
        linarith [mem_closedBall_zero_iff.mp hz]
      have hpair : Differentiable ℂ (fun z : ℂ => ((1/2:ℂ),shifted (z/2))) := by unfold shifted; fun_prop
      have hd := (S.clearedAverage_entire (family i)).comp hpair
      have hP : Differentiable ℂ P := by dsimp [P,shifted]; fun_prop
      apply (hd.differentiableOn.div hP.differentiableOn
        (fun z hz => by simpa only [central_polarFactor] using hnon z hz)).congr
      intro z hz
      have he := S.clearedAverage_eq (family i) ((1/2:ℂ),shifted (z/2)) (hnon z hz)
      change Z i (z/2) = S.clearedAverage (family i) (1/2,shifted (z/2)) / P z
      rw [he,central_polarFactor]
      exact (mul_div_cancel_left₀ _ (by simpa only [central_polarFactor] using hnon z hz)).symm
    · intro A hA
      let K := Real.exp ((A+4)^2/4)*(2:ℝ)^A
      refine ⟨K,by dsimp [K]; positivity,fun i t => ?_⟩
      rw [line_half,hGauss _ _ (shifted_polar _ (by simp)),norm_mul,norm_mul,norm_line]
      have hh := gaussianFactor_lineBound A hA (t/2)
      have ht : (1+|t|)^A ≤ (2:ℝ)^A*(1+|t/2|)^A := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        apply Real.rpow_le_rpow (by positivity) _ hA
        rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
        linarith
      have hT : |t/2| ≤ |t| := by linarith [half_height t]
      calc
        _ ≤ (‖gaussianFactor (line (t/2))‖*(1+|t/2|)^A)*(2:ℝ)^A*(|t/2| * ‖Z i (line (t/2))‖) := by
          have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤
            ‖gaussianFactor (line (t/2))‖*|t/2| * ‖Z i (line (t/2))‖)
          convert hmul using 1
          ring
        _ ≤ _ := by dsimp [K]; gcongr
    · intro r hr hr'
      refine ⟨Real.exp (-(1/16))*(1/4:ℝ)^4/2,by positivity,fun i z hz => ?_⟩
      have hz' : ‖z/2‖ = r/2 := (halfNorm z).trans (by rw [hz])
      have hsmall : ‖z/2‖ ≤ 1/4 := by rw [hz']; linarith
      have hp := shifted_polar (z/2) (((abs_re_le_norm _).trans hsmall).trans_lt (by norm_num))
      rw [hGauss i _ hp,norm_mul,norm_mul,hz']
      have hb := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (gaussianFactor_circleLower hsmall) (by positivity : 0 ≤ r/2))
        (norm_nonneg (Z i (z/2)))
      linarith only [hb]
  have hsub := proposition3_5 (N := N) (Z := fun i z => Z i (z/2)) (R := fun i z => R i (z/2)) hn
    (zetaBounds_half hn₀ (incompleteZeta_line_bounds _ (fun i => I.conductor_pos (family i)))) hstrip
    (fun i t ht => by rw [line_half]; exact actual_shifted_rankin D (family i) _ (div_ne_zero ht (by norm_num)))
    (fun i => by simpa [R,shifted] using actualRankinContinuation_center D (family i))
  exact (lineBound_half_iff hn₀ Z 0).symm.trans (hsub.trans (lineBound_half_iff hn₀ R 0))

end
end AbcLFunctions.RankinSelberg
