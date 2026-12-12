import AbcLFunctions.Main

/-! The cutoff of the square factor in Remark 4.2. -/

namespace AbcLFunctions
open Finset Filter
noncomputable section

def divisorWeight (m : ℕ) : ℝ := (m.divisors.card : ℝ) ^ (5 : ℕ)

private theorem divisorWeight_nonneg (m : ℕ) : 0 ≤ divisorWeight m := by
  unfold divisorWeight
  positivity

/-- A single cutoff works for every finite subset of the tail. -/
theorem remark42_divisor_cutoff :
    ∃ T : ℕ, ∀ s : Finset ℕ, (∀ m ∈ s, T < m) →
      ∑ m ∈ s, divisorWeight m / (m : ℝ)^2 ≤ 1/4 := by
  let f := fun m : ℕ => divisorWeight m / (m : ℝ)^2
  have hs : Summable f := summable_divisorCard_pow_five_div_sq
  have ht := hs.hasSum.tendsto_sum_nat.eventually_const_lt
    (show (∑' m, f m) - 1/4 < ∑' m, f m by linarith)
  obtain ⟨T,hT⟩ := ht.exists
  refine ⟨T, fun s htail => ?_⟩
  have hd : Disjoint s (range T) := disjoint_left.mpr (fun m hm h => by
    have := htail m hm
    have := mem_range.mp h
    omega)
  have h := hs.sum_le_tsum (s ∪ range T) (fun m _ => div_nonneg (divisorWeight_nonneg m) (sq_nonneg _))
  rw [sum_union hd] at h
  change ∑ m ∈ s, f m ≤ _
  linarith

/-- The series controlling the square-root error after rescaling the moment. -/
theorem remark42_divisor_error_summable {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun m : ℕ => divisorWeight m / (m : ℝ)^(1+2*δ)) := by
  obtain ⟨C, hC, h⟩ := cardDivisors_le_rpow (δ := δ/5) (by positivity)
  have hs := (Real.summable_nat_rpow.mpr (by linarith : -1-δ < -1)).mul_left (C^5)
  refine Summable.of_nonneg_of_le (fun m => div_nonneg (divisorWeight_nonneg m) (by positivity)) (fun m => ?_) hs
  by_cases hm : m = 0
  · subst m
    simp [divisorWeight, Real.zero_rpow (show (1+2*δ) ≠ 0 by linarith),
      Real.zero_rpow (show (-1-δ) ≠ 0 by linarith)]
  have hp : 0 < (m : ℝ) := by positivity
  calc
    _ ≤ (C * (m : ℝ)^(δ/5))^5 / (m : ℝ)^(1+2*δ) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (h m) _) (by positivity)
    _ = _ := by
      rw [mul_pow, mul_div_assoc, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_sub hp]
      congr 2
      push_cast
      ring

/-- The full nonnegative moment at scale Y, using the actual central coefficients. -/
def centralMoment {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (Y : ℝ) : ℝ :=
  (smoothedMoment D momentCutoff momentCutoff_nonneg (correction_nonneg_of_seriesIndex D.inputs)).value
    D.inputs.incompleteCentral E Y

def centralTerm {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (X : ℝ) (i : ℤ × ℕ) : ℝ :=
  smoothedWeight D momentCutoff E X i * D.inputs.incompleteCentral E i.1

private theorem centralTerm_nonneg {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (X : ℝ) (hL : ∀ d, TwistAdmissible (I.conductor E) d →
    0 ≤ D.inputs.incompleteCentral E d) {i : ℤ × ℕ} (hi : i ∈ smoothedIndices (I.conductor E) X) :
    0 ≤ centralTerm D E X i :=
  mul_nonneg ((smoothedMoment D momentCutoff momentCutoff_nonneg
    (correction_nonneg_of_seriesIndex D.inputs)).weight_nonneg E X i hi)
    (hL _ (mem_smoothedIndices_iff.mp hi).1.1)

/-- The contribution with fixed m embeds into the m'=1 slice at X/m². -/
theorem remark42_fixed_factor {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (X : ℝ) (hX : 0 < X) (m : ℕ) (hm : 0 < m)
    (hL : ∀ d, TwistAdmissible (I.conductor E) d → 0 ≤ D.inputs.incompleteCentral E d) :
    ∑ i ∈ (smoothedIndices (I.conductor E) X).filter (fun i => i.2 = m), centralTerm D E X i ≤
      divisorWeight m * centralMoment D E (X/(m : ℝ)^2) := by
  classical
  let Y := X/(m : ℝ)^2
  let embed (i : ℤ × ℕ) : ℤ × ℕ := (i.1,1)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  change _ ≤ divisorWeight m * ∑ i ∈ smoothedIndices (I.conductor E) Y, centralTerm D E Y i
  rw [mul_sum]
  apply sum_le_sum_of_injOn embed
  · intro a ha b hb he
    have hfirst := congrArg (fun i : ℤ × ℕ => i.1) he
    exact Prod.ext hfirst ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hmi⟩ := mem_filter.mp hi
    obtain ⟨hindex,hbound⟩ := mem_smoothedIndices_iff.mp hi
    apply mem_smoothedIndices_iff.mpr
    refine ⟨⟨hindex.1, Nat.zero_lt_one, by simp [embed]⟩, ?_⟩
    rw [hmi] at hbound
    simpa [embed, Y, ← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hm')] using hbound
  · intro i hi
    obtain ⟨hi,hmi⟩ := mem_filter.mp hi
    obtain ⟨hindex,_⟩ := mem_smoothedIndices_iff.mp hi
    have hcoef := (correction_bounds_of_seriesIndex D.inputs E hindex).2
    rw [hmi] at hcoef
    have harg : (i.1.natAbs : ℝ) / Y = (i.1.natAbs : ℝ)*(m : ℝ)^2 / X := by
      dsimp [Y]
      field_simp
    unfold centralTerm smoothedWeight
    simp only [embed, hmi, Nat.cast_one, one_pow, mul_one, harg, DirichletInputs.correction,
      Nat.primeFactors_one, prod_empty, Complex.one_re, one_mul]
    change (D.inputs.correction E i.1 m (1 / 2)).re * _ / 2 * _ ≤ _
    have hn := mul_nonneg (momentCutoff_nonneg ((i.1.natAbs : ℝ)*(m : ℝ)^2 / X)) (hL _ hindex.1)
    have h := mul_le_mul_of_nonneg_right hcoef hn
    dsimp [divisorWeight]
    linarith only [h]
  · intro i hi _
    exact mul_nonneg (divisorWeight_nonneg m) (centralTerm_nonneg D E Y hL hi)

/-- The combined bound for the contribution from all m above one fixed cutoff.
The constant multiplying the error depends only on δ. -/
theorem remark42_large_factors {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ {I : CurveInvariants} (D : DoubleDirichlet I)
      (E : RationalCurve) (X κ K : ℝ), 0 < X → 0 ≤ κ → 0 ≤ K →
      (∀ d, TwistAdmissible (I.conductor E) d → 0 ≤ D.inputs.incompleteCentral E d) →
      (∀ Y : ℝ, 0 < Y → centralMoment D E Y ≤ κ * Y + K * Real.sqrt Y) →
      ∑ i ∈ (smoothedIndices (I.conductor E) X).filter (fun i => T < i.2), centralTerm D E X i ≤
        κ * X / 4 + B * K * Real.sqrt X * (2*X)^δ := by
  classical
  obtain ⟨T,hT⟩ := remark42_divisor_cutoff
  let err (m : ℕ) := divisorWeight m / (m : ℝ)^(1+2*δ)
  have he : Summable err := remark42_divisor_error_summable hδ
  have hne (m : ℕ) : 0 ≤ err m := div_nonneg (divisorWeight_nonneg m) (by positivity)
  refine ⟨T, ∑' m, err m, tsum_nonneg hne, ?_⟩
  intro I D E X κ K hX hκ hK hL hM
  let all := smoothedIndices (I.conductor E) X
  let big := all.filter (fun i => T < i.2)
  let ms := big.image Prod.snd
  let f := centralTerm D E X
  let C := K * Real.sqrt X * (2*X)^δ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ht (m) (hm : m ∈ ms) : T < m ∧ (m : ℝ)^2 < 2*X := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨hi, hT'⟩ := mem_filter.mp hi
    have hi' := mem_smoothedIndices_iff.mp hi
    have hd : 1 ≤ (i.1.natAbs : ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi'.1.1.1))
    exact ⟨hT', (le_mul_of_one_le_left (sq_nonneg _) hd).trans_lt hi'.2⟩
  have hf (m) (hm : m ∈ ms) :
      ∑ i ∈ big.filter (fun i => i.2 = m), f i ≤
        κ*X * (divisorWeight m / (m : ℝ)^2) + C * err m := by
    obtain ⟨hlt,hsq⟩ := ht m hm
    have hp : 0 < m := (Nat.zero_le T).trans_lt hlt
    have hp' : 0 < (m : ℝ) := by exact_mod_cast hp
    have hset : big.filter (fun i => i.2 = m) = all.filter (fun i => i.2 = m) := by
      ext i
      simp only [big,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2 ▸ hlt⟩,h.2⟩⟩
    have hpow : (m : ℝ)^(2*δ) ≤ (2*X)^δ := by
      rw [← Real.rpow_two] at hsq
      rw [Real.rpow_mul hp'.le]
      exact Real.rpow_le_rpow (Real.rpow_nonneg hp'.le _) hsq.le hδ.le
    have hratio : divisorWeight m / (m : ℝ) ≤ (2*X)^δ * err m := calc
      _ = (m : ℝ)^(2*δ) * err m := by
        dsimp [err]
        rw [Real.rpow_add hp', Real.rpow_one]
        have hr := (Real.rpow_pos_of_pos hp' (2*δ)).ne'
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (hne _)
    rw [hset]
    calc
      _ ≤ divisorWeight m * centralMoment D E (X/(m:ℝ)^2) :=
        remark42_fixed_factor D E X hX m hp hL
      _ ≤ divisorWeight m * (κ*(X/(m:ℝ)^2)+K*Real.sqrt (X/(m:ℝ)^2)) :=
        mul_le_mul_of_nonneg_left (hM _ (by positivity)) (divisorWeight_nonneg _)
      _ = κ*X * (divisorWeight m / (m:ℝ)^2) +
          (K*Real.sqrt X)*(divisorWeight m / (m:ℝ)) := by
        rw [Real.sqrt_div hX.le,Real.sqrt_sq hp'.le]
        ring
      _ ≤ _ := by
        dsimp only [C]
        rw [mul_assoc (K*Real.sqrt X) ((2*X)^δ)]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hratio (show 0 ≤ K*Real.sqrt X by positivity)) _
  have hsum :
      ∑ m ∈ ms, ∑ i ∈ big.filter (fun i => i.2 = m), f i = ∑ i ∈ big, f i :=
    sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem Prod.snd hi) f
  change ∑ i ∈ big, f i ≤ _
  rw [← hsum]
  calc
    _ ≤ ∑ m ∈ ms, (κ*X * (divisorWeight m / (m:ℝ)^2) + C * err m) := sum_le_sum hf
    _ = κ*X * (∑ m ∈ ms, divisorWeight m / (m:ℝ)^2) + C*(∑ m ∈ ms, err m) := by
      rw [sum_add_distrib,mul_sum,mul_sum]
    _ ≤ κ*X * (1/4) + C*(∑' m, err m) := by
      exact add_le_add (mul_le_mul_of_nonneg_left (hT ms fun m hm => (ht m hm).1) (by positivity))
        (mul_le_mul_of_nonneg_left (he.sum_le_tsum ms (fun m _ => hne m)) hC)
    _ = _ := by dsimp only [C]; ring

/-- The exact BSD formula alone gives the sign needed when a moment is enlarged. -/
theorem remark42_incomplete_nonneg_of_bsd {I : CurveInvariants} (D : DoubleDirichlet I)
    (bsd : ∀ E, I.centralValue E ≠ 0 → I.centralValue E =
      (I.shaOrder E : ℝ) * minimalDifferentialPeriod E * I.tamagawaProduct E /
        (I.torsionOrder E : ℝ)^2) (E : RationalCurve) (d : ℤ)
    (hd : TwistAdmissible (I.conductor E) d) : 0 ≤ D.inputs.incompleteCentral E d := by
  let F := twistAt E d
  have hfull : 0 ≤ I.centralValue F := by
    by_cases h : I.centralValue F = 0
    · exact h.ge
    · rw [bsd F h]
      have := minimalDifferentialPeriod_nonneg F
      positivity
  have he := rational_restoreEuler D.inputs E hd
  obtain ⟨C,hC,hbound⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower (by norm_num : (0:ℝ)<1)
  have hprod := hbound F (I.conductor E) (I.conductor_pos E)
  have hN : (0:ℝ) < I.conductor E := by exact_mod_cast I.conductor_pos E
  have hpos := (mul_pos hC (Real.rpow_pos_of_pos hN (-1))).trans_le hprod
  rw [show I.centralValue F = _ from he] at hfull
  exact nonneg_of_mul_nonneg_right hfull hpos

/-- Under the paper's Lindelöf estimate and exact BSD identity, the smoothed
moment with bounded square factor retains at least three quarters of its
residue term, up to an explicit conductor-uniform error. -/
theorem remark42_bounded_factors_of_lindelof {I : CurveInvariants} (D : DoubleDirichlet I)
    (M : FirstMomentInputs D) (hLin : Hypothesis12 D)
    (bsd : ∀ E, I.centralValue E ≠ 0 → I.centralValue E =
      (I.shaOrder E : ℝ) * minimalDifferentialPeriod E * I.tamagawaProduct E /
        (I.torsionOrder E : ℝ)^2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ E X, 1 ≤ 2*X → 0 ≤ M.residue E →
      (3/4)*M.residue E*X - C * (I.conductor E : ℝ)^δ * Real.sqrt X * (2*X)^δ ≤
        ∑ i ∈ (smoothedIndices (I.conductor E) X).filter (fun i => i.2 ≤ T), centralTerm D E X i := by
  have error := mellinError_of_lindelof I.conductor
    (fun E t => D.Z E (1/2) (criticalLine t))
    (fun t => smoothingMellin momentCutoff (criticalLine t)) (centralMoment D) M.residue 0
    (integrable_smoothingMellin_weight momentCutoff_smooth momentCutoff_support)
    (M.shifted_contour hLin) hLin
  obtain ⟨K,hK,herr⟩ := error δ hδ
  obtain ⟨T,B,hB,hbig⟩ := remark42_large_factors hδ
  refine ⟨T,(1+B)*K, by positivity, ?_⟩
  intro E X hX hκ
  have hXp : 0 < X := by linarith
  let A := (I.conductor E : ℝ)^δ
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have herror (Y : ℝ) (hY : 0 < Y) : |centralMoment D E Y - M.residue E * Y| ≤ K*A*Real.sqrt Y := by
    simpa only [zero_add] using herr E Y hY
  have hlarge := hbig D E X (M.residue E) (K*A) hXp hκ (by positivity)
    (remark42_incomplete_nonneg_of_bsd D bsd E) (fun Y hY => by linarith [(abs_le.mp (herror Y hY)).2])
  let S := smoothedIndices (I.conductor E) X
  have hsplit : (∑ i ∈ S.filter (fun i => i.2 ≤ T), centralTerm D E X i) +
      (∑ i ∈ S.filter (fun i => T < i.2), centralTerm D E X i) = centralMoment D E X := by
    change _ = ∑ i ∈ S, centralTerm D E X i
    simpa only [not_le] using sum_filter_add_sum_filter_not S (fun i => i.2 ≤ T) (centralTerm D E X)
  have hsmall := (abs_le.mp (herror X hXp)).1
  have hden : 1 ≤ (2*X)^δ := Real.one_le_rpow hX hδ.le
  have hterm := le_mul_of_one_le_right (show 0 ≤ K*A*Real.sqrt X by positivity) hden
  change _ ≤ ∑ i ∈ S.filter (fun i => i.2 ≤ T), centralTerm D E X i
  change (3/4) * M.residue E * X - (1+B)*K*A*Real.sqrt X*(2*X)^δ ≤ _
  change ∑ i ∈ S.filter (fun i => T < i.2), centralTerm D E X i ≤ _ at hlarge
  linarith only [hlarge,hsplit,hsmall,hterm]

/-- For X=N^u/2 the bounded factors retain at least half the main term
once N is large. The hypotheses on δ are the ones in Remark 4.2. -/
theorem remark42_positive_bounded_mass {I : CurveInvariants} (D : DoubleDirichlet I)
    (M : FirstMomentInputs D) (hLin : Hypothesis12 D)
    (bsd : ∀ E, I.centralValue E ≠ 0 → I.centralValue E =
      (I.shaOrder E : ℝ) * minimalDifferentialPeriod E * I.tamagawaProduct E /
        (I.torsionOrder E : ℝ)^2) {u δ c : ℝ} (hδ : 0 < δ) (hsmall : δ < 1/4)
    (hu : δ < u/8) (hc : 0 < c) :
    ∃ T : ℕ, ∃ N₀ : ℝ, ∀ E, let N := (I.conductor E : ℝ)
      let X := N^u / 2
      N₀ ≤ N → c*N^(-δ) ≤ M.residue E →
      M.residue E * X / 2 ≤
        ∑ i ∈ (smoothedIndices (I.conductor E) X).filter (fun i => i.2 ≤ T), centralTerm D E X i := by
  obtain ⟨T,C,hC,hbound⟩ := remark42_bounded_factors_of_lindelof D M hLin bsd hδ
  let e := u/2 - 2*δ - u*δ
  have hu' : 0 < u := by linarith
  have he : 0 < e := by
    dsimp [e]
    nlinarith [mul_lt_mul_of_pos_left hsmall hu']
  obtain ⟨N₀,hlarge⟩ := eventually_atTop.mp ((tendsto_rpow_atTop he).eventually_ge_atTop (8*C/c))
  refine ⟨T, N₀, ?_⟩
  intro E N X hN₀ hκ
  have hN : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ I.conductor E from I.conductor_pos E)
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hX : 0 < X := by dsimp [X]; positivity
  have h2X : 2*X = N^u := by dsimp [X]; ring
  have hpre : c*N^(-δ) ≤ M.residue E := hκ
  have h := hbound E X (h2X ▸ Real.one_le_rpow hN hu'.le)
    ((mul_pos hc (Real.rpow_pos_of_pos hNp (-δ))).le.trans hpre)
  have hsq : Real.sqrt X ≤ N^(u/2) := by
    rw [show u/2 = u*(1/2) by ring, Real.rpow_mul hNp.le, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by dsimp [X]; linarith [Real.rpow_pos_of_pos hNp u])
  have hprod : 8*C ≤ c*N^e := by
    have ht := (div_le_iff₀ hc).mp (hlarge N hN₀)
    linarith only [ht]
  have hid : N^e * N^(δ + u/2 + u*δ) = N^(-δ)*N^u := by
    rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
    congr 1
    dsimp [e]
    ring
  have hpow := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg hNp.le (δ+u/2+u*δ))
  rw [mul_assoc c, hid, ← mul_assoc c] at hpow
  have hupper : C*N^δ * Real.sqrt X * (2*X)^δ ≤ C*N^(δ + u/2 + u*δ) := by
    rw [h2X, ← Real.rpow_mul hNp.le, Real.rpow_add hNp (δ+u/2), Real.rpow_add hNp δ]
    calc
      _ ≤ C*N^δ * N^(u/2) * N^(u*δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
      _ = _ := by ring
  have hscale := mul_le_mul_of_nonneg_right hpre (Real.rpow_nonneg hNp.le u)
  change M.residue E * X / 2 ≤ _
  apply le_trans _ h
  change _ ≤ 3/4*M.residue E*X - C*N^δ*Real.sqrt X*(2*X)^δ
  rw [← h2X] at hpow hscale
  linarith only [hpow,hscale,hupper]

/-- The finite window on which the bounded-square-factor part can be nonzero.
Only positive incomplete central values enter the upper bound. -/
def remark42Window {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (X : ℝ) (T : ℕ) : Finset ℤ :=
  ((smoothedIndices (I.conductor E) X).image Prod.fst).filter (fun d =>
    X < (d.natAbs : ℝ)*(T : ℝ)^2 ∧ (d.natAbs : ℝ) < 2*X ∧ 0 < D.inputs.incompleteCentral E d)

theorem remark42Window_admissible {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (X : ℝ) (T : ℕ) {d : ℤ} (hd : d ∈ remark42Window D E X T) :
    TwistAdmissible (I.conductor E) d := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp hd).1
  exact (mem_smoothedIndices_iff.mp hi).1.1

/-- For each fixed cutoff, project the surviving pairs onto the corresponding
dyadic window of positive twists. The constant is independent of X and E. -/
theorem remark42_bounded_factors_upper (T : ℕ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {I : CurveInvariants} (D : DoubleDirichlet I)
      (E : RationalCurve) (X : ℝ), 0 < X →
      ∑ i ∈ (smoothedIndices (I.conductor E) X).filter (fun i => i.2 ≤ T), centralTerm D E X i ≤
        H * ∑ d ∈ remark42Window D E X T, D.inputs.incompleteCentral E d := by
  classical
  have hbounded : BddAbove (momentCutoff '' Set.Icc (1 : ℝ) 2) :=
    isCompact_Icc.bddAbove_image momentCutoff_smooth.continuous.continuousOn
  obtain ⟨b,hb⟩ := hbounded
  let P := ∑ m ∈ range (T+1), divisorWeight m
  let H := P * max 0 b
  have hP : 0 ≤ P := sum_nonneg (fun m _ => divisorWeight_nonneg m)
  have hH : 0 ≤ H := mul_nonneg hP (le_max_left _ _)
  refine ⟨H * (T+1 : ℕ), by positivity, ?_⟩
  intro I D E X hX
  let S := (smoothedIndices (I.conductor E) X).filter (fun i => i.2 ≤ T)
  let U := remark42Window D E X T
  let f := centralTerm D E X
  let L := D.inputs.incompleteCentral E
  let V := S.filter (fun i => 0 < f i)
  have hs : ∑ i ∈ S, f i ≤ ∑ i ∈ V, f i := by
    have he := sum_filter_add_sum_filter_not S (fun i => 0 < f i) f
    have hn : ∑ i ∈ S.filter (fun i => ¬0 < f i), f i ≤ 0 :=
      sum_nonpos (fun i hi => le_of_not_gt (mem_filter.mp hi).2)
    dsimp [V]
    linarith
  have hup (i : ℤ × ℕ) (hi : i ∈ V) :
      i ∈ U ×ˢ range (T+1) ∧ f i ≤ H * L i.1 := by
    obtain ⟨hi,hpos⟩ := mem_filter.mp hi
    obtain ⟨hi,hm⟩ := mem_filter.mp hi
    obtain ⟨hj,hh⟩ := mem_smoothedIndices_iff.mp hi
    let z := (i.1.natAbs : ℝ) * (i.2 : ℝ)^2 / X
    let a := (D.inputs.correction E i.1 i.2 (1/2)).re
    have ha := correction_bounds_of_seriesIndex D.inputs E hj
    have ha' : 0 ≤ a := zero_le_one.trans ha.1
    have hweight : 0 ≤ a*momentCutoff z/2 := by positivity [momentCutoff_nonneg z]
    change 0 < (a*momentCutoff z/2)*L i.1 at hpos
    have hL : 0 < L i.1 := pos_of_mul_pos_right hpos hweight
    have hz : z ∈ Set.Ioo (1:ℝ) 2 := by
      by_contra hz
      rw [momentCutoff_support z hz] at hpos
      simp at hpos
    have hXlower : X < (i.1.natAbs : ℝ)*(i.2 : ℝ)^2 := by
      simpa only [one_mul] using (lt_div_iff₀ hX).mp hz.1
    have hge : (1 : ℝ) ≤ i.2 := by exact_mod_cast hj.2.1
    have hle : (i.2 : ℝ) ≤ T := by exact_mod_cast hm
    have hupper := (le_mul_of_one_le_right (Nat.cast_nonneg i.1.natAbs)
      (show 1 ≤ (i.2:ℝ)^2 from one_le_pow₀ hge)).trans_lt hh
    have hr : i.2 ∈ range (T+1) := mem_range.mpr (by omega)
    have hcoef : a ≤ P := ha.2.trans (single_le_sum (fun m _ => divisorWeight_nonneg m) hr)
    have hcut : momentCutoff z ≤ max 0 b :=
      (hb ⟨z,Set.Ioo_subset_Icc_self hz,rfl⟩).trans (le_max_right _ _)
    refine ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_image_of_mem Prod.fst hi, ?_, hupper,hL⟩,hr⟩, ?_⟩
    · exact hXlower.trans_le (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) (Nat.cast_nonneg _))
    · change (a*momentCutoff z/2)*L i.1 ≤ H*L i.1
      have h := mul_le_mul hcoef hcut (momentCutoff_nonneg z) hP
      apply mul_le_mul_of_nonneg_right _ hL.le
      apply le_trans _ h
      linarith [mul_nonneg ha' (momentCutoff_nonneg z)]
  change ∑ i ∈ S, f i ≤ _
  calc
    _ ≤ ∑ i ∈ V, f i := hs
    _ ≤ ∑ i ∈ V, H*L i.1 := sum_le_sum fun i hi => (hup i hi).2
    _ ≤ ∑ i ∈ U ×ˢ range (T+1), H*L i.1 := by
      exact sum_le_sum_of_subset_of_nonneg (fun i hi => (hup i hi).1)
        (fun i hi _ => mul_nonneg hH ((mem_filter.mp (mem_product.mp hi).1).2.2.2.le))
    _ = _ := by
      rw [sum_product]
      simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum]
      ring

end
end AbcLFunctions

