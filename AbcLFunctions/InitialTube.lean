import AbcLFunctions.EulerRestoration
import AbcLFunctions.InitialSeries

/-! Absolute summability on the actual initial tube, independent of the twist. -/

namespace AbcLFunctions

open Filter
open scoped Topology

noncomputable section

private theorem norm_lSeries_le_of_cubic {a : ℕ → ℂ}
    (ha : ∀ n : ℕ, n ≠ 0 → ‖a n‖ ≤ (n : ℝ) ^ 3) {s : ℂ} (hs : 5 ≤ s.re) :
    ‖LSeries a s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have hdom (n : ℕ) : ‖LSeries.term a s n‖ ≤ 1 / (n : ℝ) ^ 2 := by
    apply (LSeries.norm_term_le_of_re_le_re a (s := (5 : ℂ)) (by simpa using hs) n).trans
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.norm_term_eq, ite_eq_right hn, show (5 : ℂ).re = 5 by norm_num,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine (div_le_div_of_nonneg_right (ha n hn) (by positivity)).trans_eq ?_
      have hbase : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
  have habs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hsum
  exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hdom hsum)

/-- The full Hasse–Weil continuation is uniformly bounded on the right
boundary used for the weight-two convexity argument. -/
theorem CurveInvariants.norm_lFunction_le_of_re_five (I : CurveInvariants) (E : RationalCurve)
    {s : ℂ} (hs : 5 ≤ s.re) : ‖I.lFunction E s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  rw [I.lFunction_eq_series E s (by linarith), WeierstrassCurve.LSeries]
  exact norm_lSeries_le_of_cubic (fun n hn => norm_rationalLFunction_le_cube E hn) hs

/-- The actual incomplete L-series admits a uniform bound to the right of
`Re s = 5`, independent of the twist and the omitted set. -/
theorem DirichletInputs.norm_incompleteL_le_of_re_five {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) {d : ℤ}
    (hd : TwistAdmissible (I.conductor E) d) {s : ℂ} (hs : 5 ≤ s.re) :
    ‖P.incompleteL E d s‖ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
  rw [P.incompleteL_eq_series E d s hd (by linarith), incompleteLSeries]
  apply norm_lSeries_le_of_cubic
  · intro n hn
    split_ifs
    · exact norm_rationalLFunction_le_cube _ hn
    · simp
  · have hhalf : (1 / 2 : ℂ).re = (1 / 2 : ℝ) := by
      norm_num [Complex.div_re, Complex.normSq_apply]
    rw [Complex.add_re, hhalf]
    linarith

/-- The genuine initial summands of (1.2) have a single absolute majorant
on the entire right tube. This uses only the actual elliptic coefficients. -/
theorem initialSeries_normalConvergence_rightTube {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) :
    ∃ B : (ℤ × ℕ) → ℝ, Summable B ∧ ∀ i (s w : ℂ),
      5 ≤ s.re → 5 ≤ w.re → ‖P.term E s w i‖ ≤ B i := by
  let C : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2
  have hC : 0 ≤ C := tsum_nonneg (fun _ => by positivity)
  obtain ⟨B, hB, hdom⟩ := initialSeries_normalConvergence P E (U := {s : ℂ | 5 ≤ s.re})
    (ρ := 0) (σ := 5) hC (fun _ hs => (by norm_num : (1 / 2 : ℝ) ≤ 5).trans hs)
    (fun s hs d hd => by simpa only [Real.rpow_zero, mul_one] using P.norm_incompleteL_le_of_re_five E hd hs)
    le_rfl (by norm_num)
  exact ⟨B, hB, fun i s w hs hw => hdom i s hs w hw⟩

theorem polarFactor_ne_zero_right {s w : ℂ} (hs : 5 < s.re) (hw : 5 < w.re) :
    LocalFactors.polarFactor (s, w) ≠ 0 := by
  have hv : 1 < (LocalFactors.polarCoordinate (s, w)).re := by
    simp [LocalFactors.polarCoordinate, Complex.mul_re]
    linarith
  have hw₀ : w ≠ 0 := fun h => by norm_num [h] at hw
  have hw₁ : w ≠ 1 := fun h => by norm_num [h] at hw
  have hv₀ : LocalFactors.polarCoordinate (s, w) ≠ 0 := fun h => by norm_num [h] at hv
  have hv₁ : LocalFactors.polarCoordinate (s, w) ≠ 1 := fun h => by simp [h] at hv
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw₀ (sub_ne_zero.mpr hw₁.symm)) hv₀)
    (sub_ne_zero.mpr hv₁.symm)

/-- An entire extension of the cleared initial expansion supplies all data
of the actual double series. Absolute convergence on the tube is proved. -/
def DoubleDirichlet.ofClearedExtension {I : CurveInvariants} (P : DirichletInputs I)
    (F : RationalCurve → ℂ × ℂ → ℂ) (hF : ∀ E, Differentiable ℂ (F E))
    (hEq : ∀ E (s w : ℂ), 5 < s.re → 5 < w.re →
      F E (s, w) = LocalFactors.polarFactor (s, w) * ((∑' i, P.term E s w i) / 2)) :
    DoubleDirichlet I where
  inputs := P
  Z E s w := F E (s, w) / LocalFactors.polarFactor (s, w)
  eq_series E := by
    obtain ⟨B, hB, hdom⟩ := initialSeries_normalConvergence_rightTube P E
    refine ⟨5, fun s w hs hw => ⟨Summable.of_norm_bounded hB (fun i => hdom i s w hs.le hw.le), ?_⟩⟩
    rw [hEq E s w hs hw, mul_comm, mul_div_cancel_right₀ _ (polarFactor_ne_zero_right hs hw)]
  regularized_entire E := ⟨F E, hF E, fun z hz => by
    change F E z = LocalFactors.polarFactor z * (F E z / LocalFactors.polarFactor z)
    field_simp⟩

/-- The initial sum determines the continuation uniquely off its polar
divisors. Choices of regularized entire witnesses give the same values. -/
theorem DoubleDirichlet.z_eq_off_poles_of_term_eq {I : CurveInvariants} (D D' : DoubleDirichlet I)
    (E : RationalCurve) (hterms : ∀ s w i, D.inputs.term E s w i = D'.inputs.term E s w i)
    {z : ℂ × ℂ}
    (hz : LocalFactors.polarFactor z ≠ 0) : D.Z E z.1 z.2 = D'.Z E z.1 z.2 := by
  obtain ⟨F, hF, hreg⟩ := D.regularized_entire E
  obtain ⟨F', hF', hreg'⟩ := D'.regularized_entire E
  obtain ⟨B, hB⟩ := D.eq_series E
  obtain ⟨B', hB'⟩ := D'.eq_series E
  let c : ℝ := max 5 (max B B')
  let p : ℂ × ℂ := ((c + 1 : ℝ), (c + 1 : ℝ))
  have hp₁ : c < p.1.re := by simp [p]
  have hp₂ : c < p.2.re := by simp [p]
  have hleft : ∀ᶠ q : ℂ × ℂ in 𝓝 p, c < q.1.re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).mem_nhds hp₁
  have hright : ∀ᶠ q : ℂ × ℂ in 𝓝 p, c < q.2.re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).mem_nhds hp₂
  have hc₅ : 5 ≤ c := le_max_left _ _
  have hcB : B ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  have hcB' : B' ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hnear : F =ᶠ[𝓝 p] F' := by
    filter_upwards [hleft, hright] with q hq₁ hq₂
    have hq : LocalFactors.polarFactor q ≠ 0 :=
      polarFactor_ne_zero_right (hc₅.trans_lt hq₁) (hc₅.trans_lt hq₂)
    rw [hreg q hq, hreg' q hq, (hB _ _ (hcB.trans_lt hq₁) (hcB.trans_lt hq₂)).2,
      (hB' _ _ (hcB'.trans_lt hq₁) (hcB'.trans_lt hq₂)).2]
    simp only [hterms]
  let line (t : ℂ) : ℂ × ℂ := p + t • (z - p)
  have hl : Differentiable ℂ line := by dsimp [line]; fun_prop
  have hl₀ : line 0 = p := by simp [line]
  have hl₁ : line 1 = z := by simp [line]
  have ht : Tendsto line (𝓝 0) (𝓝 p) := by
    simpa only [hl₀] using (hl.continuous.continuousAt (x := (0 : ℂ))).tendsto
  have heq : F ∘ line = F' ∘ line := AnalyticOnNhd.eq_of_eventuallyEq
    (fun t _ => (hF.comp hl).analyticAt t) (fun t _ => (hF'.comp hl).analyticAt t)
    (hnear.comp_tendsto ht)
  have h := congrFun heq 1
  change F (line 1) = F' (line 1) at h
  rw [hl₁, hreg z hz, hreg' z hz] at h
  exact mul_left_cancel₀ hz h

theorem DoubleDirichlet.z_eq_off_poles {I : CurveInvariants} (D D' : DoubleDirichlet I)
    (hinputs : D.inputs = D'.inputs) (E : RationalCurve) {z : ℂ × ℂ}
    (hz : LocalFactors.polarFactor z ≠ 0) : D.Z E z.1 z.2 = D'.Z E z.1 z.2 :=
  D.z_eq_off_poles_of_term_eq D' E (fun s w i => by rw [hinputs]) hz

end

end AbcLFunctions
