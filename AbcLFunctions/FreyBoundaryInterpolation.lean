import AbcLFunctions.Main
import Mathlib.Analysis.Complex.Hadamard

/-! Interpolation of the two Frey boundary estimates in §4.2. -/

namespace AbcLFunctions

open Asymptotics Filter MeasureTheory Set Complex.HadamardThreeLines
open scoped Topology ContDiff

noncomputable section

/-- Equation (4.2) restricted to its stated family of Frey curves. -/
def FreyLindelofBound {I : CurveInvariants} (D : DoubleDirichlet I) (θ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : AbcTriple) (y : ℝ),
    ‖D.Z (freyCurve t) (1 / 2) (criticalLine y)‖ ≤
      C * (I.conductor (freyCurve t) : ℝ) ^ (θ + δ) * (1 + |y|) ^ A

/-- The growth used in the interpolation can be chosen separately for each curve. -/
def FreyClearedStripFiniteOrder {I : CurveInvariants} (D : DoubleDirichlet I) : Prop :=
  ∀ (t : AbcTriple) (ρ : ℝ), 0 < ρ → ρ < 1 / 4 →
    ∃ C K : ℝ, ∃ m : ℕ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ,
      w.re ∈ Icc (-ρ) (1 + ρ) → 1 ≤ |w.im| →
      ‖w ^ 2 * (1 - w) ^ 2 * D.Z (freyCurve t) (1 / 2) w‖ ≤ C * Real.exp (K * |w.im| ^ m)

/-- Boundary estimates from §4.2 with left exponent `a + 4ρ + O(ν)` and
right exponent `b + O(ν)`. The upper bounds may have constants depending on
both small parameters, uniformly over Frey curves. -/
def FreyBoundaryEstimates {I : CurveInvariants} (D : DoubleDirichlet I) (a b : ℝ) : Prop :=
  ∃ m : ℝ, 0 ≤ m ∧ ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 4 → ∀ ν : ℝ, 0 < ν → ν < ρ / 2 →
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (t : AbcTriple) (y : ℝ),
      ‖D.Z (freyCurve t) (1 / 2) ⟨-ρ, y⟩‖ ≤
        C * (I.conductor (freyCurve t) : ℝ) ^ (a + 4 * ρ + m * ν) * (1 + |y|) ^ k ∧
      ‖D.Z (freyCurve t) (1 / 2) ⟨1 + ρ, y⟩‖ ≤
        C * (I.conductor (freyCurve t) : ℝ) ^ (b + m * ν) * (1 + |y|) ^ k

private theorem central_cleared_slice {I : CurveInvariants} (D : DoubleDirichlet I) (E : RationalCurve) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ ∀ w : ℂ, w ≠ 0 → w ≠ 1 →
      H w = w ^ 2 * (1 - w) ^ 2 * D.Z E (1 / 2) w := by
  obtain ⟨F, hF, hrel⟩ := D.regularized_entire E
  refine ⟨fun w => F (1 / 2, w), hF.comp (by fun_prop), fun w h₀ h₁ => ?_⟩
  have hp : LocalFactors.polarFactor ((1 / 2 : ℂ), w) ≠ 0 := by
    rw [central_polarFactor]
    exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
  change F (1 / 2, w) = _
  rw [hrel _ hp, central_polarFactor]
  ring

/-- A fixed-curve finite order estimate suffices for a bounded function on the strip
once the two boundary functions have been bounded. -/
private theorem bddAbove_strip_of_finite_order {f : ℂ → ℂ} {l r L R : ℝ} (hlr : l < r)
    (hf : DiffContOnCl ℂ f (verticalStrip l r))
    (hleft : ∀ w : ℂ, w.re = l → ‖f w‖ ≤ L) (hright : ∀ w : ℂ, w.re = r → ‖f w‖ ≤ R)
    (hg : ∃ C K : ℝ, ∃ m : ℕ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ,
      w.re ∈ Icc l r → 1 ≤ |w.im| → ‖f w‖ ≤ C * Real.exp (K * |w.im| ^ m)) :
    BddAbove ((norm ∘ f) '' verticalClosedStrip l r) := by
  obtain ⟨C, K, m, hC, hK, hbound⟩ := hg
  let rate := Real.pi / (2 * (r - l))
  have hr : 0 < rate := div_pos Real.pi_pos (by linarith)
  have hr' : rate < Real.pi / (r - l) := by
    dsimp only [rate]
    rw [mul_comm, div_mul_eq_div_div]
    exact div_lt_self (div_pos Real.pi_pos (sub_pos.mpr hlr)) (by norm_num)
  have ht : Tendsto (fun z : ℂ => |z.im|) (comap (abs ∘ Complex.im) atTop) atTop := tendsto_comap
  have hb : f =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 (verticalStrip l r)]
      (fun z => Real.exp (1 * Real.exp (rate * |z.im|))) := by
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    rw [eventually_inf_principal]
    have hdom := ((isLittleO_pow_exp_pos_mul_atTop m hr).const_mul_left K).bound zero_lt_one
    filter_upwards [ht.eventually hdom, ht.eventually (eventually_ge_atTop (1 : ℝ))] with w hw hw₁ hs
    rw [Real.norm_of_nonneg (show 0 ≤ K * |w.im| ^ m by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hw
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    exact (hbound w (Ioo_subset_Icc_self hs) hw₁).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) hC)
  refine ⟨max L R, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact PhragmenLindelof.vertical_strip hf ⟨rate, hr', 1, hb⟩
    (fun z hz => (hleft z hz).trans (le_max_left _ _))
    (fun z hz => (hright z hz).trans (le_max_right _ _)) hw.1 hw.2

private theorem midpoint_rpow {C N : ℝ} (hC : 0 < C) (hN : 0 < N) (a b : ℝ) :
    (C * N ^ a) ^ (1 / 2 : ℝ) * (C * N ^ b) ^ (1 / 2 : ℝ) = C * N ^ ((a + b) / 2) := by
  rw [Real.mul_rpow hC.le (by positivity), Real.mul_rpow hC.le (by positivity),
    ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le]
  calc
    _ = (C ^ (1 / 2 : ℝ) * C ^ (1 / 2 : ℝ)) * (N ^ (a * (1 / 2)) * N ^ (b * (1 / 2))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hC, ← Real.rpow_add hN, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        Real.rpow_one, show a * (1 / 2) + b * (1 / 2) = (a + b) / 2 by ring]

set_option maxHeartbeats 600000 in
private theorem frey_midpoint_bound {I : CurveInvariants} {D : DoubleDirichlet I}
    (hOrder : FreyClearedStripFiniteOrder D) {ρ a b C : ℝ} {k : ℕ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hC : 0 < C)
    (hbound : ∀ (t : AbcTriple) (y : ℝ),
      ‖D.Z (freyCurve t) (1 / 2) ⟨-ρ, y⟩‖ ≤ C * (I.conductor (freyCurve t) : ℝ) ^ a * (1 + |y|) ^ k ∧
      ‖D.Z (freyCurve t) (1 / 2) ⟨1 + ρ, y⟩‖ ≤ C * (I.conductor (freyCurve t) : ℝ) ^ b * (1 + |y|) ^ k) :
    ∃ M : ℝ, 0 < M ∧ ∀ (t : AbcTriple) (y : ℝ),
      ‖D.Z (freyCurve t) (1 / 2) (criticalLine y)‖ ≤
        M * (I.conductor (freyCurve t) : ℝ) ^ ((a + b) / 2) * (1 + |y|) ^ (k + 4) := by
  let B := 144 * C * (2 : ℝ) ^ k
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨16 * B * (3 : ℝ) ^ (k + 4), by positivity, fun t y => ?_⟩
  let E := freyCurve t
  let N : ℝ := I.conductor E
  have hN : 0 < N := by dsimp [N]; exact_mod_cast I.conductor_pos E
  obtain ⟨H, hH, hreg⟩ := central_cleared_slice D E
  let f (w : ℂ) := H w / (w + 2) ^ (k + 4)
  have hden (w : ℂ) (hw : -ρ ≤ w.re) : 1 ≤ ‖w + 2‖ := by
    have h := Complex.abs_re_le_norm (w + 2)
    have he : (w + 2).re = w.re + 2 := by norm_num [Complex.add_re]
    rw [he, abs_of_nonneg (by linarith)] at h
    linarith
  have hd (w : ℂ) (hw : -ρ ≤ w.re) : DifferentiableAt ℂ f w := by
    have hn : w + 2 ≠ 0 := fun h => by have hh := hden w hw; norm_num [h] at hh
    exact (hH.differentiableAt).div ((differentiable_id.add_const (2 : ℂ)).pow (k + 4)).differentiableAt
      (pow_ne_zero _ hn)
  have hlr : -ρ < 1 + ρ := by linarith
  have hf : DiffContOnCl ℂ f (verticalStrip (-ρ) (1 + ρ)) := by
    refine ⟨fun w hw => (hd w hw.1.le).differentiableWithinAt, fun w hw => ?_⟩
    rw [verticalStrip, Complex.closure_preimage_re, closure_Ioo hlr.ne] at hw
    exact (hd w hw.1).continuousAt.continuousWithinAt
  have hf_tail : ∃ C K : ℝ, ∃ m : ℕ, 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ,
      w.re ∈ Icc (-ρ) (1 + ρ) → 1 ≤ |w.im| → ‖f w‖ ≤ C * Real.exp (K * |w.im| ^ m) := by
    obtain ⟨C, K, m, hC, hK, hg⟩ := hOrder t ρ hρ hρ'
    refine ⟨C, K, m, hC, hK, fun w hw ht => ?_⟩
    have h₀ : w ≠ 0 := fun h => by norm_num [h] at ht
    have h₁ : w ≠ 1 := fun h => by norm_num [h] at ht
    dsimp only [f]
    rw [norm_div, norm_pow, hreg w h₀ h₁]
    exact (div_le_self (norm_nonneg _) (one_le_pow₀ (hden w hw.1))).trans (hg w hw ht)
  have hbd (w : ℂ) (hw : -ρ ≤ w.re) (h₀ : w ≠ 0) (h₁ : w ≠ 1) {e : ℝ}
      (hZ : ‖D.Z E (1 / 2) w‖ ≤ C * N ^ e * (1 + |w.im|) ^ k) : ‖f w‖ ≤ B * N ^ e := by
    have hw₂ := hden w hw
    have hpos : 0 < ‖w + 2‖ := zero_lt_one.trans_le hw₂
    have hnorm : ‖w‖ ≤ 3 * ‖w + 2‖ := calc
      _ = ‖(w + 2) - 2‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖w + 2‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by norm_num; linarith
    have hnorm' : ‖1 - w‖ ≤ 4 * ‖w + 2‖ := calc
      _ = ‖(3 : ℂ) - (w + 2)‖ := by congr 1; ring
      _ ≤ ‖(3 : ℂ)‖ + ‖w + 2‖ := norm_sub_le _ _
      _ ≤ _ := by norm_num; linarith
    have hi : 1 + |w.im| ≤ 2 * ‖w + 2‖ := by
      have hz := Complex.abs_im_le_norm (w + 2)
      norm_num [Complex.add_im] at hz
      linarith
    dsimp only [f]
    rw [norm_div, norm_pow, hreg w h₀ h₁, norm_mul, norm_mul, norm_pow, norm_pow]
    apply (div_le_iff₀ (pow_pos hpos _)).2
    calc
      _ ≤ ((3 * ‖w + 2‖) ^ 2 * (4 * ‖w + 2‖) ^ 2) * (C * N ^ e * (2 * ‖w + 2‖) ^ k) := by
        gcongr
        exact hZ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi _) (by positivity))
      _ = (B * N ^ e) * ‖w + 2‖ ^ (k + 4) := by
        dsimp only [B]
        rw [pow_add, mul_pow]
        ring
  have hleft (w : ℂ) (hw : w.re = -ρ) : ‖f w‖ ≤ B * N ^ a := by
    have h₀ : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; linarith
    have h₁ : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw; linarith
    have h : (⟨-ρ, w.im⟩ : ℂ) = w := Complex.ext hw.symm rfl
    exact hbd w hw.ge h₀ h₁ (by simpa only [h] using (hbound t w.im).1)
  have hright (w : ℂ) (hw : w.re = 1 + ρ) : ‖f w‖ ≤ B * N ^ b := by
    have h₀ : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; linarith
    have h₁ : w ≠ 1 := fun h => by rw [h, Complex.one_re] at hw; linarith
    have h : (⟨1 + ρ, w.im⟩ : ℂ) = w := Complex.ext hw.symm rfl
    exact hbd w (by linarith) h₀ h₁ (by simpa only [h] using (hbound t w.im).2)
  let w := criticalLine y
  have hw : w ∈ verticalClosedStrip (-ρ) (1 + ρ) := ⟨by simp [w]; linarith, by simp [w]; linarith⟩
  have hinterp := norm_le_interp_of_mem_verticalClosedStrip' hlr hw hf
    (bddAbove_strip_of_finite_order hlr hf hleft hright hf_tail) hleft hright
  have hmid : (w.re - -ρ) / (1 + ρ - -ρ) = 1 / 2 := by
    dsimp only [w]
    rw [criticalLine_re]
    apply (div_eq_iff (sub_ne_zero.mpr hlr.ne')).mpr
    ring
  rw [hmid, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, midpoint_rpow hB hN] at hinterp
  have hw₀ : w ≠ 0 := fun h => by have hh := congrArg Complex.re h; norm_num [w] at hh
  have hw₁ : w ≠ 1 := fun h => by have hh := congrArg Complex.re h; norm_num [w] at hh
  have hwL : (1 / 2 : ℝ) ≤ ‖w‖ := by
    simpa [w] using Complex.abs_re_le_norm w
  have hwR : (1 / 2 : ℝ) ≤ ‖1 - w‖ := by
    have h := Complex.abs_re_le_norm (1 - w)
    norm_num [Complex.sub_re, w] at h
    exact h
  have hwU : ‖w + 2‖ ≤ 3 * (1 + |y|) := by
    have h := Complex.norm_le_abs_re_add_abs_im (w + 2)
    norm_num [Complex.add_re, Complex.add_im, criticalLine, w] at h
    change ‖(⟨1 / 2, y⟩ : ℂ) + 2‖ ≤ _
    linarith [abs_nonneg y]
  change ‖H w / (w + 2) ^ (k + 4)‖ ≤ _ at hinterp
  rw [norm_div, norm_pow, hreg w hw₀ hw₁, norm_mul, norm_mul, norm_pow, norm_pow] at hinterp
  have hz := (div_le_iff₀ (pow_pos (zero_lt_one.trans_le (hden w hw.1)) _)).mp hinterp
  calc
    _ = 16 * ((1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ 2 * ‖D.Z E (1 / 2) w‖) := by ring
    _ ≤ 16 * (‖w‖ ^ 2 * ‖1 - w‖ ^ 2 * ‖D.Z E (1 / 2) w‖) := by gcongr
    _ ≤ 16 * ((B * N ^ ((a + b) / 2)) * ‖w + 2‖ ^ (k + 4)) := by gcongr
    _ ≤ 16 * ((B * N ^ ((a + b) / 2)) * (3 * (1 + |y|)) ^ (k + 4)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Interpolating the two analytic boundary inputs gives (4.2), with the mean
of the two main conductor exponents. -/
theorem freyLindelofBound_of_boundaryEstimates {I : CurveInvariants} {D : DoubleDirichlet I} {a b : ℝ}
    (hOrder : FreyClearedStripFiniteOrder D) (hBoundary : FreyBoundaryEstimates D a b) :
    FreyLindelofBound D ((a + b) / 2) := by
  obtain ⟨m, hm, h⟩ := hBoundary
  intro δ hδ
  let ρ := min (1 / 8 : ℝ) (δ / 8)
  let ν := min (ρ / 4) (δ / (4 * (m + 1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ' : ρ < 1 / 4 := (min_le_left _ _).trans_lt (by norm_num)
  have hν : 0 < ν := lt_min (by positivity) (by positivity)
  have hν' : ν < ρ / 2 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨C, hC, k, hbound⟩ := h ρ hρ hρ' ν hν hν'
  obtain ⟨M, hM, hmid⟩ := frey_midpoint_bound hOrder hρ hρ' hC hbound
  refine ⟨M, hM, (k + 4 : ℕ), by positivity, fun t y => ?_⟩
  rw [Real.rpow_natCast]
  have hN : (1 : ℝ) ≤ I.conductor (freyCurve t) := by exact_mod_cast I.conductor_pos (freyCurve t)
  have hνm : ν * (4 * (m + 1)) ≤ δ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hρδ : ρ ≤ δ / 8 := min_le_right _ _
  exact (hmid t y).trans (by
    gcongr
    nlinarith only [hνm, hρδ, hν.le, hδ.le])

theorem freyLindelofBound_seven_eighths {I : CurveInvariants} {D : DoubleDirichlet I}
    (hOrder : FreyClearedStripFiniteOrder D) (hBoundary : FreyBoundaryEstimates D (3 / 2) (1 / 4)) :
    FreyLindelofBound D (7 / 8) := by
  convert freyLindelofBound_of_boundaryEstimates hOrder hBoundary using 1
  norm_num

theorem freyLindelofBound_half {I : CurveInvariants} {D : DoubleDirichlet I}
    (hOrder : FreyClearedStripFiniteOrder D) (hBoundary : FreyBoundaryEstimates D 1 0) :
    FreyLindelofBound D (1 / 2) := by
  convert freyLindelofBound_of_boundaryEstimates hOrder hBoundary using 1
  norm_num

set_option maxHeartbeats 1000000 in
/-- The first-moment contour shift with a boundary estimate for a single curve. -/
private theorem FirstMomentInputs.shifted_contour_of_pointwise_bound {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D)
    (E : RationalCurve) {L A : ℝ} (hL : 0 ≤ L)
    (hleft : ∀ w : ℂ, w.re = 1 / 2 → ‖D.Z E (1 / 2) w‖ ≤ L * (1 + |w.im|) ^ A)
    (X : ℝ) (hX : 0 < X) :
    (((smoothedMoment D momentCutoff momentCutoff_nonneg
      (correction_nonneg_of_seriesIndex D.inputs)).value
      D.inputs.incompleteCentral E X - M.residue E * X : ℝ) : ℂ) =
      criticalMellinIntegral (fun t => D.Z E (1 / 2) (criticalLine t))
        (fun t => smoothingMellin momentCutoff (criticalLine t)) X := by
  obtain ⟨C, κ, hC, hcompact⟩ := M.incomplete_compact_growth E 1 zero_lt_one
  have hc := hcompact (1 / 2 : ℂ) (by norm_num) (by norm_num [norm_div])
  obtain ⟨B₀, hfar⟩ := central_far_right_of_uniform_twist_bounds D E
    (M.incomplete_compact_growth E)
  let b : ℝ := max B₀ (max 1 (κ + 1)) + 1
  have hbgt : max B₀ (max 1 (κ + 1)) < b := lt_add_of_pos_right _ zero_lt_one
  have hbfar : B₀ < b := (le_max_left _ _).trans_lt hbgt
  have hb1 : 1 < b := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hbgt
  have hbκ : κ + 1 < b := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hbgt
  have hbhalf : (1 / 2 : ℝ) ≤ b := (by norm_num : (1 / 2 : ℝ) ≤ 1).trans hb1.le
  let Z := D.Z E (1 / 2)
  let f : ℝ → ℂ := fun x => momentCutoff x
  let V : ℂ → ℂ := fun w => (X : ℂ) ^ w
  let K : ℂ → ℂ := fun w => mellin f w * V w
  let F : ℂ → ℂ := fun w => Z w * mellin f w * V w
  let ρ : ℂ := M.residue E
  have hf : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (fun x => Complex.ofRealCLM (momentCutoff x))
    exact Complex.ofRealCLM.contDiff.comp momentCutoff_smooth
  have hs : Function.support f ⊆ Icc (1 : ℝ) 2 := by
    intro x hx
    by_contra hnot
    exact hx (by simp [f, momentCutoff_support x (fun hx' => hnot (Ioo_subset_Icc_self hx'))])
  have hV : Differentiable ℂ V := by
    dsimp only [V]
    simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne')]
    fun_prop
  have hK : Differentiable ℂ K :=
    (mellin_differentiable_of_supported hf.continuous hs).mul hV
  have hK₁ : K 1 = (X : ℂ) := by
    change mellin (fun x => (momentCutoff x : ℂ)) 1 * (X : ℂ) ^ (1 : ℂ) = _
    rw [mellin_ofReal_one, integral_complex_ofReal, momentCutoff_integral,
      Complex.ofReal_one, one_mul, Complex.cpow_one]
  obtain ⟨H, hH, hdecomp⟩ := D.central_laurent E ρ (M.residue_classes E).tendsto
  let G := fun w : ℂ => H w * K w + ρ * dslope K 1 w
  have hGanalytic : AnalyticOnNhd ℂ G ({0}ᶜ : Set ℂ) := by
    intro w hw
    exact ((hH w hw).mul (hK.analyticAt w)).add
      (analyticAt_const.mul ((hK.analyticAt w).dslope 1))
  have hG : DifferentiableOn ℂ G {w : ℂ | w.re ∈ Icc (1 / 2 : ℝ) b} := by
    intro w hw
    have hwp : 0 < w.re := lt_of_lt_of_le (by norm_num) hw.1
    have hw0 : w ≠ 0 := fun hz => by simp [hz] at hwp
    exact (hGanalytic w hw0).differentiableAt.differentiableWithinAt
  have hrelation (w : ℂ) (hw : w.re ∈ Icc (1 / 2 : ℝ) b)
      (hw1 : w ≠ ((1 : ℝ) : ℂ)) : F w = G w + (ρ * X) / (w - ((1 : ℝ) : ℂ)) := by
    have hwp : 0 < w.re := lt_of_lt_of_le (by norm_num) hw.1
    have hw0 : w ≠ 0 := fun hz => by simp [hz] at hwp
    have hw1' : w ≠ (1 : ℂ) := by simpa using hw1
    change Z w * mellin f w * V w = _
    rw [mul_assoc]
    change D.Z E (1 / 2) w * K w = H w * K w + ρ * dslope K 1 w + _
    rw [hdecomp w hw0 hw1', dslope_of_ne K hw1', slope_def_field, hK₁, Complex.ofReal_one]
    field_simp
    ring
  obtain ⟨B', _, hright⟩ := D.central_right_boundary_bound E (M.incomplete_compact_growth E)
  let b' := max b B' + 1
  have hbb' : b < b' := (le_max_left _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have hB' : B' < b' := (le_max_right _ _).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  obtain ⟨R, hR, hRbound⟩ := hright b' hB'
  obtain ⟨P, p, hP, hp, hPbound⟩ :=
    D.central_polynomial_strip E (hb1.trans hbb') hL hR hleft hRbound M.finite_order
  have hgrowth : ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w : ℂ,
      w.re ∈ Icc (1 / 2 : ℝ) b → 1 ≤ |w.im| → ‖D.Z E (1 / 2) w‖ ≤ C * (1 + |w.im|) ^ A :=
    ⟨P, p, hP, hp, fun w hw ht => hPbound w ⟨hw.1, hw.2.trans hbb'.le⟩ ht⟩
  obtain ⟨B, hB, htail⟩ := mellin_weighted_tail_bound hX hf hs
    hgrowth
  have hline (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) b) (hx1 : x ≠ 1) :
      Integrable (fun t : ℝ => F ⟨x, t⟩) := by
    have hx0 : x ≠ 0 := (lt_of_lt_of_le (by norm_num) hx.1).ne'
    have hmk : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) := by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    have hline_cont : Continuous (fun t : ℝ => F ⟨x, t⟩) := by
      have heq : (fun t : ℝ => F ⟨x, t⟩) =
          fun t => G ⟨x, t⟩ + (ρ * X) / ((⟨x, t⟩ : ℂ) - ((1 : ℝ) : ℂ)) := by
        funext t
        exact hrelation _ hx (fun h => hx1 (congrArg Complex.re h))
      rw [heq]
      have hcG : Continuous (fun t : ℝ => G ⟨x, t⟩) := by
        rw [continuous_iff_continuousAt]
        intro t
        have hGAt := (hGanalytic (⟨x, t⟩ : ℂ) (fun h => hx0 (congrArg Complex.re h))).continuousAt
        exact hGAt.comp hmk.continuousAt
      exact hcG.add (continuous_const.div (hmk.sub continuous_const)
        (fun t => sub_ne_zero.mpr fun h => hx1 (congrArg Complex.re h)))
    exact integrable_of_continuous_inv_sq_tail hline_cont hB (fun t ht => htail ⟨x, t⟩ hx ht)
  have hL := hline (1 / 2) ⟨le_rfl, hbhalf⟩ (by norm_num)
  have hR := hline b ⟨hbhalf, le_rfl⟩ hb1.ne'
  have hshift := contourShift_one_real_pole (F := F) (G := G) (r := 1) (res := ρ * X)
    (by norm_num) hb1 hG hrelation hL hR (strip_decay_of_inv_sq_tail htail)
  have habs := centralTermsSummable_of_convexity D.inputs E hC hc (b : ℂ)
    (by simpa using hb1.le) (by simpa using hbκ)
  have hseries (t : ℝ) := hfar (⟨b, t⟩ : ℂ) hbfar
  have hstart := smoothedMoment_eq_initialMellin D E b hX momentCutoff_nonneg
    momentCutoff_smooth momentCutoff_support habs hseries
  let S : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  have hS : S * ((2 * Real.pi : ℝ) : ℂ) = 1 := by
    have hr : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    rw [show S = ((1 / (2 * Real.pi) : ℝ) : ℂ) from rfl, ← Complex.ofReal_mul,
      div_mul_cancel₀ _ hr, Complex.ofReal_one]
  have hscaled := congrArg (fun z : ℂ => S * z) hshift
  change S * ((∫ t : ℝ, F ⟨b, t⟩) - (∫ t : ℝ, F ⟨1 / 2, t⟩)) =
    S * (((2 * Real.pi : ℝ) : ℂ) * (ρ * X)) at hscaled
  rw [mul_sub, ← mul_assoc, hS, one_mul] at hscaled
  rw [Complex.ofReal_sub, Complex.ofReal_mul, hstart]
  change S * (∫ t : ℝ, F ⟨b, t⟩) - ρ * (X : ℂ) = S * (∫ t : ℝ, F ⟨1 / 2, t⟩)
  linear_combination hscaled

/-- The small-twist conclusion of Theorem 3.1 on the Frey family alone. -/
theorem frey_smallTwists_of_lindelof {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c * (I.conductor (freyCurve t) : ℝ) ^ (-δ) ≤ M.residue (freyCurve t))
    {θ : ℝ} (hLindelof : FreyLindelofBound D θ) :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 0 < B ∧
      ∀ t : AbcTriple, ∃ d, TwistAdmissible (I.conductor (freyCurve t)) d ∧
        (d.natAbs : ℝ) ≤ C * (I.conductor (freyCurve t) : ℝ) ^ (2 * θ + η) ∧
        B * (I.conductor (freyCurve t) : ℝ) ^ (-η) ≤ I.centralValue (twistAt (freyCurve t) d) := by
  let moment := smoothedMoment D momentCutoff momentCutoff_nonneg
    (correction_nonneg_of_seriesIndex D.inputs)
  let familyMoment : TwistMoment (fun t => I.conductor (freyCurve t)) :=
    ⟨fun t => moment.indices (freyCurve t), fun t => moment.weight (freyCurve t),
      fun t => moment.weight_nonneg (freyCurve t), fun t => moment.weight_support (freyCurve t)⟩
  have hshift (t : AbcTriple) (X : ℝ) (hX : 0 < X) :
      ((moment.value D.inputs.incompleteCentral (freyCurve t) X - M.residue (freyCurve t) * X : ℝ) : ℂ) =
        criticalMellinIntegral (fun y => D.Z (freyCurve t) (1 / 2) (criticalLine y))
          (fun y => smoothingMellin momentCutoff (criticalLine y)) X := by
    obtain ⟨C, hC, A, _, hZ⟩ := hLindelof 1 zero_lt_one
    refine M.shifted_contour_of_pointwise_bound (freyCurve t)
      (L := C * (I.conductor (freyCurve t) : ℝ) ^ (θ + 1)) (A := A) (by positivity) ?_ X hX
    intro w hw
    have he : criticalLine w.im = w := Complex.ext hw.symm rfl
    simpa only [he] using hZ t w.im
  have herror := mellinError_of_lindelof (fun t => I.conductor (freyCurve t))
    (fun t y => D.Z (freyCurve t) (1 / 2) (criticalLine y))
    (fun y => smoothingMellin momentCutoff (criticalLine y))
    (fun t => moment.value D.inputs.incompleteCentral (freyCurve t)) (fun t => M.residue (freyCurve t)) θ
    (integrable_smoothingMellin_weight momentCutoff_smooth momentCutoff_support) hshift hLindelof
  refine smallTwists_of_moment_with_loss (fun t => I.conductor_pos (freyCurve t))
    (L₀ := fun t => D.inputs.incompleteCentral (freyCurve t))
    (localProduct := fun t d => rationalCanonicalOmittedEulerProduct
      (twistAt (freyCurve t) d) (2 * I.conductor (freyCurve t))) familyMoment ?_ lower herror ?_ ?_
  · obtain ⟨W, hW, hbound⟩ := momentCutoff_mass_bound (D := D)
    exact ⟨W, hW, fun t => hbound (freyCurve t)⟩
  · intro δ hδ
    obtain ⟨F, hF, hbound⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower hδ
    exact ⟨F, hF, fun t d _ => hbound (twistAt (freyCurve t) d)
      (I.conductor (freyCurve t)) (I.conductor_pos (freyCurve t))⟩
  · exact fun t d hd => rational_restoreEuler D.inputs (freyCurve t) hd

/-- Equation (4.3) uses the central-line estimate only on Frey curves. -/
theorem abc_with_frey_conductor_loss {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c * (I.conductor (freyCurve t) : ℝ) ^ (-δ) ≤ M.residue (freyCurve t))
    (hFrey : FreyEstimates I) (hBSD : I.Hypothesis11)
    {θ : ℝ} (hθ : 0 ≤ θ) (hLindelof : FreyLindelofBound D θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ t : AbcTriple, (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (1 + 2 * θ + ε) :=
  (freyArithmetic I).abc_bound hFrey.toArithmetic hθ
    (freyTwistBounds_of_smallTwists hBSD θ (frey_smallTwists_of_lindelof M lower hLindelof))

/-- The §4.2 exponent from the Heath-Brown and local reflection boundary inputs. -/
theorem abc_eleven_fourths_of_frey_boundary {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c * (I.conductor (freyCurve t) : ℝ) ^ (-δ) ≤ M.residue (freyCurve t))
    (hFrey : FreyEstimates I) (hBSD : I.Hypothesis11)
    (hOrder : FreyClearedStripFiniteOrder D) (hBoundary : FreyBoundaryEstimates D (3 / 2) (1 / 4)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ t : AbcTriple, (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (11 / 4 + ε) := by
  have he : (1 : ℝ) + 2 * (7 / 8) = 11 / 4 := by norm_num
  simpa only [he] using abc_with_frey_conductor_loss M lower hFrey hBSD
    (by norm_num) (freyLindelofBound_seven_eighths hOrder hBoundary)

/-- The §4.2 exponent from the stronger boundary inputs under twist GRH. -/
theorem abc_two_of_frey_boundary {I : CurveInvariants} {D : DoubleDirichlet I}
    (M : FirstMomentInputs D)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      c * (I.conductor (freyCurve t) : ℝ) ^ (-δ) ≤ M.residue (freyCurve t))
    (hFrey : FreyEstimates I) (hBSD : I.Hypothesis11)
    (hOrder : FreyClearedStripFiniteOrder D) (hBoundary : FreyBoundaryEstimates D 1 0) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ t : AbcTriple, (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (2 + ε) := by
  have he : (1 : ℝ) + 2 * (1 / 2) = 2 := by norm_num
  simpa only [he] using abc_with_frey_conductor_loss M lower hFrey hBSD
    (by norm_num) (freyLindelofBound_half hOrder hBoundary)

end
end AbcLFunctions

