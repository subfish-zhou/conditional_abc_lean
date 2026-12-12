import AbcLFunctions.ContourShift
import AbcLFunctions.WatkinsMellin

/-! A one-pole Mellin shift for the weight `x * exp (-x)`. -/

namespace AbcLFunctions

open MeasureTheory Set

noncomputable section

/-- The weight with Mellin transform `Γ(z+1)`, evaluated at `n/X`. -/
def adjointSmallWeight (X : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) / X) * Real.exp (-((n : ℝ) / X))

private def smallContourIntegrand (L : ℂ → ℂ) (X : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (z + 1) * (X : ℂ) ^ z * L z

private theorem gamma_analyticAt_pos {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Complex.Gamma z := by
  have h : DifferentiableOn ℂ Complex.Gamma {w : ℂ | 0 < w.re} := by
    intro w hw
    apply (Complex.differentiableAt_Gamma w (fun n he => ?_)).differentiableWithinAt
    have hre := congrArg Complex.re he
    simp only [Complex.neg_re, Complex.natCast_re] at hre
    exact (not_lt_of_ge (by linarith [Nat.cast_nonneg (α := ℝ) n] : w.re ≤ 0)) hw
  exact h.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) z hz

set_option maxHeartbeats 1000000 in
private theorem smallContour_right_eq_sum (a : ℕ → ℝ) {L : ℂ → ℂ} {X : ℝ}
    (hX : 0 < X)
    (ha : Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ)))
    (hL : ∀ t : ℝ, L ⟨5, t⟩ = ∑' n : ℕ,
      (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(⟨5, t⟩ : ℂ))) :
    (Summable fun n : ℕ => a n * adjointSmallWeight X n) ∧
      ((∑' n : ℕ, a n * adjointSmallWeight X n : ℝ) : ℂ) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, smallContourIntegrand L X ⟨5, t⟩ := by
  let n (i : ℕ) : ℝ := (i + 1 : ℕ)
  let g (i : ℕ) : ℂ := ((a (i + 1) * (n i / X) : ℝ) : ℂ)
  have hn (i : ℕ) : 0 < n i := by dsimp [n]; positivity
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hg : Summable fun i => ‖g i‖ * (n i) ^ (-(6 : ℝ)) := by
    apply (ha.div_const X).congr
    intro i
    change |a (i + 1)| * (n i) ^ (-(5 : ℝ)) / X = _
    dsimp only [g]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (hn i) hX)]
    have hp : n i ^ (1 : ℝ) * n i ^ (-(6 : ℝ)) = n i ^ (-(5 : ℝ)) := by
      rw [← Real.rpow_add (hn i)]
      norm_num
    rw [← hp, Real.rpow_one]
    ring
  obtain ⟨hs, he⟩ := expSmoothedDirichlet_mellin g n hn (u := 6) (by norm_num) hX hg
  have ht (i : ℕ) : g i * (Real.exp (-(n i / X)) : ℂ) =
      ((a (i + 1) * adjointSmallWeight X (i + 1) : ℝ) : ℂ) := by
    simp only [g, n, adjointSmallWeight, Complex.ofReal_mul, mul_assoc]
  simp_rw [ht] at hs he
  have hsum : Summable fun i : ℕ => a i * adjointSmallWeight X i :=
    (summable_nat_add_iff 1).mp (Complex.summable_ofReal.mp hs.of_norm)
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_eq_zero_add, show a 0 * adjointSmallWeight X 0 = 0 by simp [adjointSmallWeight],
    zero_add, Complex.ofReal_tsum, he, Complex.real_smul]
  apply congrArg (fun z : ℂ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * z)
  apply integral_congr_ae
  filter_upwards [] with t
  let z : ℂ := ⟨5, t⟩
  have hz : (↑(6 : ℝ) : ℂ) + (t : ℂ) * Complex.I = z + 1 := by
    apply Complex.ext <;> norm_num [z, Complex.mul_re, Complex.mul_im]
  rw [hz]
  have hv : (X : ℂ) * (∑' i, g i * (n i : ℂ) ^ (-(z + 1))) = L z := by
    rw [show L z = _ from hL t, ← tsum_mul_left]
    apply tsum_congr
    intro i
    have hnC : (n i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hn i).ne'
    have hpow : (n i : ℂ) * (n i : ℂ) ^ (-(z + 1)) = (n i : ℂ) ^ (-z) := by
      calc
        _ = (n i : ℂ) ^ (1 + -(z + 1)) := by rw [Complex.cpow_add _ _ hnC, Complex.cpow_one]
        _ = _ := by rw [show (1 : ℂ) + -(z + 1) = -z by ring]
    dsimp only [g]
    rw [Complex.ofReal_mul, Complex.ofReal_div]
    calc
      _ = (a (i + 1) : ℂ) * ((n i : ℂ) * (n i : ℂ) ^ (-(z + 1))) := by
        field_simp
      _ = _ := by rw [hpow]; simp only [n, z, Complex.ofReal_natCast]
  rw [Complex.cpow_add _ _ hXc, Complex.cpow_one, ← mul_assoc,
    mul_assoc (Complex.Gamma (z + 1) * (X : ℂ) ^ z), hv]
  rfl

set_option maxHeartbeats 1000000 in
private theorem smallContour_shift {σ : ℝ} (hσ : -1 < σ) (hσ' : σ < 0)
    {L J : ℂ → ℂ} {ρ : ℂ} {X : ℝ} (hX : 0 < X)
    (hJ : AnalyticOnNhd ℂ J {z : ℂ | z.re ∈ Icc σ 5}) (hJ₁ : J 1 = ρ)
    (hreg : ∀ z : ℂ, z.re ∈ Icc σ 5 → z ≠ 1 → J z = (z - 1) * L z)
    (hpoly : ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ z : ℂ,
      z.re ∈ Icc σ 5 → 1 ≤ |z.im| → ‖L z‖ ≤ D * |z.im| ^ N) :
    (Integrable fun t : ℝ => smallContourIntegrand L X ⟨σ, t⟩) ∧
      (∫ t : ℝ, smallContourIntegrand L X ⟨5, t⟩) -
        (∫ t : ℝ, smallContourIntegrand L X ⟨σ, t⟩) =
      ((2 * Real.pi : ℝ) : ℂ) * (ρ * (X : ℂ)) := by
  let U : Set ℂ := {z | z.re ∈ Icc σ 5}
  let F := smallContourIntegrand L X
  let H : ℂ → ℂ := fun z => Complex.Gamma (z + 1) * (X : ℂ) ^ z * J z
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have hH : AnalyticOnNhd ℂ H U := by
    intro z hz
    have hpos : 0 < (z + 1).re := by
      rw [Complex.add_re, Complex.one_re]
      linarith [hz.1]
    have hz₁ : AnalyticAt ℂ (fun z : ℂ => z + 1) z := by fun_prop
    have hΓ := (gamma_analyticAt_pos hpos).comp_of_eq hz₁ rfl
    have hp := (differentiable_id.const_cpow (Or.inl hXc)).analyticAt z
    exact (hΓ.mul hp).mul (hJ z hz)
  have hF (z : ℂ) (hz : z ∈ U) (hne : z ≠ 1) : F z = H z / (z - 1) := by
    dsimp [F, H, smallContourIntegrand]
    rw [hreg z hz hne]
    field_simp
  obtain ⟨D, hD, N, hN⟩ := hpoly
  obtain ⟨K, hK, hΓ⟩ := gamma_strip_inverse_power (σ + 1) 6 (N + 2)
  let M : ℝ := max (X ^ σ) (X ^ (5 : ℝ))
  have hM : 0 ≤ M := (Real.rpow_nonneg hX.le _).trans (le_max_left _ _)
  have htail (z : ℂ) (hz : z ∈ U) (ht : 1 ≤ |z.im|) :
      ‖F z‖ ≤ (K * M * D) / |z.im| ^ (2 : ℕ) := by
    have hΓz : ‖Complex.Gamma (z + 1)‖ ≤ K / |z.im| ^ (N + 2) := by
      have hz' : (z + 1).re ∈ Icc (σ + 1) 6 := by
        simp only [Complex.add_re, Complex.one_re, mem_Icc]
        constructor <;> linarith [hz.1, hz.2]
      simpa only [Complex.add_im, Complex.one_im, add_zero] using
        hΓ (z + 1) hz' (by simpa only [Complex.add_im, Complex.one_im, add_zero] using ht)
    have hXz : ‖(X : ℂ) ^ z‖ ≤ M := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX]
      by_cases hX₁ : 1 ≤ X
      · exact (Real.rpow_le_rpow_of_exponent_le hX₁ hz.2).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hX (le_of_not_ge hX₁) hz.1).trans (le_max_left _ _)
    simp only [F, smallContourIntegrand, norm_mul]
    calc
      _ ≤ (K / |z.im| ^ (N + 2)) * M * (D * |z.im| ^ N) := by
        gcongr
        exact hN z hz ht
      _ = _ := by
        rw [pow_add]
        have hne := (zero_lt_one.trans_le ht).ne'
        field_simp [hne]
  have hline (x : ℝ) (hx : x ∈ Icc σ 5) (hx₁ : x ≠ 1) :
      Integrable (fun t : ℝ => F ⟨x, t⟩) := by
    have hn (t : ℝ) : (⟨x, t⟩ : ℂ) ≠ 1 := fun h => hx₁ (congrArg Complex.re h)
    have hm : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) := by
      simp only [Complex.mk_eq_add_mul_I]; fun_prop
    have hc : Continuous (fun t : ℝ => F ⟨x, t⟩) := by
      simp_rw [fun t : ℝ => hF ⟨x, t⟩ hx (hn t)]
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ((hH ⟨x, t⟩ hx).continuousAt.comp_of_eq hm.continuousAt rfl).div
        (hm.continuousAt.sub continuousAt_const) (sub_ne_zero.mpr (hn t))
    exact integrable_of_continuous_inv_sq_tail hc (by positivity) (fun t ht => htail ⟨x, t⟩ hx ht)
  have hleft := hline σ ⟨le_rfl,by linarith⟩ (by linarith)
  have hright := hline 5 ⟨by linarith,le_rfl⟩ (by norm_num)
  have hsplit (z : ℂ) (hz : z ∈ U) (hne : z ≠ (↑(1 : ℝ) : ℂ)) :
      F z = dslope H 1 z + H 1 / (z - (↑(1 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_one] at hne ⊢
    rw [hF z hz hne, dslope_of_ne H hne, slope_def_field, sub_div, sub_add_cancel]
  have he := contourShift_one_real_pole (a := σ) (r := 1) (b := 5) (by linarith) (by norm_num)
    ((hH.dslope 1).differentiableOn) hsplit hleft hright (strip_decay_of_inv_sq_tail htail)
  have hAtOne : H 1 = ρ * (X : ℂ) := by
    dsimp [H]
    rw [Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, Complex.cpow_one, hJ₁]
    ring
  exact ⟨hleft, he.trans (congrArg _ hAtOne)⟩

set_option maxHeartbeats 1000000 in
/-- The error in the one-pole shift is linear in the left boundary bound C.
Only the constant K depends on the height exponent. -/
theorem adjoint_smoothed_error_linear_at {σ : ℝ} (hσ : -1 < σ) (hσ' : σ < 0) (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ), 0 ≤ C → ∀ (a : ℕ → ℝ) (L J : ℂ → ℂ) (ρ : ℝ),
      AnalyticOnNhd ℂ J {z : ℂ | z.re ∈ Icc σ 5} → J 1 = (ρ : ℂ) →
      (∀ z : ℂ, z.re ∈ Icc σ 5 → z ≠ 1 → J z = (z - 1) * L z) →
      (Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ))) →
      (∀ t : ℝ, L ⟨5, t⟩ = ∑' n : ℕ, (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(⟨5, t⟩ : ℂ))) →
      (∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ z : ℂ,
        z.re ∈ Icc σ 5 → 1 ≤ |z.im| → ‖L z‖ ≤ D * |z.im| ^ N) →
      (∀ t : ℝ, ‖L ⟨σ, t⟩‖ ≤ C * (1 + |t|) ^ k) →
      ∀ X : ℝ, 0 < X →
        (Summable fun n : ℕ => a n * adjointSmallWeight X n) ∧
          |(∑' n : ℕ, a n * adjointSmallWeight X n) - ρ * X| ≤ K * C * X ^ σ := by
  let q (t : ℝ) : ℂ := Complex.Gamma ⟨σ + 1, t⟩ * (((1 + |t|) ^ k : ℝ) : ℂ)
  have hqnorm (t : ℝ) : ‖q t‖ = ‖Complex.Gamma ⟨σ + 1, t⟩‖ * (1 + |t|) ^ k := by
    dsimp only [q]
    rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
  have hq : Integrable q := by
    obtain ⟨G, hG, hΓ⟩ := gamma_strip_inverse_power (σ + 1) (σ + 1) (k + 2)
    have hcont : Continuous q := by
      dsimp only [q]
      apply Continuous.mul _ (by fun_prop)
      apply continuous_iff_continuousAt.mpr
      intro t
      have ht : ContinuousAt (fun x : ℝ => (⟨σ + 1, x⟩ : ℂ)) t := by
        simp only [Complex.mk_eq_add_mul_I]; fun_prop
      exact (gamma_analyticAt_pos (z := ⟨σ + 1, t⟩) (by change 0 < σ+1; linarith)).continuousAt.comp_of_eq ht rfl
    refine integrable_of_continuous_inv_sq_tail hcont (K := G * 2 ^ k) (by positivity) (fun t ht => ?_)
    have htpos := zero_lt_one.trans_le ht
    rw [hqnorm]
    calc
      _ ≤ (G / |t| ^ (k + 2)) * (2 * |t|) ^ k := by
        gcongr
        · exact hΓ ⟨σ + 1, t⟩ ⟨le_rfl,le_rfl⟩ ht
        · linarith
      _ = _ := by rw [mul_pow, pow_add]; field_simp [htpos.ne']
  let μ : ℝ := 1 / (2 * Real.pi)
  have hμ : 0 ≤ μ := by dsimp [μ]; positivity
  let K := μ * ∫ t : ℝ, ‖q t‖
  have hK : 0 ≤ K := mul_nonneg hμ (integral_nonneg fun _ => norm_nonneg _)
  refine ⟨K, hK, ?_⟩
  intro C hC a L J ρ hJ hJ₁ hreg ha hL hpoly hleft X hX
  obtain ⟨hsum, hright⟩ := smallContour_right_eq_sum a hX ha hL
  obtain ⟨hInt, hShift⟩ := smallContour_shift hσ hσ' hX hJ hJ₁ hreg hpoly
  let f (t : ℝ) : ℂ := smallContourIntegrand L X ⟨σ, t⟩
  have hμinv : μ * (2 * Real.pi) = 1 := by dsimp [μ]; field_simp [Real.pi_ne_zero]
  have heq := congrArg (fun z : ℂ => (μ : ℂ) * z) hShift
  change (μ : ℂ) * ((∫ t : ℝ, smallContourIntegrand L X ⟨5, t⟩) - ∫ t : ℝ, f t) = _ at heq
  rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, hμinv, Complex.ofReal_one, one_mul] at heq
  change _ = (μ : ℂ) * _ at hright
  rw [← hright] at heq
  have herr : (((∑' n : ℕ, a n * adjointSmallWeight X n) - ρ * X : ℝ) : ℂ) =
      (μ : ℂ) * ∫ t : ℝ, f t := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul]
    linear_combination heq
  have hbound (t : ℝ) : ‖f t‖ ≤ (C * X ^ σ) * ‖q t‖ := by
    have hg : ((⟨σ, t⟩ : ℂ) + 1) = ⟨σ + 1, t⟩ := by
      apply Complex.ext <;> simp
    dsimp only [f]
    rw [smallContourIntegrand, norm_mul, norm_mul, hg, Complex.norm_cpow_eq_rpow_re_of_pos hX, hqnorm]
    exact (mul_le_mul_of_nonneg_left (hleft t) (by positivity)).trans_eq (by ring)
  refine ⟨hsum, ?_⟩
  have hintegral : (∫ t : ℝ, ‖f t‖) ≤ (C * X ^ σ) * ∫ t : ℝ, ‖q t‖ := by
    rw [← integral_const_mul]
    exact integral_mono hInt.norm (hq.norm.const_mul _) hbound
  calc
    _ = ‖(((∑' n : ℕ, a n * adjointSmallWeight X n) - ρ * X : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
    _ = μ * ‖∫ t : ℝ, f t‖ := by rw [herr, norm_mul, Complex.norm_of_nonneg hμ]
    _ ≤ μ * ((C * X ^ σ) * ∫ t : ℝ, ‖q t‖) :=
      mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hintegral) hμ
    _ = _ := by dsimp only [K]; ring

/-- The original shift to the line of real part −1/2. -/
theorem adjoint_smoothed_error_linear (k : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (C : ℝ), 0 ≤ C → ∀ (a : ℕ → ℝ) (L J : ℂ → ℂ) (ρ : ℝ),
      AnalyticOnNhd ℂ J {z : ℂ | z.re ∈ Icc (-1 / 2 : ℝ) 5} → J 1 = (ρ : ℂ) →
      (∀ z : ℂ, z.re ∈ Icc (-1 / 2 : ℝ) 5 → z ≠ 1 → J z = (z - 1) * L z) →
      (Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ))) →
      (∀ t : ℝ, L ⟨5, t⟩ = ∑' n : ℕ, (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(⟨5, t⟩ : ℂ))) →
      (∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ z : ℂ,
        z.re ∈ Icc (-1 / 2 : ℝ) 5 → 1 ≤ |z.im| → ‖L z‖ ≤ D * |z.im| ^ N) →
      (∀ t : ℝ, ‖L ⟨-1 / 2, t⟩‖ ≤ C * (1 + |t|) ^ k) →
      ∀ X : ℝ, 0 < X →
        (Summable fun n : ℕ => a n * adjointSmallWeight X n) ∧
          |(∑' n : ℕ, a n * adjointSmallWeight X n) - ρ * X| ≤ K * C * X ^ (-1 / 2 : ℝ) :=
  adjoint_smoothed_error_linear_at (σ := -1/2) (by norm_num) (by norm_num) k

/-- With a common left-boundary estimate, the smoothed sum has an error bounded
by a common constant times `X^(-1/2)`. -/
theorem adjoint_small_smoothed_error (C : ℝ) (k : ℕ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (a : ℕ → ℝ) (L J : ℂ → ℂ) (ρ : ℝ),
      AnalyticOnNhd ℂ J {z : ℂ | z.re ∈ Icc (-1 / 2 : ℝ) 5} → J 1 = (ρ : ℂ) →
      (∀ z : ℂ, z.re ∈ Icc (-1 / 2 : ℝ) 5 → z ≠ 1 → J z = (z - 1) * L z) →
      (Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ))) →
      (∀ t : ℝ, L ⟨5, t⟩ = ∑' n : ℕ, (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(⟨5, t⟩ : ℂ))) →
      (∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ z : ℂ,
        z.re ∈ Icc (-1 / 2 : ℝ) 5 → 1 ≤ |z.im| → ‖L z‖ ≤ D * |z.im| ^ N) →
      (∀ t : ℝ, ‖L ⟨-1 / 2, t⟩‖ ≤ C * (1 + |t|) ^ k) →
      ∀ X : ℝ, 0 < X →
        (Summable fun n : ℕ => a n * adjointSmallWeight X n) ∧
          |(∑' n : ℕ, a n * adjointSmallWeight X n) - ρ * X| ≤ K * X ^ (-1 / 2 : ℝ) := by
  obtain ⟨K,hK,h⟩ := adjoint_smoothed_error_linear k
  exact ⟨K*C,mul_nonneg hK hC,h C hC⟩

end
end AbcLFunctions
