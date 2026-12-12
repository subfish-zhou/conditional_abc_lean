import AbcLFunctions.ContourShift
import AbcLFunctions.WatkinsCalculation
import AbcLFunctions.WatkinsMellin

/-! The two residues that occur when shifting Watkins's exponential smoothing contour. -/

open MeasureTheory Set
open scoped ComplexConjugate

namespace AbcLFunctions

noncomputable section

private theorem two_pole_decomposition (H : ℂ → ℂ) {u v z : ℂ}
    (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    H z / ((z - u) * (z - v)) = dslope (dslope H u) v z +
      (H u / (u - v)) / (z - u) + (H v / (v - u)) / (z - v) := by
  rw [dslope_of_ne (dslope H u) hzv, slope_def_field, dslope_of_ne H hzu, dslope_of_ne H huv.symm]
  simp only [slope_def_field]
  have h₁ : u - v ≠ 0 := sub_ne_zero.mpr huv
  have h₂ : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  field_simp [h₁, h₂, sub_ne_zero.mpr hzu, sub_ne_zero.mpr hzv]
  ring

/-- Shift a vertical line across two simple real poles. The pole-cleared function
is analytic on the strip and determines both residues. -/
theorem contourShift_two_real_poles {F H : ℂ → ℂ} {a u v b : ℝ}
    (hau : a < u) (huv : u < v) (hvb : v < b)
    (hH : AnalyticOnNhd ℂ H {z : ℂ | z.re ∈ Icc a b})
    (hF : ∀ z : ℂ, z.re ∈ Icc a b → z ≠ (u : ℂ) → z ≠ (v : ℂ) →
      F z = H z / ((z - (u : ℂ)) * (z - (v : ℂ))))
    (hline : ∀ x ∈ Icc a b, x ≠ u → x ≠ v → Integrable fun t : ℝ => F ⟨x, t⟩)
    (hdecay : ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc a b → T ≤ |y| →
      ‖F ⟨x, y⟩‖ ≤ ε) :
    (∫ t : ℝ, F ⟨b, t⟩) - (∫ t : ℝ, F ⟨a, t⟩) = ((2 * Real.pi : ℝ) : ℂ) *
      (H u / ((u : ℂ) - (v : ℂ)) + H v / ((v : ℂ) - (u : ℂ))) := by
  let m := (u + v) / 2
  have hum : u < m := by dsimp [m]; linarith
  have hmv : m < v := by dsimp [m]; linarith
  let R₀ := H u / ((u : ℂ) - (v : ℂ))
  let R₁ := H v / ((v : ℂ) - (u : ℂ))
  let G := dslope (dslope H (u : ℂ)) (v : ℂ)
  let G₀ : ℂ → ℂ := fun z => G z + R₁ / (z - (v : ℂ))
  let G₁ : ℂ → ℂ := fun z => G z + R₀ / (z - (u : ℂ))
  have hG : AnalyticOnNhd ℂ G {z : ℂ | z.re ∈ Icc a b} := (hH.dslope _).dslope _
  have hsub₀ (x : ℝ) (hx : x ∈ Icc a m) : x ∈ Icc a b :=
    ⟨hx.1, hx.2.trans (hmv.trans hvb).le⟩
  have hsub₁ (x : ℝ) (hx : x ∈ Icc m b) : x ∈ Icc a b :=
    ⟨(hau.trans hum).le.trans hx.1, hx.2⟩
  have hnear₀ (z : ℂ) (hz : z.re ∈ Icc a m) : z ≠ (v : ℂ) := by
    intro h
    exact (hz.2.trans_lt hmv).ne (by simpa using congrArg Complex.re h)
  have hnear₁ (z : ℂ) (hz : z.re ∈ Icc m b) : z ≠ (u : ℂ) := by
    intro h
    exact (hum.trans_le hz.1).ne' (by simpa using congrArg Complex.re h)
  have hG₀ : DifferentiableOn ℂ G₀ {z : ℂ | z.re ∈ Icc a m} := by
    intro z hz
    exact ((hG z (hsub₀ _ hz)).differentiableAt.add ((differentiableAt_const _).div
      (differentiableAt_id.sub_const _) (sub_ne_zero.mpr (hnear₀ z hz)))).differentiableWithinAt
  have hG₁ : DifferentiableOn ℂ G₁ {z : ℂ | z.re ∈ Icc m b} := by
    intro z hz
    exact ((hG z (hsub₁ _ hz)).differentiableAt.add ((differentiableAt_const _).div
      (differentiableAt_id.sub_const _) (sub_ne_zero.mpr (hnear₁ z hz)))).differentiableWithinAt
  have hE (z : ℂ) (hz : z.re ∈ Icc a b) (hzu : z ≠ (u : ℂ)) (hzv : z ≠ (v : ℂ)) :
      F z = G z + R₀ / (z - (u : ℂ)) + R₁ / (z - (v : ℂ)) := by
    rw [hF z hz hzu hzv]
    exact two_pole_decomposition H (fun h => huv.ne (Complex.ofReal_injective h)) hzu hzv
  have h₀ : ∀ z : ℂ, z.re ∈ Icc a m → z ≠ (u : ℂ) → F z = G₀ z + R₀ / (z - (u : ℂ)) := by
    intro z hz hzu
    rw [hE z (hsub₀ _ hz) hzu (hnear₀ z hz)]
    dsimp [G₀]
    ring
  have h₁ : ∀ z : ℂ, z.re ∈ Icc m b → z ≠ (v : ℂ) → F z = G₁ z + R₁ / (z - (v : ℂ)) := by
    intro z hz hzv
    exact hE z (hsub₁ _ hz) (hnear₁ z hz) hzv
  have haL := hline a ⟨le_rfl, (hau.trans (huv.trans hvb)).le⟩ hau.ne (hau.trans huv).ne
  have hmL := hline m ⟨(hau.trans hum).le, (hmv.trans hvb).le⟩ hum.ne' hmv.ne
  have hbL := hline b ⟨(hau.trans (huv.trans hvb)).le, le_rfl⟩ (huv.trans hvb).ne' hvb.ne'
  have hd₀ (ε : ℝ) (hε : 0 < ε) : ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc a m → T ≤ |y| → ‖F ⟨x, y⟩‖ ≤ ε := by
    obtain ⟨T, hT⟩ := hdecay ε hε
    exact ⟨T, fun x y hx hy => hT x y (hsub₀ x hx) hy⟩
  have hd₁ (ε : ℝ) (hε : 0 < ε) : ∃ T : ℝ, ∀ x y : ℝ, x ∈ Icc m b → T ≤ |y| → ‖F ⟨x, y⟩‖ ≤ ε := by
    obtain ⟨T, hT⟩ := hdecay ε hε
    exact ⟨T, fun x y hx hy => hT x y (hsub₁ x hx) hy⟩
  have hs₀ := contourShift_one_real_pole hau hum hG₀ h₀ haL hmL hd₀
  have hs₁ := contourShift_one_real_pole hmv hvb hG₁ h₁ hmL hbL hd₁
  change _ = ((2 * Real.pi : ℝ) : ℂ) * (R₀ + R₁)
  rw [mul_add]
  linear_combination hs₀ + hs₁

/-- The integrand for exponential smoothing, expressed on the line of the argument of `L`. -/
def watkinsIntegrand (L : ℂ → ℂ) (b X : ℝ) (z : ℂ) : ℂ :=
  Complex.Gamma (z - b) * (X : ℂ) ^ (z - b) * L z

/-- Watkins's shift from an absolute convergence line to the critical line,
including the poles from `L` at `1` and from the Gamma factor at `b`. -/
theorem watkins_shift_exponential_contour {L J : ℂ → ℂ} {b B X : ℝ} {ρ : ℂ}
    (hb₀ : 1 / 2 < b) (hb₁ : b < 1) (hB : 1 < B) (hX : 1 ≤ X)
    (hJ : AnalyticOnNhd ℂ J {z : ℂ | z.re ∈ Icc (1 / 2 : ℝ) B}) (hJ₁ : J 1 = ρ)
    (hreg : ∀ z : ℂ, z.re ∈ Icc (1 / 2 : ℝ) B → z ≠ 1 → J z = (z - 1) * L z)
    (hpoly : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ z : ℂ,
      z.re ∈ Icc (1 / 2 : ℝ) B → 1 ≤ |z.im| → ‖L z‖ ≤ C * |z.im| ^ N) :
    Integrable (fun t : ℝ => watkinsIntegrand L b X ⟨1 / 2, t⟩) ∧
      (∫ t : ℝ, watkinsIntegrand L b X ⟨B, t⟩) - (∫ t : ℝ, watkinsIntegrand L b X ⟨1 / 2, t⟩) =
      ((2 * Real.pi : ℝ) : ℂ) * (L b + ρ * (X ^ (1 - b) * Real.Gamma (1 - b) : ℝ)) := by
  let U : Set ℂ := {z : ℂ | z.re ∈ Icc (1 / 2 : ℝ) B}
  let F := watkinsIntegrand L b X
  let H : ℂ → ℂ := fun z => Complex.Gamma (z - b + 1) * (X : ℂ) ^ (z - b) * J z
  have hX₀ : 0 < X := zero_lt_one.trans_le hX
  have hXc : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX₀.ne'
  have hV : Differentiable ℂ (fun z : ℂ => (X : ℂ) ^ (z - b)) :=
    (differentiable_id.sub_const _).const_cpow (Or.inl hXc)
  have hGΓ : AnalyticOnNhd ℂ Complex.Gamma {z | 0 < z.re} := by
    apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro z hz
    apply (Complex.differentiableAt_Gamma z (fun n he => ?_)).differentiableWithinAt
    have hre := congrArg Complex.re he
    norm_num at hre
    have hp : 0 < z.re := hz
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hH : AnalyticOnNhd ℂ H U := by
    intro z hz
    have hp : 0 < (z - b + 1).re := by
      norm_num [Complex.add_re, Complex.sub_re]
      linarith [hz.1]
    have ha : AnalyticAt ℂ (fun z : ℂ => z - b + 1) z := by fun_prop
    exact (((hGΓ _ hp).comp ha).mul (hV.analyticAt z)).mul (hJ z hz)
  have hF (z : ℂ) (hz : z ∈ U) (hz₀ : z ≠ (b : ℂ)) (hz₁ : z ≠ 1) :
      F z = H z / ((z - b) * (z - 1)) := by
    dsimp [F, watkinsIntegrand, H]
    rw [Complex.Gamma_add_one _ (sub_ne_zero.mpr hz₀), hreg z hz hz₁]
    field_simp [sub_ne_zero.mpr hz₀, sub_ne_zero.mpr hz₁]
  obtain ⟨C, hC, N, hN⟩ := hpoly
  obtain ⟨K, hK, hΓ⟩ := gamma_strip_inverse_power (1 / 2 - b) (B - b) (N + 2)
  let D := K * (X ^ (B - b) * C)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have htail (z : ℂ) (hz : z ∈ U) (ht : 1 ≤ |z.im|) : ‖F z‖ ≤ D / |z.im| ^ (2 : ℕ) := by
    have ht₀ := zero_lt_one.trans_le ht
    have hz' : (z - (b : ℂ)).re ∈ Icc (1 / 2 - b) (B - b) := by
      simp only [Complex.sub_re, Complex.ofReal_re, mem_Icc]
      constructor <;> linarith [hz.1, hz.2]
    have hΓz := hΓ (z - b) hz' (by simpa using ht)
    have hXz : ‖(X : ℂ) ^ (z - b)‖ ≤ X ^ (B - b) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hX₀]
      exact Real.rpow_le_rpow_of_exponent_le hX hz'.2
    have hLz := hN z hz ht
    dsimp only [F, watkinsIntegrand]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (K / |z.im| ^ (N + 2)) * X ^ (B - b) * (C * |z.im| ^ N) := by
        have hΓz' : ‖Complex.Gamma (z - b)‖ ≤ K / |z.im| ^ (N + 2) := by simpa using hΓz
        gcongr
      _ = D / |z.im| ^ (2 : ℕ) := by
        dsimp [D]
        rw [pow_add]
        field_simp [ht₀.ne']
  have hline (x : ℝ) (hx : x ∈ Icc (1 / 2 : ℝ) B) (hxb : x ≠ b) (hx₁ : x ≠ 1) :
      Integrable (fun t : ℝ => F ⟨x, t⟩) := by
    have hxb' (t : ℝ) : (⟨x, t⟩ : ℂ) ≠ (b : ℂ) := fun h => hxb (congrArg Complex.re h)
    have hx₁' (t : ℝ) : (⟨x, t⟩ : ℂ) ≠ (1 : ℂ) := fun h => hx₁ (congrArg Complex.re h)
    have heq : (fun t : ℝ => F ⟨x, t⟩) = fun t : ℝ =>
        H ⟨x, t⟩ / (((⟨x, t⟩ : ℂ) - b) * ((⟨x, t⟩ : ℂ) - 1)) :=
      funext fun t => hF _ hx (hxb' t) (hx₁' t)
    have hm : Continuous (fun t : ℝ => (⟨x, t⟩ : ℂ)) := by
      simp only [Complex.mk_eq_add_mul_I]; fun_prop
    have hcont : Continuous (fun t : ℝ => F ⟨x, t⟩) := by
      rw [heq]
      apply continuous_iff_continuousAt.mpr
      intro t
      exact ((hH ⟨x, t⟩ hx).continuousAt.comp_of_eq hm.continuousAt rfl).div
        ((hm.continuousAt.sub continuousAt_const).mul (hm.continuousAt.sub continuousAt_const))
        (mul_ne_zero (sub_ne_zero.mpr (hxb' t)) (sub_ne_zero.mpr (hx₁' t)))
    exact integrable_of_continuous_inv_sq_tail hcont hD (fun t ht => htail ⟨x, t⟩ hx ht)
  have hshift := contourShift_two_real_poles hb₀ hb₁ hB hH hF hline (strip_decay_of_inv_sq_tail htail)
  have hAtB : H b / ((b : ℂ) - 1) = L b := by
    have he := hreg (b : ℂ) (by
      simpa only [Complex.ofReal_re] using ⟨hb₀.le, (hb₁.trans hB).le⟩)
      (fun h => hb₁.ne (by simpa using congrArg Complex.re h))
    dsimp only [H]
    rw [sub_self, zero_add, Complex.Gamma_one, Complex.cpow_zero, mul_one, one_mul, he]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (fun h => hb₁.ne (by simpa using congrArg Complex.re h)))
  have hAtOne : H 1 / (1 - (b : ℂ)) = ρ * (X ^ (1 - b) * Real.Gamma (1 - b) : ℝ) := by
    have hb : 0 < 1 - b := by linarith
    have hne : 1 - (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    dsimp only [H]
    rw [hJ₁, Complex.Gamma_add_one _ hne, Complex.ofReal_mul,
      ← Complex.Gamma_ofReal, Complex.ofReal_cpow hX₀.le, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hne]
  change _ = _ at hshift
  rw [Complex.ofReal_one, hAtB, hAtOne] at hshift
  exact ⟨hline (1 / 2) ⟨le_rfl, (hb₀.trans (hb₁.trans hB)).le⟩ hb₀.ne (by norm_num), hshift⟩

set_option maxHeartbeats 1500000 in
/-- Evaluate the starting line of Watkins's contour from the absolutely
convergent Dirichlet series of the zeta-times-symmetric-square function. -/
theorem watkins_right_line_eq_exponential_sum (a : ℕ → ℝ) {L : ℂ → ℂ} {b B X : ℝ}
    (hb : 0 < b) (hB : b < B) (hX : 0 < X)
    (ha : Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-B))
    (hL : ∀ t : ℝ, L ⟨B, t⟩ = ∑' n : ℕ,
      (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(⟨B, t⟩ : ℂ))) :
    (Summable fun n : ℕ => a n * (n : ℝ) ^ (-b) * Real.exp (-(n : ℝ) / X)) ∧
      Complex.ofReal (∑' n : ℕ, a n * (n : ℝ) ^ (-b) * Real.exp (-(n : ℝ) / X)) =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, watkinsIntegrand L b X ⟨B, t⟩ := by
  let n : ℕ → ℝ := fun i => (i + 1 : ℕ)
  let g : ℕ → ℂ := fun i => (a (i + 1) * (n i) ^ (-b) : ℝ)
  let W : ℕ → ℝ := fun i => a i * (i : ℝ) ^ (-b) * Real.exp (-(i : ℝ) / X)
  have hn (i : ℕ) : 0 < n i := by dsimp [n]; positivity
  have hg : Summable fun i => ‖g i‖ * (n i) ^ (-(B - b)) := by
    apply ha.congr
    intro i
    change |a (i + 1)| * (n i) ^ (-B) = ‖((a (i + 1) * (n i) ^ (-b) : ℝ) : ℂ)‖ * _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hn i).le _), mul_assoc,
      ← Real.rpow_add (hn i), show -b + -(B - b) = -B by ring]
  obtain ⟨habs, heq⟩ := expSmoothedDirichlet_mellin g n hn (sub_pos.mpr hB) hX hg
  have hterm (i : ℕ) : g i * (Real.exp (-(n i / X)) : ℂ) = (W (i + 1) : ℂ) := by
    simp only [g, W, n, Complex.ofReal_mul, neg_div]
  simp_rw [hterm] at habs heq
  have hsum : Summable W := (summable_nat_add_iff 1).mp
    (Complex.summable_ofReal.mp habs.of_norm)
  refine ⟨hsum, ?_⟩
  have hW₀ : W 0 = 0 := by simp [W, Real.zero_rpow (neg_ne_zero.mpr hb.ne')]
  change (↑(∑' n, W n) : ℂ) = _
  rw [hsum.tsum_eq_zero_add, hW₀, zero_add, Complex.ofReal_tsum, heq, Complex.real_smul]
  apply congrArg (fun z : ℂ => ((1 / (2 * Real.pi) : ℝ) : ℂ) * z)
  apply integral_congr_ae
  filter_upwards [] with t
  have hz : ((B - b : ℝ) : ℂ) + (t : ℂ) * Complex.I = (⟨B, t⟩ : ℂ) - b := by
    simp only [Complex.ofReal_sub, Complex.mk_eq_add_mul_I]
    ring
  rw [hz, watkinsIntegrand, hL t]
  apply congrArg (fun z : ℂ => Complex.Gamma ((⟨B, t⟩ : ℂ) - b) * (X : ℂ) ^ ((⟨B, t⟩ : ℂ) - b) * z)
  apply tsum_congr
  intro i
  have hp : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := hn i
  simp only [g, n, Complex.ofReal_mul, Complex.ofReal_cpow hp.le, Complex.ofReal_natCast, Complex.ofReal_neg]
  rw [mul_assoc, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
    show -(b : ℂ) + -((⟨B, t⟩ : ℂ) - b) = -(⟨B, t⟩ : ℂ) by ring]

set_option maxHeartbeats 1000000 in
/-- Construct Watkins's smoothing data using the ordinary analytic information about
the meromorphic Dirichlet series. The smoothing identity, its summability, and its
contour error representation are consequences of Mellin inversion and contour shift. -/
def WatkinsSmoothingData.ofDirichletSeries {Q ρ B : ℝ} (hQ : 142 ≤ Q) (hB : 1 < B)
    (a : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a n) (ha₁ : a 1 = 1) (L J : ℂ → ℂ)
    (hJ : AnalyticOnNhd ℂ J {z : ℂ | z.re ∈ Icc (1 / 2 : ℝ) B}) (hJ₁ : J 1 = ρ)
    (hreg : ∀ z : ℂ, z.re ∈ Icc (1 / 2 : ℝ) B → z ≠ 1 → J z = (z - 1) * L z)
    (ha : Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-B))
    (hL : ∀ t : ℝ, L ⟨B, t⟩ = ∑' n : ℕ,
      (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(⟨B, t⟩ : ℂ)))
    (hpoly : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ z : ℂ,
      z.re ∈ Icc (1 / 2 : ℝ) B → 1 ≤ |z.im| → ‖L z‖ ≤ C * |z.im| ^ N)
    (hSym : ∀ z : ℂ, conj (L (conj z)) = L z)
    (hZero : ∀ x ∈ Set.Ico (watkinsPoint Q) 1, L (x : ℂ) ≠ 0)
    (hcritical : ∀ (t : ℝ), 0 ≤ t →
      ‖L (1 / 2 + (t : ℂ) * Complex.I)‖ ≤ ‖riemannZeta (3 / 2 : ℂ)‖ ^ 4 / (4 * Real.pi ^ 2) *
        Real.sqrt Q * ((25 / 4 + t ^ 2) ^ (3 / 4 : ℝ) * Real.sqrt (9 / 4 + t ^ 2))) :
    WatkinsSmoothingData Q ρ := by
  let b := watkinsPoint Q
  let X := watkinsScale Q
  have hb₀ : 1 / 2 < b := (by norm_num : (1 / 2 : ℝ) < 99 / 100).trans_le (watkinsPoint_lower hQ)
  have hb₁ : b < 1 := watkinsPoint_lt_one hQ
  have hX : 1 ≤ X := (by norm_num : (1 : ℝ) ≤ 4000000).trans (watkinsScale_lower hQ)
  have hX₀ := zero_lt_one.trans_le hX
  have hRight := watkins_right_line_eq_exponential_sum a ((by norm_num : (0 : ℝ) < 1 / 2).trans hb₀)
    (hb₁.trans hB) hX₀ ha hL
  have hShift := watkins_shift_exponential_contour (L := L) (J := J)
    (ρ := (ρ : ℂ)) hb₀ hb₁ hB hX hJ hJ₁ hreg hpoly
  let S : ℝ := 1 / (2 * Real.pi)
  let F : ℝ → ℂ := fun t => watkinsIntegrand L b X ⟨1 / 2, t⟩
  let error := S * (∫ t : ℝ, F t).re
  let R : ℝ → ℝ := fun x => (J (x : ℂ)).re
  have hd : S * (2 * Real.pi) = 1 := by dsimp [S]; field_simp [Real.pi_ne_zero]
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hshift := congrArg (fun z : ℂ => (S : ℂ) * z) hShift.2
  change (S : ℂ) * ((∫ t : ℝ, watkinsIntegrand L b X ⟨B, t⟩) - (∫ t : ℝ, F t)) = _ at hshift
  rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, hd, Complex.ofReal_one, one_mul] at hshift
  rw [← hRight.2] at hshift
  have hreal := congrArg Complex.re hshift
  have hre (x : ℝ) (hx : x ∈ Icc b 1) : (x : ℂ).re ∈ Icc (1 / 2 : ℝ) B :=
    ⟨hb₀.le.trans hx.1, hx.2.trans hB.le⟩
  refine {
    coefficient := a
    coefficient_nonneg := ha₀
    coefficient_one := ha₁
    value := L
    regularized := R
    regularized_continuous := ?_
    regularization_eq := ?_
    real_axis_real := ?_
    real_zero_free := hZero
    regularized_one := ?_
    contourError := error
    smoothed_summable := hRight.1
    smoothed_contour_identity := ?_
    critical_line_continuous := ?_
    critical_line_bound := hcritical
    contour_error_le_integral := ?_ }
  · intro x hx
    exact (Complex.continuous_re.continuousAt.comp_of_eq
      ((hJ (x : ℂ) (hre x hx)).continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt rfl)
      rfl).continuousWithinAt
  · intro x hx
    change (J (x : ℂ)).re = _
    rw [hreg _ (hre x ⟨hx.1, hx.2.le⟩) (fun h => hx.2.ne (by simpa using congrArg Complex.re h)),
      Complex.mul_re]
    simp
  · intro x _
    exact Complex.conj_eq_iff_im.mp (by simpa only [Complex.conj_ofReal] using hSym (x : ℂ))
  · simp [R, hJ₁]
  · simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hreal
    change _ = _ + _ + S * (∫ t : ℝ, F t).re
    linear_combination hreal
  · have hz (t : ℝ) : (⟨1 / 2, t⟩ : ℂ) ≠ (1 : ℂ) := fun h => by
      have h' := congrArg Complex.re h
      norm_num at h'
    have heq (t : ℝ) : L ⟨1 / 2, t⟩ = J ⟨1 / 2, t⟩ / ((⟨1 / 2, t⟩ : ℂ) - 1) := by
      rw [hreg _ ⟨le_rfl, (hb₀.trans (hb₁.trans hB)).le⟩ (hz t),
        mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hz t))]
    have hzmk (t : ℝ) : (1 / 2 : ℂ) + (t : ℂ) * Complex.I = (⟨1 / 2, t⟩ : ℂ) := by
      rw [Complex.mk_eq_add_mul_I]
      norm_num
    simp_rw [hzmk, heq]
    apply continuous_iff_continuousAt.mpr
    intro t
    have hmk : ContinuousAt (fun t : ℝ => (⟨1 / 2, t⟩ : ℂ)) t := by
      simp only [Complex.mk_eq_add_mul_I]; fun_prop
    have han := hJ ⟨1 / 2, t⟩ ⟨le_rfl, (hb₀.trans (hb₁.trans hB)).le⟩
    exact (han.continuousAt.comp_of_eq hmk rfl).div (hmk.sub continuousAt_const)
      (sub_ne_zero.mpr (hz t))
  · have hnorm (t : ℝ) : ‖F t‖ =
        ‖Complex.Gamma (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ *
          X ^ (1 / 2 - b) * ‖L (1 / 2 + (t : ℂ) * Complex.I)‖ := by
      have hz : ((⟨1 / 2, t⟩ : ℂ) - b) = ((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
        simp only [Complex.mk_eq_add_mul_I, Complex.ofReal_sub]
        norm_num
        ring
      dsimp [F, watkinsIntegrand]
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX₀, Complex.sub_re,
        Complex.ofReal_re, hz, Complex.mk_eq_add_mul_I]
      norm_num
    have heven (t : ℝ) : ‖F (-t)‖ = ‖F t‖ := by
      have hΓ : (((1 / 2 - b : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) =
          conj (((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
        simp
        exact (map_ofNat (starRingEnd ℂ) 2).symm
      have hzc : (1 / 2 + ((-t : ℝ) : ℂ) * Complex.I) = conj (1 / 2 + (t : ℂ) * Complex.I) := by
        simp
        exact (map_ofNat (starRingEnd ℂ) 2).symm
      have hLn : ‖L (1 / 2 + ((-t : ℝ) : ℂ) * Complex.I)‖ = ‖L (1 / 2 + (t : ℂ) * Complex.I)‖ := by
        rw [hzc, ← Complex.norm_conj, hSym]
      rw [hnorm, hnorm, hΓ, Complex.Gamma_conj, Complex.norm_conj, hLn]
    have hInt : (∫ t : ℝ, ‖F t‖) = 2 * ∫ t : ℝ in Ioi 0, ‖F t‖ := by
      have hInt' := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hShift.1.norm
      rw [compl_Ioi] at hInt'
      change (∫ t : ℝ in Ioi 0, ‖F t‖) + (∫ t : ℝ in Iic 0, ‖F t‖) = ∫ t : ℝ, ‖F t‖ at hInt'
      have hneg : (∫ t : ℝ in Iic 0, ‖F t‖) = ∫ t : ℝ in Ioi 0, ‖F t‖ := by
        simpa only [neg_zero, heven] using (integral_comp_neg_Ioi 0 (fun t : ℝ => ‖F t‖)).symm
      rw [hneg] at hInt'
      linarith
    have hnormerror : |error| ≤ S * ∫ t : ℝ, ‖F t‖ := by
      rw [show error = S * (∫ t : ℝ, F t).re from rfl, abs_mul, abs_of_nonneg hS]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)) hS
    have hS₂ : S * 2 = 1 / Real.pi := by dsimp [S]; field_simp [Real.pi_ne_zero]
    rw [hInt, ← mul_assoc, hS₂] at hnormerror
    simpa only [hnorm] using hnormerror

end

end AbcLFunctions
