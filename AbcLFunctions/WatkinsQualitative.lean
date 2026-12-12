import AbcLFunctions.WatkinsContour
import AbcLFunctions.AdjointCriticalLine

/-! A conductor-polynomial critical-line estimate suffices for Watkins's logarithmic lower bound. -/

open MeasureTheory Set Filter
open scoped ComplexConjugate

namespace AbcLFunctions

noncomputable section

private theorem integrable_watkins_polynomial (k : ℕ) :
    Integrable fun t : ℝ => (1 + |t|) ^ k * Real.exp (-(Real.pi * |t|) / 2) := by
  let g : ℝ → ℝ := fun t => (1 + |t|) ^ k * Real.exp (-(Real.pi * |t|) / 2)
  let A : ℝ := Real.pi / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hlimit := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((k + 2 : ℕ) : ℝ) A hA
  have hev : ∀ᶠ x : ℝ in atTop, x ^ (k + 2 : ℕ) * Real.exp (-A * x) ≤ 1 := by
    simpa only [Real.rpow_natCast] using hlimit.eventually (Iio_mem_nhds zero_lt_one) |>.mono (fun x hx => hx.le)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  let B : ℝ := max 1 T
  have hB : 1 ≤ B := le_max_left _ _
  have hcont : Continuous g := by dsimp [g]; fun_prop
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -B) (b := B)).bddAbove_image hcont.continuousOn
  let K : ℝ := max 0 (max ((2 : ℝ) ^ k) (C * B ^ 2))
  have hK : 0 ≤ K := le_max_left ..
  have hcomplex : Integrable (fun t : ℝ => (g t : ℂ)) := by
    apply integrable_of_continuous_inv_sq_tail (Complex.continuous_ofReal.comp hcont) hK
    intro t ht
    have hg₀ : 0 ≤ g t := by dsimp [g]; positivity
    change ‖(g t : ℂ)‖ ≤ _
    rw [Complex.norm_of_nonneg hg₀]
    apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le ht) _)).2
    by_cases htB : B ≤ |t|
    · have h1 : (1 + |t|) ^ k ≤ (2 * |t|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
      have h2 := hT |t| ((le_max_right 1 T).trans htB)
      calc
        g t * |t| ^ 2 ≤ (2 * |t|) ^ k * Real.exp (-A * |t|) * |t| ^ 2 := by
          have harg : -A * |t| = -(Real.pi * |t|) / 2 := by dsimp [A]; ring
          simp only [g, harg]
          gcongr
        _ = 2 ^ k * (|t| ^ (k + 2 : ℕ) * Real.exp (-A * |t|)) := by rw [mul_pow, pow_add]; ring
        _ ≤ K := (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by simp [K])
    · have htB' : |t| ≤ B := le_of_not_ge htB
      have htmem := abs_le.mp htB'
      have hgt : g t ≤ C := hC ⟨t, htmem, rfl⟩
      have hC₀ := hg₀.trans hgt
      exact (mul_le_mul hgt (pow_le_pow_left₀ (abs_nonneg _) htB' _) (by positivity) hC₀).trans (by simp [K])
  simpa using hcomplex.re

/-- The shifted integral has a uniform bound from any conductor-polynomial
critical-line estimate. The Gamma factor absorbs the polynomial in height. -/
theorem watkins_error_of_polynomial_critical {k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {Q κ b X : ℝ}, 0 < Q → 0 < X → 99 / 100 ≤ b → b ≤ 1 →
    ∀ {L : ℂ → ℂ}, (∀ t : ℝ, ‖L ⟨1 / 2, t⟩‖ ≤ C * Q ^ κ * (1 + |t|) ^ k) →
      Integrable (fun t : ℝ => watkinsIntegrand L b X ⟨1 / 2, t⟩) →
      |(1 / (2 * Real.pi) : ℝ) * (∫ t : ℝ, watkinsIntegrand L b X ⟨1 / 2, t⟩).re| ≤
        K * Q ^ κ * X ^ (1 / 2 - b) := by
  let g : ℝ → ℝ := fun t => (1 + |t|) ^ k * Real.exp (-(Real.pi * |t|) / 2)
  let M : ℝ := (100 / 49 : ℝ) * Real.sqrt (2 * Real.pi)
  let S : ℝ := 1 / (2 * Real.pi)
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let K : ℝ := S * (M * C) * ∫ t : ℝ, g t
  refine ⟨K, by dsimp [K, M, g]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity), ?_⟩
  intro Q κ b X hQ hX hb hb' L hL hInt
  let R : ℝ := M * C * Q ^ κ * X ^ (1 / 2 - b)
  have hR : 0 ≤ R := by dsimp [R, M]; positivity
  have hmajor (t : ℝ) : ‖watkinsIntegrand L b X ⟨1 / 2, t⟩‖ ≤ R * g t := by
    have hz : ((⟨1 / 2, t⟩ : ℂ) - b) = ((1 / 2 - b : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      simp only [Complex.mk_eq_add_mul_I, Complex.ofReal_sub]
      norm_num
      ring
    have hg := norm_Gamma_shifted_exp_le hb hb' t
    rw [watkinsIntegrand, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
      Complex.sub_re, Complex.ofReal_re, hz]
    change ‖Complex.Gamma _‖ * X ^ (1 / 2 - b) * ‖L _‖ ≤ _
    calc
      _ ≤ ((100 / 49 : ℝ) * (Real.sqrt (2 * Real.pi) * Real.exp (-(Real.pi * |t|) / 2))) *
          X ^ (1 / 2 - b) * (C * Q ^ κ * (1 + |t|) ^ k) := by gcongr; exact hL t
      _ = _ := by dsimp [R, M, g]; ring
  have hI := (integrable_watkins_polynomial k).const_mul R
  rw [abs_mul, abs_of_nonneg hS]
  apply le_trans (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    (norm_integral_le_integral_norm _)) hS)
  have hbound := mul_le_mul_of_nonneg_left (integral_mono hInt.norm hI hmajor) hS
  refine hbound.trans_eq ?_
  rw [integral_const_mul]
  dsimp [K, R]
  ring

/-- Choose a conductor-power smoothing scale. The residue multiplier is
uniformly bounded and the conductor-polynomial error is at most one fourth. -/
theorem watkins_scale_of_polynomial_error {K κ : ℝ} (hK : 0 ≤ K) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 142 ≤ Q → ∃ X : ℝ, 4 ≤ X ∧
      X ^ (1 - watkinsPoint Q) ≤ C ∧ K * Q ^ κ * X ^ (1 / 2 - watkinsPoint Q) ≤ 1 / 4 := by
  let M := max 4 (4 * K)
  let A := 3 * (κ + 1)
  let C := Real.exp (A / 25 * (1 + Real.log M / Real.log 142))
  refine ⟨C, Real.exp_pos _, fun Q hQ => ?_⟩
  have hM : 4 ≤ M := le_max_left ..
  have hM₀ : 0 < M := by linarith
  have hQ₀ : 0 < Q := by linarith
  have hprod : 4 ≤ M * Q := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sub_nonneg.mpr hQ)]
  have hprod₁ : 1 ≤ M * Q := by linarith
  have hprod₀ : 0 < M * Q := mul_pos hM₀ hQ₀
  let X := (M * Q) ^ A
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hX : 4 ≤ X := hprod.trans (by
    rw [← Real.rpow_one (M * Q)]
    exact Real.rpow_le_rpow_of_exponent_le hprod₁ hA)
  have hX₀ : 0 < X := by linarith
  have hlog₀ : 0 < Real.log (142 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Real.log (142 : ℝ) ≤ Real.log Q := Real.log_le_log (by norm_num) hQ
  have hlogQ := hlog₀.trans_le hlog
  refine ⟨X, hX, ?_, ?_⟩
  · have hδ : 1 - watkinsPoint Q = 1 / (25 * Real.log Q) := by unfold watkinsPoint; ring
    have hratio : Real.log M / Real.log Q ≤ Real.log M / Real.log 142 :=
      div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hlog₀ hlog
    rw [hδ, Real.rpow_def_of_pos hX₀]
    apply Real.exp_le_exp.mpr
    have hlogX : Real.log X = A * (Real.log M + Real.log Q) := by
      dsimp [X]; rw [Real.log_rpow hprod₀, Real.log_mul hM₀.ne' hQ₀.ne']
    rw [hlogX]
    have he : A * (Real.log M + Real.log Q) * (1 / (25 * Real.log Q)) =
        A / 25 * (1 + Real.log M / Real.log Q) := by field_simp; ring
    rw [he]
    gcongr
  · have hb := watkinsPoint_lower hQ
    have hpow : A * (1 / 2 - watkinsPoint Q) ≤ -(κ + 1) := by
      have hh : A * (1 / 2 - watkinsPoint Q) ≤ A * (-(49 / 100)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      dsimp [A] at *
      linarith
    have hexp : X ^ (1 / 2 - watkinsPoint Q) ≤ (M * Q) ^ (-(κ + 1)) := by
      dsimp only [X]
      rw [← Real.rpow_mul hprod₀.le]
      exact Real.rpow_le_rpow_of_exponent_le hprod₁ hpow
    have hMpow : M ≤ M ^ (κ + 1) := by
      nth_rw 1 [← Real.rpow_one M]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hQpow : Q ^ κ ≤ Q ^ (κ + 1) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc
      _ ≤ K * Q ^ κ * (M * Q) ^ (-(κ + 1)) := by gcongr
      _ = K * Q ^ κ / (M ^ (κ + 1) * Q ^ (κ + 1)) := by
        rw [Real.rpow_neg hprod₀.le, Real.mul_rpow hM₀.le hQ₀.le, div_eq_mul_inv]
      _ ≤ 1 / 4 := by
        apply (div_le_iff₀ (by positivity)).2
        have hM' : K ≤ (1 / 4 : ℝ) * M ^ (κ + 1) := by
          have := le_max_right 4 (4 * K)
          linarith
        rw [← mul_assoc]
        gcongr

set_option maxHeartbeats 500000 in
/-- Watkins's logarithmic lower bound with a uniform unspecified constant. Only a
conductor-polynomial bound on the critical line is needed for this version. -/
theorem watkins_lower_of_polynomial_critical {C κ : ℝ} {k : ℕ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Q ρ B : ℝ}, 142 ≤ Q → 0 < ρ → 1 < B →
      ∀ (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → a 1 = 1 → ∀ (L J : ℂ → ℂ),
      AnalyticOnNhd ℂ J {z : ℂ | z.re ∈ Icc (1 / 2 : ℝ) B} → J 1 = ρ →
      (∀ z : ℂ, z.re ∈ Icc (1 / 2 : ℝ) B → z ≠ 1 → J z = (z - 1) * L z) →
      (Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-B)) →
      (∀ t : ℝ, L ⟨B, t⟩ = ∑' n : ℕ, (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(⟨B, t⟩ : ℂ))) →
      (∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ z : ℂ,
        z.re ∈ Icc (1 / 2 : ℝ) B → 1 ≤ |z.im| → ‖L z‖ ≤ D * |z.im| ^ N) →
      (∀ x ∈ Ico (watkinsPoint Q) 1, (L (x : ℂ)).re ≠ 0) →
      (∀ t : ℝ, ‖L ⟨1 / 2, t⟩‖ ≤ C * Q ^ κ * (1 + |t|) ^ k) → c / Real.log Q ≤ ρ := by
  obtain ⟨K, hK, herror⟩ := watkins_error_of_polynomial_critical (k := k) hC
  obtain ⟨M, hM, hscale⟩ := watkins_scale_of_polynomial_error hK hκ
  refine ⟨1 / (50 * M), by positivity, ?_⟩
  intro Q ρ B hQ hρ hB a ha₀ ha₁ L J hJ hJ₁ hreg ha hL hpoly hzero hcritical
  obtain ⟨X, hX, hXpow, hXerror⟩ := hscale Q hQ
  let b := watkinsPoint Q
  have hQ₀ : 0 < Q := by linarith
  have hX₀ : 0 < X := by linarith
  have hb₀ : 1 / 2 < b := (by norm_num : (1 / 2 : ℝ) < 99 / 100).trans_le (watkinsPoint_lower hQ)
  have hb₁ : b < 1 := watkinsPoint_lt_one hQ
  have hRight := watkins_right_line_eq_exponential_sum a ((by norm_num : (0 : ℝ) < 1 / 2).trans hb₀)
    (hb₁.trans hB) hX₀ ha hL
  have hShift := watkins_shift_exponential_contour (ρ := (ρ : ℂ)) hb₀ hb₁ hB (by linarith : 1 ≤ X)
    hJ hJ₁ hreg hpoly
  let S : ℝ := 1 / (2 * Real.pi)
  let F : ℝ → ℂ := fun t => watkinsIntegrand L b X ⟨1 / 2, t⟩
  let error := S * (∫ t : ℝ, F t).re
  let R : ℝ → ℝ := fun x => (J (x : ℂ)).re
  have hd : S * (2 * Real.pi) = 1 := by dsimp [S]; field_simp [Real.pi_ne_zero]
  have hshift := congrArg (fun z : ℂ => (S : ℂ) * z) hShift.2
  change (S : ℂ) * ((∫ t : ℝ, watkinsIntegrand L b X ⟨B, t⟩) - (∫ t : ℝ, F t)) = _ at hshift
  rw [mul_sub, ← mul_assoc, ← Complex.ofReal_mul, hd, Complex.ofReal_one, one_mul] at hshift
  rw [← hRight.2] at hshift
  have hreal := congrArg Complex.re hshift
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hreal
  have herror' : error ≤ 1 / 4 := (le_abs_self _).trans
    ((herror hQ₀ hX₀ (watkinsPoint_lower hQ) hb₁.le hcritical hShift.1).trans hXerror)
  have hre (x : ℝ) (hx : x ∈ Icc b 1) : (x : ℂ).re ∈ Icc (1 / 2 : ℝ) B :=
    ⟨hb₀.le.trans hx.1, hx.2.trans hB.le⟩
  have hRcont : ContinuousOn R (Icc b 1) := by
    intro x hx
    exact (Complex.continuous_re.continuousAt.comp_of_eq
      ((hJ (x : ℂ) (hre x hx)).continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt rfl)
      rfl).continuousWithinAt
  have hR (x : ℝ) (hx : x ∈ Ico b 1) : R x = (x - 1) * (L (x : ℂ)).re := by
    change (J (x : ℂ)).re = _
    rw [hreg _ (hre x ⟨hx.1, hx.2.le⟩) (fun h => hx.2.ne (by simpa using congrArg Complex.re h)), Complex.mul_re]
    simp
  have hR₁ : R 1 = ρ := by simp [R, hJ₁]
  have hsign := watkinsPoint_value_neg_of_zero_free hQ hRcont hR hzero (hR₁.symm ▸ hρ)
  have hone := hRight.1.le_tsum 1 (fun n _ => by positivity [ha₀ n])
  simp only [ha₁, Nat.cast_one, Real.one_rpow, mul_one, one_mul] at hone
  have hexp : 3 / 4 ≤ Real.exp (-1 / X) := by
    have hxle : 1 / X ≤ 1 / 4 := (div_le_iff₀ hX₀).2 (by linarith)
    have hh := Real.add_one_le_exp (-1 / X)
    rw [neg_div] at hh ⊢
    linarith
  have hmass : 1 / 2 ≤ ρ * (X ^ (1 - b) * Real.Gamma (1 - b)) := by
    change _ - error = (L (b : ℂ)).re + _ at hreal
    linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  have hG := watkinsPoint_gamma_bound hQ
  have hmass' := hmass.trans (show ρ * (X ^ (1 - b) * Real.Gamma (1 - b)) ≤ ρ * (M * (25 * Real.log Q)) by gcongr)
  apply (div_le_iff₀ hlog).2
  apply (div_le_iff₀ (show (0 : ℝ) < 50 * M by positivity)).2
  nlinarith only [hmass']

/-- The data from the actual symmetric-square Euler factors and functional equation
that enter the qualitative large-conductor argument. -/
structure AdjointLData (Q value : ℝ) where
  root : ℕ → List ℂ
  local_degree : ∀ p, p.Prime → (root p).length ≤ 3
  local_root_norm : ∀ p, p.Prime → ∀ r ∈ root p, ‖r‖ ≤ 1
  local_root_cases : ∀ p, p.Prime → root p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ root p = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ root p = [1, α ^ 2, β ^ 2]
  L : ℂ → ℂ
  entire : Differentiable ℂ L
  eulerProduct : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor root p s) (L s)
  functionalEquation : AdjointBoundaryFunctionalEquation Q L
  strip_exponential : ∀ B : ℝ, ∃ D T : ℝ, 0 ≤ D ∧ 0 ≤ T ∧ ∀ s : ℂ, s.re ∈ Icc (-1 / 2 : ℝ) B →
    1 ≤ |s.im| → ‖L s‖ ≤ D * Real.exp (T * |s.im|)
  centralValue : L 1 = (value : ℂ)

/-- The additional real zero-free interval used for large conductors. -/
structure AdjointAnalyticData (Q value : ℝ) extends AdjointLData Q value where
  real_zero_free : ∀ x ∈ Ico (watkinsPoint Q) 1, (riemannZeta (x : ℂ) * L (x : ℂ)).re ≠ 0

theorem AdjointLData.real_local_coefficient {Q value : ℝ} (D : AdjointLData Q value)
    (p : ℕ) (hp : p.Prime) (j : ℕ) : (PowerSeries.coeff j (zetaSymmetricSquareLocalSeries (D.root p))).im = 0 := by
  rcases D.local_root_cases p hp with he | ⟨a, ha, he⟩ | ⟨α, β, hab, hα, he⟩
  · rw [he, zetaSymmetricSquareLocalSeries_empty_coeff, Complex.one_im]
  · obtain ⟨c, _, hce⟩ := zetaSymmetricSquareLocalSeries_singleton_coeff a ha j
    rw [he, hce, Complex.ofReal_im]
  · rw [he, zetaSymmetricSquareLocalSeries_good_coeff α β hab hα, Complex.ofReal_im]

/-- From the normalized adjoint inputs, obtain one logarithmic lower bound
uniformly over the whole family. -/
theorem adjoint_log_lower_of_functionalEquation :
    ∃ c : ℝ, 0 < c ∧ ∀ {Q value : ℝ}, 142 ≤ Q → 0 < value →
      AdjointAnalyticData Q value → c / Real.log Q ≤ value := by
  obtain ⟨C, hC, k, hcritical⟩ := zeta_mul_adjoint_criticalLine_polynomial_of_functionalEquation
  obtain ⟨c, hc, hlower⟩ := watkins_lower_of_polynomial_critical (k := k) (κ := 1) hC zero_le_one
  refine ⟨c, hc, ?_⟩
  intro Q value hQ hv D
  let F : ℂ → ℂ := fun s => riemannZeta s * D.L s
  let J : ℂ → ℂ := fun s => riemannZeta₁ s * D.L s
  let a := zetaSymmetricSquareCoefficient D.root
  have hright (s : ℂ) (hs : s.re = 3 / 2) : ‖D.L s‖ ≤ ‖riemannZeta (3 / 2 : ℂ)‖ ^ (3 : ℕ) := by
    have hp : 1 < s.re := by rw [hs]; norm_num
    exact (adjoint_norm_le_of_eulerProduct D.root D.local_degree D.local_root_norm hp (D.eulerProduct s hp)).trans_eq
      (by rw [hs]; norm_num)
  obtain ⟨C₀, hC₀, k₀, hD⟩ := adjoint_criticalLine_polynomial_of_functionalEquation
  have hJ : Differentiable ℂ J := differentiable_riemannZeta₁.mul D.entire
  have hreg (s : ℂ) (hs : s ≠ 1) : J s = (s - 1) * F s := by
    dsimp [J, F]
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp [sub_ne_zero.mpr hs]
  have hJ₁ : J 1 = (value : ℂ) := by simp [J, D.centralValue]
  have hseries (t : ℝ) : F ⟨5, t⟩ = ∑' n : ℕ, (a (n + 1) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-((⟨5, t⟩ : ℂ))) := by
    exact zeta_mul_symmetricSquare_eq_series D.root D.local_degree D.local_root_norm D.real_local_coefficient
      (s := ⟨5, t⟩) le_rfl (D.eulerProduct _ (by norm_num))
  have hsum : Summable fun n : ℕ => |a (n + 1)| * ((n + 1 : ℕ) : ℝ) ^ (-(5 : ℝ)) :=
    (summable_nat_add_iff 1).mpr (summable_zetaSymmetricSquareCoefficient D.root D.local_degree D.local_root_norm le_rfl)
  have hpoly : ∃ A : ℝ, 0 ≤ A ∧ ∃ n : ℕ, ∀ s : ℂ,
      s.re ∈ Icc (1 / 2 : ℝ) 5 → 1 ≤ |s.im| → ‖F s‖ ≤ A * |s.im| ^ n := by
    have hQ₁ : 1 ≤ Q := by linarith
    let B := ‖riemannZeta (3 / 2 : ℂ)‖ ^ (3 : ℕ)
    let Z := ‖riemannZeta (5 : ℂ)‖ ^ (3 : ℕ)
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hleft (s : ℂ) (hs : s.re = 1 / 2) : ‖D.L s‖ ≤ C₀ * Q * (1 + |s.im|) ^ k₀ := by
      have he : (⟨1 / 2, s.im⟩ : ℂ) = s := Complex.ext hs.symm rfl
      rw [← he]
      exact hD hQ₁ D.L D.entire D.functionalEquation hright (D.strip_exponential (3 / 2)) s.im
    have hright₅ (s : ℂ) (hs : s.re = 5) : ‖D.L s‖ ≤ Z := by
      have hp : 1 < s.re := by rw [hs]; norm_num
      exact (adjoint_norm_le_of_eulerProduct D.root D.local_degree D.local_root_norm hp (D.eulerProduct s hp)).trans_eq
        (by rw [hs]; rfl)
    let M := C₀ * Q + Z
    have hM : 0 ≤ M := by dsimp [M]; positivity
    have hgrow (s : ℂ) (hs : s.re ∈ Icc (1 / 2 : ℝ) 5) : ‖D.L s‖ ≤ M * (26 : ℝ) ^ k₀ * (1 + |s.im|) ^ k₀ := by
      have hg := D.strip_exponential 5
      have hg' : ∃ A T : ℝ, 0 ≤ A ∧ 0 ≤ T ∧ ∀ s : ℂ,
          s.re ∈ Icc (1 / 2 : ℝ) 5 → 1 ≤ |s.im| → ‖D.L s‖ ≤ A * Real.exp (T * |s.im|) := by
        obtain ⟨A, T, hA, hT, h⟩ := hg
        exact ⟨A, T, hA, hT, fun s hs ht => h s ⟨(by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2).trans hs.1, hs.2⟩ ht⟩
      have hh := entire_strip_polynomial_bound D.entire (a := 1 / 2) (b := 5) (B := M) (by norm_num) hM k₀
        (fun z hz => (hleft z hz).trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity)))
        (fun z hz => (hright₅ z hz).trans ((by dsimp [M]; linarith [mul_nonneg hC₀ (zero_lt_one.trans_le hQ₁).le] : Z ≤ M).trans
          (le_mul_of_one_le_right hM (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))))) hg' s hs
      norm_num at hh
      exact hh
    obtain ⟨Z₀, hZ₀, hζ₀⟩ := norm_riemannZeta₁_le_right_halfplane (δ := 1 / 2) (by norm_num)
    refine ⟨49 * Z₀ * (M * 52 ^ k₀), by positivity, k₀ + 2, fun s hs ht => ?_⟩
    have hne : s ≠ 1 := fun h => by norm_num [h] at ht
    have hnorm : 1 + ‖s‖ ≤ 7 * |s.im| := by
      have h := Complex.norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith [hs.1])] at h
      linarith [hs.2]
    have hinv : ‖(s - 1)⁻¹‖ ≤ 1 := by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (ht.trans (by simpa using Complex.abs_im_le_norm (s - 1)))
    have hz : ‖riemannZeta s‖ ≤ 49 * Z₀ * |s.im| ^ (2 : ℕ) := by
      rw [riemannZeta_eq_inv_sub_mul hne, norm_mul]
      calc
        _ ≤ 1 * (Z₀ * (7 * |s.im|) ^ (2 : ℕ)) := by
          exact mul_le_mul hinv ((hζ₀ s hs.1).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnorm _) hZ₀)) (norm_nonneg _) zero_le_one
        _ = _ := by ring
    have hLbound : ‖D.L s‖ ≤ M * 52 ^ k₀ * |s.im| ^ k₀ := by
      calc
        _ ≤ M * 26 ^ k₀ * (1 + |s.im|) ^ k₀ := hgrow s hs
        _ ≤ M * 26 ^ k₀ * (2 * |s.im|) ^ k₀ := by gcongr; linarith
        _ = _ := by rw [mul_pow, show (52 : ℝ) = 26 * 2 by norm_num, mul_pow]; ring
    change ‖riemannZeta s * D.L s‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul hz hLbound (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  exact hlower (B := 5) hQ hv (by norm_num) a (zetaSymmetricSquareCoefficient_nonneg D.root D.local_root_cases)
    (zetaSymmetricSquareCoefficient_one D.root) F J (fun s _ => hJ.analyticAt s)
    hJ₁ (fun s _ hs => hreg s hs) hsum hseries hpoly D.real_zero_free
    (by
      have hp := hcritical (by linarith : 1 ≤ Q) D.L D.entire D.functionalEquation hright (D.strip_exponential (3 / 2))
      simpa only [F, Real.rpow_one] using hp)

/-- Construct the large-conductor inputs for the first-moment theorem from the
actual Euler root family, its continuation and the zero-free interval. -/
def SymmetricSquareLocalData.ofAdjointAnalyticData {ι : Type*} {N : ι → ℕ} {κ : ι → ℝ}
    (adjConductor : ι → ℕ) (adjValue : ι → ℝ)
    (D : ∀ E, AdjointAnalyticData (adjConductor E : ℝ) (adjValue E))
    (hN : ∀ E, adjConductor E ≤ N E ^ (2 : ℕ)) (hpos : ∀ E, 0 < adjValue E)
    (hresidue : ∀ E, κ E = adjValue E * ∏ p ∈ (2 * N E).primeFactors,
      (1 - (p : ℝ)⁻¹) * adjointInverseFactor p ((D E).root p)) : SymmetricSquareLocalData N κ where
  adjConductor := adjConductor
  adjValue := adjValue
  inverseRoots := fun E => (D E).root
  adjConductor_le := hN
  adjValue_pos := hpos
  watkinsBound := by
    obtain ⟨c, hc, h⟩ := adjoint_log_lower_of_functionalEquation
    exact ⟨c, hc, fun E hE => h (by exact_mod_cast hE) (hpos E) (D E)⟩
  local_degree := fun E p hp => (D E).local_degree p (Nat.prime_of_mem_primeFactors hp)
  local_unit := fun E p hp => (D E).local_root_norm p (Nat.prime_of_mem_primeFactors hp)
  residue_eq := hresidue

end

end AbcLFunctions
