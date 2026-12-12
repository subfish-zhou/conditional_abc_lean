import AbcLFunctions.GammaRatio
import AbcLFunctions.WatkinsCalculation
import Mathlib.Analysis.Complex.PhragmenLindelof

open Complex Filter Set Asymptotics
open scoped Topology

namespace AbcLFunctions

private theorem norm_inv_gamma_on_half_le_exp (t : ℝ) :
    ‖(Gamma ((1 / 2 : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ Real.exp (Real.pi * |t|) := by
  have hp : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hcosh : Real.cosh (Real.pi * t) ≤ Real.exp (Real.pi * |t|) := by
    have h₁ : Real.exp (Real.pi * t) ≤ Real.exp (Real.pi * |t|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) Real.pi_pos.le)
    have h₂ : Real.exp (-(Real.pi * t)) ≤ Real.exp (Real.pi * |t|) := by
      rw [← mul_neg]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs _) Real.pi_pos.le)
    rw [Real.cosh_eq]
    linarith
  apply le_of_pow_le_pow_left₀ two_ne_zero (by positivity)
  rw [norm_inv, inv_pow, norm_Gamma_half_add_mul_I_sq, inv_div]
  have hhalf : 1 ≤ Real.exp (Real.pi * |t|) := Real.one_le_exp (by positivity)
  calc
    _ ≤ Real.cosh (Real.pi * t) := div_le_self (Real.cosh_pos _).le hp
    _ ≤ Real.exp (Real.pi * |t|) := hcosh
    _ ≤ _ := by rw [pow_two]; exact le_mul_of_one_le_right (by positivity) hhalf

/-- A fixed closed vertical strip admits an exponential bound for the
reciprocal of the completed weight-two Archimedean factor. -/
theorem norm_two_div_gammaComplex_le_exp_strip {A : ℝ} (hA : 0 ≤ A) :
    ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ z : ℂ, |z.re| ≤ A →
      ‖(2 : ℂ) / Gammaℂ z‖ ≤ C * Real.exp (H * |z.im|) := by
  obtain ⟨C, hC, k, hratio⟩ := gamma_ratio_bound_on_equal_height
    (A := 1 / 2) (B := A) (show (0 : ℝ) < 1 / 2 by norm_num)
  let P := (2 * Real.pi) ^ A
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨P * C * (1 + A) ^ k, k + Real.pi, by positivity, by positivity, fun z hz => ?_⟩
  let u : ℂ := 1 / 2 + (z.im : ℂ) * I
  have hu : u.re = 1 / 2 := by simp [u]
  have him : u.im = z.im := by simp [u]
  have hu₀ : Gamma u ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [hu]; norm_num)
  have hRatio := hratio u z hu.ge hu.le hz him
  have hidentity : (Gamma z)⁻¹ = (Gamma u / Gamma z) * (Gamma u)⁻¹ := by
    rw [div_eq_mul_inv, mul_comm (Gamma u), mul_assoc, mul_inv_cancel₀ hu₀, mul_one]
  have hInv : ‖(Gamma z)⁻¹‖ ≤ (C * (1 + ‖z‖) ^ k) * Real.exp (Real.pi * |z.im|) := by
    rw [hidentity, norm_mul]
    exact mul_le_mul hRatio (norm_inv_gamma_on_half_le_exp z.im) (norm_nonneg _) (by positivity)
  have hSize : 1 + ‖z‖ ≤ (1 + A) * Real.exp |z.im| := by
    have hnorm := norm_le_abs_re_add_abs_im z
    have him : 1 + |z.im| ≤ Real.exp |z.im| := by simpa [add_comm] using Real.add_one_le_exp |z.im|
    calc
      _ ≤ (1 + A) * (1 + |z.im|) := by nlinarith [mul_nonneg hA (abs_nonneg z.im)]
      _ ≤ _ := mul_le_mul_of_nonneg_left him (by positivity)
  have hπ : 0 < (2 * Real.pi : ℝ) := by positivity
  have hPow : (2 * Real.pi) ^ z.re ≤ P :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (le_abs_self _ |>.trans hz)
  have hEq : ‖(2 : ℂ) / Gammaℂ z‖ = (2 * Real.pi) ^ z.re * ‖(Gamma z)⁻¹‖ := by
    rw [Gammaℂ_def, norm_div, norm_mul, norm_mul, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by
      push_cast; rfl, norm_cpow_eq_rpow_re_of_pos hπ, neg_re, Real.rpow_neg hπ.le, norm_inv]
    norm_num [div_eq_mul_inv, mul_inv, mul_assoc]
    ring
  rw [hEq]
  calc
    _ ≤ P * ((C * (1 + ‖z‖) ^ k) * Real.exp (Real.pi * |z.im|)) :=
      mul_le_mul hPow hInv (norm_nonneg _) hP
    _ ≤ P * ((C * ((1 + A) * Real.exp |z.im|) ^ k) * Real.exp (Real.pi * |z.im|)) := by gcongr
    _ = _ := by rw [mul_pow, ← Real.exp_nat_mul, add_mul, Real.exp_add]; ring

/-- Boundary polynomial bounds propagate across the strip. The exponential
growth assumption may have an arbitrary constant and exponent, since the
maximum principle uses only the common boundary constant. -/
theorem entire_strip_polynomial_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {a b B : ℝ} (hab : a < b) (hB : 0 ≤ B) (k : ℕ)
    (ha : ∀ z : ℂ, z.re = a → ‖f z‖ ≤ B * (1 + |z.im|) ^ k)
    (hb : ∀ z : ℂ, z.re = b → ‖f z‖ ≤ B * (1 + |z.im|) ^ k)
    (hGrowth : ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| →
      ‖f z‖ ≤ C * Real.exp (H * |z.im|)) :
    ∀ z : ℂ, z.re ∈ Icc a b → ‖f z‖ ≤ B * (4 * (|a| + |b| + 1)) ^ k * (1 + |z.im|) ^ k := by
  let T : ℝ := |a| + |b| + 1
  let g : ℂ → ℂ := fun z => f z / (z + (T : ℂ)) ^ k
  let U := Complex.re ⁻¹' Ioo a b
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg a, abs_nonneg b]
  have hZ (z : ℂ) (hz : a ≤ z.re) : 1 ≤ ‖z + (T : ℂ)‖ := by
    have ht : 1 ≤ (z + (T : ℂ)).re := by
      simp only [add_re, ofReal_re]
      dsimp [T]; linarith [neg_abs_le a, abs_nonneg b]
    exact ht.trans (re_le_norm _)
  have hg (z : ℂ) (hz : a ≤ z.re) : DifferentiableAt ℂ g z := by
    apply (hf z).div ((differentiable_id.add_const _).pow _).differentiableAt
    exact pow_ne_zero _ (norm_pos_iff.mp (zero_lt_one.trans_le (hZ z hz)))
  have hdiff : DiffContOnCl ℂ g U := by
    constructor
    · intro z hz
      exact (hg z hz.1.le).differentiableWithinAt
    · have hClosure : closure U = Complex.re ⁻¹' Icc a b := by
        simp only [U, Complex.closure_preimage_re, closure_Ioo hab.ne]
      intro z hz
      rw [hClosure] at hz
      exact (hg z hz.1).continuousAt.continuousWithinAt
  have hBoundary (z : ℂ) (hz : a ≤ z.re) (hfz : ‖f z‖ ≤ B * (1 + |z.im|) ^ k) :
      ‖g z‖ ≤ B * 2 ^ k := by
    have him : |z.im| ≤ ‖z + (T : ℂ)‖ := by simpa using abs_im_le_norm (z + (T : ℂ))
    have hz₀ := hZ z hz
    dsimp only [g]
    rw [norm_div, norm_pow]
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hz₀) _)).mpr
    calc
      _ ≤ B * (2 * ‖z + (T : ℂ)‖) ^ k :=
        hfz.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hB)
      _ = _ := by rw [mul_pow, mul_assoc]
  obtain ⟨C, H, hC, hH, hGrowth⟩ := hGrowth
  let rate := Real.pi / (2 * (b - a))
  have hrate : 0 < rate := div_pos Real.pi_pos (by linarith)
  have hrate' : rate < Real.pi / (b - a) := by
    dsimp only [rate]
    rw [mul_comm, div_mul_eq_div_div]
    exact div_lt_self (div_pos Real.pi_pos (sub_pos.mpr hab)) (by norm_num)
  have hlim : Tendsto (fun z : ℂ => |z.im|) (comap (abs ∘ Complex.im) atTop) atTop := tendsto_comap
  have hbigO : g =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 U]
      (fun z => Real.exp (1 * Real.exp (rate * |z.im|))) := by
    apply isBigO_iff.mpr
    refine ⟨C, ?_⟩
    rw [eventually_inf_principal]
    have hExp := ((isLittleO_pow_exp_pos_mul_atTop 1 hrate).const_mul_left H).bound zero_lt_one
    filter_upwards [hlim.eventually hExp, hlim.eventually (eventually_ge_atTop (1 : ℝ))] with z hz ht hU
    rw [pow_one, Real.norm_of_nonneg (by positivity : 0 ≤ H * |z.im|),
      Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hz
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hza : a ≤ z.re := hU.1.le
    calc
      _ ≤ ‖f z‖ := by
        dsimp only [g]
        rw [norm_div, norm_pow]
        exact div_le_self (norm_nonneg _) (one_le_pow₀ (hZ z hza))
      _ ≤ C * Real.exp (H * |z.im|) := hGrowth z (Ioo_subset_Icc_self hU) ht
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz) hC
  intro z hz
  have hBound := PhragmenLindelof.vertical_strip hdiff ⟨rate, hrate', 1, hbigO⟩
    (fun z hz => hBoundary z hz.ge (ha z hz)) (fun z hz => hBoundary z (hab.le.trans hz.ge) (hb z hz)) hz.1 hz.2
  have hSize : ‖z + (T : ℂ)‖ ≤ (2 * T) * (1 + |z.im|) := by
    have hre : 0 ≤ z.re + T := by dsimp [T]; linarith [hz.1, neg_abs_le a, abs_nonneg b]
    calc
      _ ≤ |(z + (T : ℂ)).re| + |(z + (T : ℂ)).im| := norm_le_abs_re_add_abs_im _
      _ = z.re + T + |z.im| := by simp [abs_of_nonneg hre]
      _ ≤ _ := by nlinarith [hz.2, le_abs_self b, abs_nonneg a, abs_nonneg z.im,
        mul_nonneg (sub_nonneg.mpr hT) (abs_nonneg z.im), show b ≤ T by dsimp [T]; linarith [le_abs_self b, abs_nonneg a]]
  change ‖f z / (z + (T : ℂ)) ^ k‖ ≤ _ at hBound
  rw [norm_div, norm_pow] at hBound
  calc
    _ ≤ B * 2 ^ k * ‖z + (T : ℂ)‖ ^ k :=
      (div_le_iff₀ (pow_pos (zero_lt_one.trans_le (hZ z hz.1)) _)).mp hBound
    _ ≤ B * 2 ^ k * ((2 * T) * (1 + |z.im|)) ^ k := by gcongr
    _ = B * (2 ^ k * (2 * T) ^ k) * (1 + |z.im|) ^ k := by rw [mul_pow]; ring
    _ = _ := by rw [← mul_pow, show 2 * (2 * T) = 4 * T by ring]

end AbcLFunctions
