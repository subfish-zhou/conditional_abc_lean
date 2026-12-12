import AbcLFunctions.ContourDecay
import AbcLFunctions.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! Euler's Gamma factor and the exponential smoothing in Watkins's argument. -/

open MeasureTheory Set

namespace AbcLFunctions

private theorem norm_Gamma_le_real_Gamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

private theorem norm_Gamma_mul_pow_im_le (z : ℂ) (hz : 0 < |z.im|) (n : ℕ) :
    ‖Complex.Gamma z‖ * |z.im| ^ n ≤ ‖Complex.Gamma (z + n)‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z + n ≠ 0 := by
      intro h
      have hh := congrArg Complex.im h
      simp at hh
      simp [hh] at hz
    have him : |z.im| ≤ ‖z + n‖ := by simpa using Complex.abs_im_le_norm (z + n)
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, norm_mul, pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih hz.le).trans
      (by rw [mul_comm ‖z + n‖]; exact mul_le_mul_of_nonneg_left him (norm_nonneg _))

/-- The Gamma factor decays by any power of vertical height, uniformly on a bounded
real strip outside `|im z| < 1`. The proof uses recurrence and Euler's integral. -/
theorem gamma_strip_inverse_power (a b : ℝ) (n : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : ℂ, z.re ∈ Icc a b → 1 ≤ |z.im| →
      ‖Complex.Gamma z‖ ≤ K / |z.im| ^ n := by
  obtain ⟨m, hm⟩ := exists_nat_gt (-a)
  let M := n + m
  have htail : 0 < a + M := by dsimp [M]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hC : ContinuousOn Real.Gamma (Icc (a + M) (b + M)) := by
    intro x hx
    apply (Real.differentiableAt_Gamma (fun k h => ?_)).continuousAt.continuousWithinAt
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨K, hK⟩ := isCompact_Icc.bddAbove_image hC
  refine ⟨max 1 K, zero_lt_one.trans_le (le_max_left _ _), fun z hz him => ?_⟩
  have hzM : (z + M : ℂ).re ∈ Icc (a + M) (b + M) := by
    simp only [Complex.add_re, Complex.natCast_re, mem_Icc]
    constructor <;> linarith [hz.1, hz.2]
  have hM : 0 < (z + M : ℂ).re := htail.trans_le hzM.1
  have hG : ‖Complex.Gamma (z + M)‖ ≤ max 1 K :=
    (norm_Gamma_le_real_Gamma hM).trans ((hK ⟨(z + M : ℂ).re, hzM, rfl⟩).trans (le_max_right _ _))
  have hpos : 0 < |z.im| := zero_lt_one.trans_le him
  apply (le_div_iff₀ (pow_pos hpos _)).mpr
  calc
    _ ≤ ‖Complex.Gamma z‖ * |z.im| ^ M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ him (Nat.le_add_right n m)) (norm_nonneg _)
    _ ≤ ‖Complex.Gamma (z + M)‖ := norm_Gamma_mul_pow_im_le z hpos M
    _ ≤ _ := hG

theorem gamma_verticalIntegrable (u : ℝ) (hu : 0 < u) :
    Complex.VerticalIntegrable Complex.Gamma u := by
  obtain ⟨K, hKpos, hK⟩ := gamma_strip_inverse_power u u 2
  unfold Complex.VerticalIntegrable
  have hcont : Continuous (fun t : ℝ => Complex.Gamma ((u : ℂ) + (t : ℂ) * Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hn (k : ℕ) : ((u : ℂ) + (t : ℂ) * Complex.I) ≠ -(k : ℂ) := by
      intro h
      have hh := congrArg Complex.re h
      simp [Complex.mul_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have ht : ContinuousAt (fun t : ℝ => (u : ℂ) + (t : ℂ) * Complex.I) t := by fun_prop
    exact (Complex.continuousAt_Gamma _ hn).comp_of_eq ht rfl
  apply integrable_of_continuous_inv_sq_tail hcont hKpos.le
  intro t ht
  simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add] using
    hK ((u : ℂ) + (t : ℂ) * Complex.I) (by simp [Complex.mul_re]) (by simpa [Complex.mul_im] using ht)

theorem mellin_exp_neg_eq_gamma {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ => (Real.exp (-x) : ℂ)) z = Complex.Gamma z := by
  rw [Complex.Gamma_eq_integral hz, mellin, Complex.GammaIntegral]
  simp only [smul_eq_mul, mul_comm]

/-- Exponential smoothing of an absolutely convergent Dirichlet series via Mellin
inversion. Absolute convergence also justifies integration of the series term by term. -/
theorem expSmoothedDirichlet_mellin {ι : Type*} [Countable ι]
    (a : ι → ℂ) (n : ι → ℝ) (hn : ∀ i, 0 < n i) {u X : ℝ}
    (hu : 0 < u) (hX : 0 < X) (ha : Summable fun i => ‖a i‖ * (n i) ^ (-u)) :
    (Summable fun i => ‖a i * (Real.exp (-(n i / X)) : ℂ)‖) ∧
      (∑' i, a i * (Real.exp (-(n i / X)) : ℂ)) =
        (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
          Complex.Gamma ((u : ℂ) + (t : ℂ) * Complex.I) *
            (X : ℂ) ^ ((u : ℂ) + (t : ℂ) * Complex.I) *
            (∑' i, a i * (n i : ℂ) ^ (-((u : ℂ) + (t : ℂ) * Complex.I))) := by
  let z : ℝ → ℂ := fun t => (u : ℂ) + (t : ℂ) * Complex.I
  let H : ℝ → ℂ := fun t => Complex.Gamma (z t)
  let F (i : ι) (t : ℝ) := a i * ((((n i / X : ℝ) : ℂ) ^ (-z t)) * H t)
  let A (i : ι) := ‖a i‖ * (n i / X) ^ (-u)
  have hz (t : ℝ) : (z t).re = u := by simp [z, Complex.mul_re]
  have hH : Integrable H := gamma_verticalIntegrable u hu
  have hnorm (i : ι) (t : ℝ) : ‖F i t‖ = A i * ‖H t‖ := by
    simp only [F, A, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (div_pos (hn i) hX),
      Complex.neg_re, hz, mul_assoc]
  have hF (i : ι) : Integrable (F i) := by
    have hphase : Continuous (fun t => (((n i / X : ℝ) : ℂ) ^ (-z t))) := by
      simp_rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos (hn i) hX).ne')]
      dsimp [z]
      fun_prop
    exact (hH.norm.const_mul (A i)).mono'
      ((hphase.aestronglyMeasurable.mul hH.aestronglyMeasurable).const_mul (a i))
      (Filter.Eventually.of_forall fun t => (hnorm i t).le)
  have hA : Summable A := by
    convert ha.div_const (X ^ (-u)) using 1
    funext i
    dsimp [A]
    rw [Real.div_rpow (hn i).le hX.le, mul_div_assoc]
  have hsumF : Summable fun i => ∫ t : ℝ, ‖F i t‖ := by
    simp_rw [hnorm, integral_const_mul]
    exact hA.mul_right _
  have hM (t : ℝ) : mellin (fun x : ℝ => (Real.exp (-x) : ℂ)) (z t) = H t :=
    mellin_exp_neg_eq_gamma ((hz t).symm ▸ hu)
  have hv : Complex.VerticalIntegrable (mellin (fun x : ℝ => (Real.exp (-x) : ℂ))) u := by
    change Integrable (fun t : ℝ => mellin (fun x : ℝ => (Real.exp (-x) : ℂ)) (z t))
    simpa only [hM] using hH
  have hs (i : ι) : a i * (Real.exp (-(n i / X)) : ℂ) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t : ℝ, F i t := by
    have hc : MellinConvergent (fun x : ℝ => (Real.exp (-x) : ℂ)) (u : ℂ) := by
      simpa only [MellinConvergent, smul_eq_mul, mul_comm] using
        Complex.GammaIntegral_convergent (s := (u : ℂ)) (by simpa using hu)
    have hi := mellinInv_mellin_eq u (fun x : ℝ => (Real.exp (-x) : ℂ))
      (div_pos (hn i) hX) hc hv (by fun_prop)
    unfold mellinInv at hi
    change ((1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
      (((n i / X : ℝ) : ℂ) ^ (-z t)) * mellin (fun x : ℝ => (Real.exp (-x) : ℂ)) (z t)) = _ at hi
    simp_rw [hM] at hi
    rw [← hi, Complex.real_smul]
    dsimp only [F, H]
    rw [integral_const_mul]
    ring
  constructor
  · simp_rw [hs, norm_mul]
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _
      (hsumF.mul_left ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖)
    intro i
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (norm_nonneg _)
  · simp_rw [hs, Complex.real_smul]
    rw [tsum_mul_left, integral_tsum_of_summable_integral_norm hF hsumF]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    change (∑' i, F i t) = H t * (X : ℂ) ^ z t * ∑' i, a i * (n i : ℂ) ^ (-z t)
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    dsimp only [F]
    rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (hn i).le hX.le,
      Complex.cpow_neg (X : ℂ), div_inv_eq_mul]
    ring

end AbcLFunctions
