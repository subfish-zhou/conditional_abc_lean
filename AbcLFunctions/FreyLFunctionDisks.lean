import EllipticTwistGrowthBridge
import AbcLFunctions.IncompleteFromFull
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds

namespace AbcLFunctions

/-- The Dirichlet series for the actual elliptic curve has a uniformly small
tail after its coefficient at one in the half-plane `8 ≤ re z`. -/
theorem CurveInvariants.norm_lFunction_sub_one_le_half (I : CurveInvariants) (E : RationalCurve)
    {z : ℂ} (hz : 8 ≤ z.re) : ‖I.lFunction E z - 1‖ ≤ 1/2 := by
  let a := fun n : ℕ => (E.val.LFunction n : ℂ)
  let f := LSeries.term a z
  have hf : Summable f := rationalLFunction_summable E (by linarith)
  let g := fun n : ℕ => 1/(n : ℝ)^2
  have hg : Summable g := hasSum_zeta_two.summable
  have hg' : Summable (fun n : ℕ => g (n+2)) := (summable_nat_add_iff 2).mpr hg
  have hbound (n : ℕ) : ‖f (n+2)‖ ≤ (1/8:ℝ) * g (n+2) := by
    have hn : (n+2:ℕ) ≠ 0 := by omega
    have hn₂ : (2:ℝ) ≤ (n+2:ℕ) := by exact_mod_cast Nat.le_add_left 2 n
    apply (LSeries.norm_term_le_of_re_le_re a (s := (8:ℂ)) (by simpa using hz) (n+2)).trans
    rw [LSeries.norm_term_eq, ite_eq_right hn, show (8 : ℂ).re = 8 by norm_num,
      show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    apply (div_le_div_of_nonneg_right (norm_rationalLFunction_le_cube E hn) (by positivity)).trans
    dsimp only [g]
    have hc : 8 ≤ ((n+2:ℕ):ℝ)^3 := by
      calc (8:ℝ) = 2^3 := by norm_num
           _ ≤ _ := by gcongr
    field_simp
    exact_mod_cast hc
  have hsn := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound (hg'.mul_left (1/8))
  have htail : ∑' n : ℕ, g (n+2) ≤ Real.pi^2/6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    change _ ≤ ∑' n, g n
    rw [← hg.sum_add_tsum_nat_add 2]
    exact le_add_of_nonneg_left (Finset.sum_nonneg (fun i _ => by dsimp [g]; positivity))
  rw [I.lFunction_eq_series E z (by linarith), WeierstrassCurve.LSeries]
  change ‖(∑' n, f n) - 1‖ ≤ _
  rw [← hf.sum_add_tsum_nat_add 2]
  have hfirst : ∑ n ∈ Finset.range 2, f n = 1 := by
    simp [Finset.sum_range_succ, f, a, LSeries.term, rationalLFunction_coeff_one]
  rw [hfirst, add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm hsn).trans
  apply (hsn.tsum_le_tsum hbound (hg'.mul_left (1/8))).trans
  rw [tsum_mul_left]
  have hp := sq_lt_sq' (by linarith [Real.pi_pos] : -(4:ℝ) < Real.pi) Real.pi_lt_four
  linarith

/-- Fixed overlapping disks for the attached weight-two L-function.  The
larger disk contains the arithmetic center and extends to its left. -/
theorem RationalFrickeForms.lFunction_disk_bounds {I : CurveInvariants} (F : RationalFrickeForms I) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : RationalCurve,
      (∀ z ∈ Metric.closedBall (10:ℂ) 10,
        ‖I.lFunction E z‖ ≤ C * (I.conductor E : ℝ)^(25:ℝ)) ∧
      (∀ z ∈ Metric.closedBall (10:ℂ) (1/4), ‖I.lFunction E z - 1‖ ≤ 1/2) := by
  obtain ⟨B,hB,k,h⟩ := F.full_lFunction_vertical_growth (A := 20) (by norm_num)
  refine ⟨(B+1)*11^k, by positivity, fun E => ⟨?_, ?_⟩⟩
  · intro z hz
    have hd : ‖z-(10:ℂ)‖ ≤ 10 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hr : |z.re| ≤ 20 := by
      have h₁ := (Complex.abs_re_le_norm (z-10)).trans hd
      change |z.re - 10| ≤ 10 at h₁
      rw [abs_le] at h₁ ⊢
      constructor <;> linarith
    have hi : |z.im| ≤ 10 := by simpa using (Complex.abs_im_le_norm (z-10)).trans hd
    have hN : 0 ≤ (I.conductor E : ℝ)^(25:ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      ‖I.lFunction E z‖ ≤ B*(I.conductor E:ℝ)^(25:ℝ)*(1+|z.im|)^k := by
        simpa only [show (20:ℝ)+5=25 by norm_num] using h E z hr
      _ ≤ (B+1)*(I.conductor E:ℝ)^(25:ℝ)*11^k := by gcongr <;> linarith
      _ = _ := by ring
  · intro z hz
    have hd : ‖z-(10:ℂ)‖ ≤ (1/4:ℝ) := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hh := (Complex.abs_re_le_norm (z-10)).trans hd
    change |z.re - 10| ≤ 1/4 at hh
    apply I.norm_lFunction_sub_one_le_half E
    obtain ⟨_,_⟩ := abs_le.mp hh
    linarith

end AbcLFunctions
