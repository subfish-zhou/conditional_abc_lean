import AbcLFunctions.AdjointPositivity
import AbcLFunctions.ZetaVerticalGrowth
import AbcLFunctions.SeriesReality
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! On the Watkins interval the only real zeros to exclude belong to the adjoint function. -/

namespace AbcLFunctions
open Set Filter
open scoped Topology
open scoped ComplexConjugate
noncomputable section

theorem riemannZeta_ne_zero_on_watkins_interval {Q x : ℝ} (hQ : 142 ≤ Q)
    (hx : x ∈ Ico (watkinsPoint Q) 1) : riemannZeta (x : ℂ) ≠ 0 := by
  have h₀ := (watkinsPoint_lower hQ).trans hx.1
  have hx₀ : 0 ≤ x := by linarith
  have h₁ : (x : ℂ) ≠ 1 := by exact_mod_cast hx.2.ne
  have hs : 1 < (3 / 2 : ℂ).re := by norm_num [Complex.div_re]
  let P := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + (1/2 : ℝ)))
  have hP₀ : 0 ≤ P := tsum_nonneg (fun _ => by positivity)
  have hζ : riemannZeta (3/2 : ℂ) = (P : ℂ) := by
    dsimp only [P]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.cpow_neg]
    norm_num only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat,
      show (1 + 1 / 2 : ℂ) = 3 / 2 by norm_num, one_div]
  have hP : P ≤ 14 / 5 := by simpa only [hζ, Complex.norm_of_nonneg hP₀] using watkins_norm_zeta_three_halves
  have h := norm_riemannZeta₁_sub_one_le (δ := 1/2) (by norm_num) (s := (x : ℂ)) (by simpa using (show 1/2 ≤ x by linarith))
  change ‖riemannZeta₁ (x : ℂ) - 1‖ ≤ ‖(x : ℂ) - 1‖ * ‖(x : ℂ)‖ * P at h
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr hx.2.le), Complex.norm_of_nonneg hx₀] at h
  intro hz
  have hr := riemannZeta_eq_inv_sub_mul h₁
  have hm : riemannZeta₁ (x : ℂ) = 0 :=
    (mul_eq_zero.mp ((hr.symm).trans hz)).resolve_left (inv_ne_zero (sub_ne_zero.mpr h₁))
  simp only [hm, Complex.ofReal_one, zero_sub, norm_neg, norm_one] at h
  have hbound := mul_le_mul (show -(x-1)*x ≤ (1:ℝ)/100 by
    calc
      _ ≤ -(x-1)*1 := mul_le_mul_of_nonneg_left hx.2.le (by linarith [hx.2])
      _ ≤ _ := by linarith) hP hP₀ (by norm_num : (0:ℝ) ≤ 1/100)
  linarith

set_option maxHeartbeats 1000000 in
/-- Schwarz reflection of the cleared Dirichlet series makes the product real on the real axis. -/
theorem AdjointLData.real_zeta_mul {Q V : ℝ} (D : AdjointLData Q V) (x : ℝ) (hx : x ≠ 1) :
    (riemannZeta (x : ℂ) * D.L (x : ℂ)).im = 0 := by
  let J (s : ℂ) := riemannZeta₁ s * D.L s
  have hJ : Differentiable ℂ J := differentiable_riemannZeta₁.mul D.entire
  have hreg (s : ℂ) (hs : s ≠ 1) : J s = (s-1) * (riemannZeta s * D.L s) := by
    dsimp only [J]
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp
  have hrealright (y : ℝ) (hy : 5 < y) : (riemannZeta (y : ℂ) * D.L (y : ℂ)).im = 0 := by
    have h := zeta_mul_symmetricSquare_eq_series D.root D.local_degree D.local_root_norm
      D.real_local_coefficient (s := (y : ℂ)) hy.le (D.eulerProduct _ (by simpa using (show 1 < y by linarith)))
    have he : riemannZeta (y : ℂ) * D.L (y : ℂ) =
        (((∑' n : ℕ, (zetaSymmetricSquareCoefficient D.root (n+1) : ℝ) * ((n+1 : ℕ) : ℝ) ^ (-y)) : ℝ) : ℂ) := by
      rw [h, Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_neg]
    rw [he, Complex.ofReal_im]
  have hre (y : ℝ) (hy : 5 < y) : (J (y : ℂ)).im = 0 := by
    rw [hreg _ (by exact_mod_cast (show y ≠ 1 by linarith)), Complex.mul_im, hrealright y hy]
    simp
  have han : AnalyticOnNhd ℝ (fun y : ℝ => (J (y : ℂ)).im) univ := fun y _ => (hJ.analyticAt (y : ℂ)).im_ofReal
  have hnear : (fun y : ℝ => (J (y : ℂ)).im) =ᶠ[𝓝 (6 : ℝ)] (fun _ => (0 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (show (5:ℝ) < 6 by norm_num)] with y hy
    exact hre y hy
  have hreal := congrFun (han.eq_of_eventuallyEq (fun _ _ => analyticAt_const) hnear) x
  change (J (x : ℂ)).im = 0 at hreal
  rw [hreg _ (by exact_mod_cast hx), Complex.mul_im] at hreal
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re, Complex.sub_im, Complex.ofReal_im,
    Complex.one_im, sub_zero, zero_mul, add_zero] at hreal
  exact (mul_eq_zero.mp hreal).resolve_left (sub_ne_zero.mpr hx)

theorem AdjointLData.watkins_product_nonzero {Q V : ℝ} (D : AdjointLData Q V) (hQ : 142 ≤ Q)
    {x : ℝ} (hx : x ∈ Ico (watkinsPoint Q) 1) (hL : D.L (x : ℂ) ≠ 0) :
    (riemannZeta (x : ℂ) * D.L (x : ℂ)).re ≠ 0 := by
  intro h
  exact (mul_ne_zero (riemannZeta_ne_zero_on_watkins_interval hQ hx) hL)
    (Complex.ext h (D.real_zeta_mul x hx.2.ne))

end
end AbcLFunctions

