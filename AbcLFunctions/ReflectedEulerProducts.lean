import AbcLFunctions.SeriesReality
import Mathlib.Analysis.Complex.Liouville

namespace AbcLFunctions
open Filter Set Complex
open scoped Topology

private theorem reflected_ratio_eq_one {r : ℂ → ℂ} {c : ℂ} {k : ℝ} (hk : 0 ≤ k)
    (hd : ∀ z : ℂ, 3/4 < z.re → DifferentiableAt ℂ r z)
    (hbound : ∃ K : ℝ, ∀ z : ℂ, 1 ≤ z.re → ‖r z‖ ≤ K)
    (hlim : Tendsto (fun x : ℝ => r (x : ℂ)) atTop (𝓝 1))
    (hcompat : ∀ z : ℂ, 3/4 < z.re → z.re < 5/4 →
      r z = c * Complex.exp ((k : ℂ) * (z-1)) * r (2-z)) :
    ∀ z : ℂ, 1 ≤ z.re → r z = 1 := by
  let g (z : ℂ) := c * Complex.exp ((k : ℂ) * (z-1)) * r (2-z)
  let f (z : ℂ) := if 1 ≤ z.re then r z else g z
  have hdr (z : ℂ) (hz : 3/4 < z.re) : f =ᶠ[𝓝 z] r := by
    filter_upwards [(isOpen_lt (continuous_const (y := (3/4:ℝ))) Complex.continuous_re).mem_nhds hz] with u hu
    change 3/4 < u.re at hu
    dsimp only [f]
    split_ifs with ht
    · rfl
    · exact (hcompat u hu (by linarith)).symm
  have hdf : Differentiable ℂ f := by
    intro z
    by_cases h : 3/4 < z.re
    · exact (hd z h).congr_of_eventuallyEq (hdr z h)
    · have hz : z.re < 1 := by linarith
      have he : f =ᶠ[𝓝 z] g := by
        filter_upwards [(isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz] with u hu
        exact ite_eq_right (not_le.mpr hu)
      have hsub : 3/4 < (2-z).re := by rw [Complex.sub_re]; norm_num; linarith
      have hcomp := (hd (2-z) hsub).comp z
        ((differentiableAt_const (c := (2:ℂ))).sub differentiableAt_id)
      apply DifferentiableAt.congr_of_eventuallyEq (f := g) _ he
      exact ((differentiableAt_const _).mul
        (((differentiableAt_const _).mul (differentiableAt_id.sub_const 1)).cexp)).mul hcomp
  obtain ⟨K,hK⟩ := hbound
  have hK₀ : 0 ≤ K := (norm_nonneg (r 1)).trans (hK 1 (by simp))
  have hbounded : Bornology.IsBounded (range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨max K (‖c‖*K), Set.forall_mem_range.mpr (fun z => ?_)⟩
    by_cases h : 1 ≤ z.re
    · exact (show f z = r z by simp only [f,ite_eq_left h]) ▸ (hK z h).trans (le_max_left ..)
    · have hu : 1 ≤ (2-z).re := by rw [Complex.sub_re]; norm_num; linarith
      have harg : (((k : ℂ) * (z-1)).re) ≤ 0 := by
        simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
          Complex.sub_re,Complex.one_re]
        exact mul_nonpos_of_nonneg_of_nonpos hk (by linarith)
      have he : ‖Complex.exp ((k : ℂ) * (z-1))‖ ≤ 1 := by
        rw [Complex.norm_exp,Real.exp_le_one_iff]
        exact harg
      simp only [f,ite_eq_right h,g,norm_mul]
      apply le_trans _ (le_max_right ..)
      exact mul_le_mul (mul_le_of_le_one_right (norm_nonneg c) he) (hK _ hu)
        (norm_nonneg _) (norm_nonneg c)
  obtain ⟨v,hv⟩ := hdf.exists_const_forall_eq_of_bounded hbounded
  have heq : (fun x : ℝ => r (x : ℂ)) =ᶠ[atTop] fun _ => v := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simpa only [f,Complex.ofReal_re,ite_eq_left hx] using hv (x : ℂ)
  have hv₁ : v = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) hlim
  intro z hz
  simpa only [f,ite_eq_left hz,hv₁] using hv z

/-- Two finite Euler products with unit limit on the real axis agree identically if
their quotient reflects across one up to a constant and an exponential of real slope. -/
theorem reflected_euler_products_eq {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B)
    (hnA : ∀ z : ℂ, 3/4 < z.re → A z ≠ 0) (hnB : ∀ z : ℂ, 3/4 < z.re → B z ≠ 0)
    (hAB : ∃ K : ℝ, ∀ z : ℂ, 1 ≤ z.re → ‖A z / B z‖ ≤ K)
    (hBA : ∃ K : ℝ, ∀ z : ℂ, 1 ≤ z.re → ‖B z / A z‖ ≤ K)
    (hAlim : Tendsto (fun x : ℝ => A (x : ℂ)) atTop (𝓝 1))
    (hBlim : Tendsto (fun x : ℝ => B (x : ℂ)) atTop (𝓝 1))
    (c : ℂ) (k : ℝ)
    (href : ∀ z : ℂ, 3/4 < z.re → z.re < 5/4 →
      A z * B (2-z) = c * Complex.exp ((k : ℂ)*(z-1)) * B z * A (2-z)) : A = B := by
  have refl (z : ℂ) (hz : 3/4 < z.re) (hu : z.re < 5/4) :
      A z / B z = c * Complex.exp ((k:ℂ)*(z-1)) * (A (2-z)/B (2-z)) := by
    have hw : 3/4 < (2-z).re := by rw [Complex.sub_re]; norm_num; linarith
    field_simp [hnB z hz,hnB (2-z) hw]
    linear_combination href z hz hu
  by_cases hk : 0 ≤ k
  · have h := reflected_ratio_eq_one (r := fun z => A z / B z) hk (fun z hz => (hA z).div (hB z) (hnB z hz))
        hAB (by simpa [Pi.div_def] using hAlim.div hBlim (by norm_num)) refl
    apply entire_eq_of_eq_rightHalfPlane hA hB 1
    intro z hz
    exact (div_eq_one_iff_eq (hnB z (by linarith))).mp (h z hz.le)
  · have h := reflected_ratio_eq_one (r := fun z => B z / A z) (c := c⁻¹) (k := -k) (by linarith)
        (fun z hz => (hB z).div (hA z) (hnA z hz))
        hBA (by simpa [Pi.div_def] using hBlim.div hAlim (by norm_num)) (by
          intro z hz hu
          have he := congrArg Inv.inv (refl z hz hu)
          simpa only [Complex.ofReal_neg,neg_mul,Complex.exp_neg,inv_div,mul_inv_rev,
            mul_comm,mul_assoc,mul_left_comm] using he)
    apply entire_eq_of_eq_rightHalfPlane hA hB 1
    intro z hz
    exact ((div_eq_one_iff_eq (hnA z (by linarith))).mp (h z hz.le)).symm

end AbcLFunctions
