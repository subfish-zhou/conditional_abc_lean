import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

namespace AbcLFunctions
open Complex Set Complex.HadamardThreeLines
noncomputable section

private theorem shifted_gaussian_bound (z : ℂ) (t : ℝ) (k : ℕ) {B : ℝ}
    (hz : z.re^2 ≤ B) :
    ‖Complex.exp (z^2)‖ * (1+|z.im+t|)^k ≤
      Real.exp (B+(k:ℝ)^2) * (1+|t|)^k := by
  have h := abs_add_le z.im t
  have h₁ : 1+|z.im+t| ≤ Real.exp |z.im| * (1+|t|) := by
    calc
      _ ≤ (1+|z.im|)*(1+|t|) := by nlinarith [mul_nonneg (abs_nonneg z.im) (abs_nonneg t)]
      _ ≤ _ := by gcongr; linarith [Real.add_one_le_exp |z.im|]
  have hx : (z^2).re + (k:ℝ)*|z.im| ≤ B + (k:ℝ)^2 := by
    rw [pow_two,Complex.mul_re]
    nlinarith [sq_nonneg (|z.im|-(k:ℝ)),sq_abs z.im, sq_nonneg z.im,sq_nonneg (k:ℝ)]
  rw [Complex.norm_exp]
  calc
    _ ≤ Real.exp (z^2).re * (Real.exp |z.im| * (1+|t|))^k := by gcongr
    _ = Real.exp ((z^2).re+(k:ℝ)*|z.im|)*(1+|t|)^k := by
      rw [mul_pow,Real.exp_add,Real.exp_nat_mul]; ring
    _ ≤ _ := by gcongr

/-- Interpolate the two powers of the vertical height pointwise, by
translating the strip and damping it with a Gaussian at the target height. -/
theorem vertical_height_interpolation {f : ℂ → ℂ} {l u : ℝ} (hlu : l < u)
    (hd : ∀ z : ℂ, z.re ∈ Icc l u → DifferentiableAt ℂ f z)
    {a b m : ℕ} {A B M : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hl : ∀ z : ℂ, z.re=l → ‖f z‖ ≤ A*(1+|z.im|)^a)
    (hu : ∀ z : ℂ, z.re=u → ‖f z‖ ≤ B*(1+|z.im|)^b)
    (hm : ∀ z : ℂ, z.re ∈ Icc l u → ‖f z‖ ≤ M*(1+|z.im|)^m) :
    ∃ C : ℝ, 0<C ∧ ∀ z : ℂ, z.re ∈ Icc l u →
      ‖f z‖ ≤ C*(1+|z.im|)^((a:ℝ)*(1-(z.re-l)/(u-l))+(b:ℝ)*((z.re-l)/(u-l))) := by
  let W := (|l|+|u|)^2
  let K := 1 + A*Real.exp (W+(a:ℝ)^2) + B*Real.exp (W+(b:ℝ)^2)
  have hK : 0<K := by dsimp [K]; positivity
  refine ⟨K,hK,fun z hz => ?_⟩
  let t := z.im
  let T := 1+|t|
  have hT : 0 < T := by dsimp [T]; positivity
  let shift := (t:ℂ)*I
  let g := fun w : ℂ => Complex.exp (w^2)*f (w+shift)
  have hshift (w : ℂ) : (w+shift).re=w.re := by simp [shift]
  have hshift' (w : ℂ) : (w+shift).im=w.im+t := by simp [shift]
  have hd' (w : ℂ) (hw : w.re ∈ Icc l u) : DifferentiableAt ℂ g w := by
    exact ((differentiableAt_id.pow 2).cexp).mul
      ((hd _ (by rwa [hshift])).comp w (differentiableAt_id.add_const _))
  have hdg : DiffContOnCl ℂ g (verticalStrip l u) := by
    refine ⟨fun w hw => (hd' w ⟨hw.1.le,hw.2.le⟩).differentiableWithinAt, fun w hw => ?_⟩
    rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo hlu.ne] at hw
    exact (hd' w hw).continuousAt.continuousWithinAt
  have bound (w : ℂ) (hw : w.re ∈ Icc l u) (j : ℕ) (D : ℝ) (hD : 0 ≤ D)
      (hf : ‖f (w+shift)‖ ≤ D*(1+|(w+shift).im|)^j) :
      ‖g w‖ ≤ D*Real.exp (W+(j:ℝ)^2)*T^j := by
    have hr : |w.re| ≤ |l|+|u| := by
      rw [abs_le]; constructor <;> linarith [hw.1,hw.2,le_abs_self u,neg_abs_le l,abs_nonneg l,abs_nonneg u]
    have hr₂ : w.re^2 ≤ W := (sq_abs w.re) ▸ pow_le_pow_left₀ (abs_nonneg _) hr 2
    rw [hshift'] at hf
    calc
      ‖g w‖ ≤ ‖Complex.exp (w^2)‖*(D*(1+|w.im+t|)^j) := by dsimp only [g]; rw [norm_mul]; gcongr
      _ = D*(‖Complex.exp (w^2)‖*(1+|w.im+t|)^j) := by ring
      _ ≤ D*(Real.exp (W+(j:ℝ)^2)*T^j) := mul_le_mul_of_nonneg_left (shifted_gaussian_bound w t j hr₂) hD
      _ = _ := by ring
  have hg : BddAbove ((norm ∘ g) '' verticalClosedStrip l u) := by
    refine ⟨M*Real.exp (W+(m:ℝ)^2)*T^m,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact bound w hw _ M hM (hm _ (by rwa [hshift]))
  have H := norm_le_interp_of_mem_verticalClosedStrip' (f := g) (z := (z.re:ℂ))
    (a := K*T^a) (b := K*T^b) hlu hz hdg hg
    (fun w hw => (bound w ⟨hw.ge,hw.le.trans hlu.le⟩ _ A hA (hl _ ((hshift _).trans hw))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [mul_nonneg hB (Real.exp_pos (W+(b:ℝ)^2)).le]) (by positivity)))
    (fun w hw => (bound w ⟨hlu.le.trans hw.ge,hw.le⟩ _ B hB (hu _ ((hshift _).trans hw))).trans
      (mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [mul_nonneg hA (Real.exp_pos (W+(a:ℝ)^2)).le]) (by positivity)))
  let x := (z.re-l)/(u-l)
  change ‖g (z.re:ℂ)‖ ≤ (K*T^a)^(1-x)*(K*T^b)^x at H
  have hge : ‖f z‖ ≤ ‖g (z.re:ℂ)‖ := by
    change _ ≤ ‖Complex.exp ((z.re:ℂ)^2)*f ((z.re:ℂ)+shift)‖
    rw [show (z.re:ℂ)+shift=z by apply Complex.ext <;> simp [shift,t],norm_mul,Complex.norm_exp]
    apply le_mul_of_one_le_left (norm_nonneg _)
    apply Real.one_le_exp
    simp [pow_two,Complex.mul_re,mul_self_nonneg]
  apply hge.trans (H.trans_eq ?_)
  rw [Real.mul_rpow hK.le (by positivity),Real.mul_rpow hK.le (by positivity),
    ←Real.rpow_natCast_mul hT.le,←Real.rpow_natCast_mul hT.le]
  change _ = K*T^((a:ℝ)*(1-x)+b*x)
  rw [Real.rpow_add hT]
  have he : K^(1-x)*K^x=K := by rw [←Real.rpow_add hK,sub_add_cancel,Real.rpow_one]
  linear_combination (T^((a:ℝ)*(1-x))*T^((b:ℝ)*x))*he

end
end AbcLFunctions
