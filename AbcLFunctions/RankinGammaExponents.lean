import AbcLFunctions.RankinOuterGamma
import AbcLFunctions.VerticalHeightInterpolation

namespace AbcLFunctions
open Complex
open scoped ComplexConjugate
noncomputable section

/-- For reflected arguments on two fixed lines, interpolation between a
unit-modulus line and an integral Gamma shift gives the exact height power. -/
theorem gamma_ratio_reflected_lines {x y : ℝ} (hcenter : 0 < x+y) (hxy : y ≤ x) :
    ∃ C : ℝ, 0<C ∧ ∀ u v : ℂ, u.re=x → v.re=y → u.im = -v.im →
      ‖Gamma u/Gamma v‖ ≤ C*(1+|v.im|)^(x-y) := by
  let c := (x+y)/2
  have hc : 0<c := by dsimp [c]; linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (x-y+1)
  let l := c-(k:ℝ)/2
  have hk' : 0<(k:ℝ) := by linarith
  have hl : l<c := by dsimp [l]; linarith
  let B := |l|+|c|
  let f := fun z : ℂ => Gamma ((2*c:ℝ)-z)/Gamma z
  have hd (z : ℂ) (hz : z.re ∈ Set.Icc l c) : DifferentiableAt ℂ f z := by
    have hpos : 0 < (((2*c:ℝ):ℂ)-z).re := by simp; linarith [hz.2]
    have h := differentiableAt_Gamma (((2*c:ℝ):ℂ)-z) (fun n he => by
      rw [he,neg_re,natCast_re] at hpos; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hz' : DifferentiableAt ℂ (fun z : ℂ => ((2*c:ℝ):ℂ)-z) z := by fun_prop
    simpa only [f,div_eq_mul_inv,one_div,Function.comp_def,Pi.mul_def] using
      (h.comp z hz').mul (differentiable_one_div_Gamma.differentiableAt (x := z))
  have hright (z : ℂ) (hz : z.re = c) : ‖f z‖ ≤ 1*(1+|z.im|)^0 := by
    have he : ((2*c:ℝ):ℂ)-z = conj z := by apply Complex.ext <;> simp [hz]; ring
    simp only [f,he,norm_div,Gamma_conj,norm_conj,pow_zero,mul_one]
    exact div_self_le_one _
  have hleft (z : ℂ) (hz : z.re = l) :
      ‖f z‖ ≤ (1+B+k)^k*(1+|z.im|)^k := by
    have he : ((2*c:ℝ):ℂ)-z = conj (z+k) := by
      apply Complex.ext <;> simp [hz,l]; ring
    have hpos : 0<(z+k).re := by simp [hz,l]; linarith
    have hnon := Gamma_ne_zero_of_re_pos hpos
    have he' : Gamma (z+k) / Gamma z = ∏ j ∈ Finset.range k, (z+(j:ℂ)) := by
      rw [div_eq_mul_inv,inv_gamma_eq_prod_mul_inv_shift z k,mul_left_comm,mul_inv_cancel₀ hnon,mul_one]
    have hbound (j : ℕ) (hj : j ∈ Finset.range k) :
        ‖z+(j:ℂ)‖ ≤ (1+B+k)*(1+|z.im|) := by
      have h₁ := norm_add_le z (j:ℂ)
      rw [Complex.norm_natCast] at h₁
      have h₂ := norm_le_abs_re_add_abs_im z
      rw [hz] at h₂
      have hj' : (j:ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hj).le
      dsimp [B]
      nlinarith [mul_nonneg (show 0 ≤ |l|+|c|+(k:ℝ) by positivity) (abs_nonneg z.im),abs_nonneg c]
    calc
      ‖f z‖ = ‖Gamma (z+k)/Gamma z‖ := by simp only [f,he,norm_div,Gamma_conj,norm_conj]
      _ ≤ ∏ _j ∈ Finset.range k, ((1+B+k)*(1+|z.im|)) := by
        rw [he',norm_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hbound
      _ = _ := by simp [mul_pow]
  obtain ⟨D,hD,m,hbound⟩ := gamma_ratio_bound_on_opposite_height (A := 2*c-l) (B := B) hc
  have hstrip (z : ℂ) (hz : z.re ∈ Set.Icc l c) :
      ‖f z‖ ≤ D*(1+B)^m*(1+|z.im|)^m := by
    have hzr : |z.re| ≤ B := by
      rw [abs_le]; dsimp [B]; constructor <;> linarith [hz.1,hz.2,abs_nonneg l,abs_nonneg c,neg_abs_le l,le_abs_self c]
    have h₁ := hbound (((2*c:ℝ):ℂ)-z) z (by simp; linarith [hz.2])
      (by simp; linarith [hz.1]) hzr (by simp)
    have h₂ : 1+‖z‖ ≤ (1+B)*(1+|z.im|) := by
      have hB : 0 ≤ B := by dsimp [B]; positivity
      nlinarith [norm_le_abs_re_add_abs_im z,mul_nonneg hB (abs_nonneg z.im)]
    exact h₁.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₂ m) hD).trans_eq
      (by rw [mul_pow,mul_assoc]))
  obtain ⟨C,hC,H⟩ := vertical_height_interpolation hl hd (by dsimp [B]; positivity)
    zero_le_one (by dsimp [B]; positivity) hleft hright hstrip
  refine ⟨C,hC,fun u v hu hv hi => ?_⟩
  have he : ((2*c:ℝ):ℂ)-v = u := by apply Complex.ext <;> simp [c,hu,hv,hi]; ring
  have HH := H v (by rw [hv]; dsimp [l,c]; constructor <;> linarith)
  have hex : (k:ℝ)*(1-(v.re-l)/(c-l))+(0:ℕ)*((v.re-l)/(c-l))=x-y := by
    simp only [Nat.cast_zero,zero_mul,add_zero,hv]
    rw [show c-l=(k:ℝ)/2 by dsimp only [l]; ring]
    dsimp only [l,c]; field_simp; ring
  simpa only [f,he,hex] using HH

private theorem gammaReal_precise_parity (e : ℝ) (he : 0 ≤ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re = -(3/4) →
      ‖Gammaℝ (1-w+(e:ℂ)) / Gammaℝ (w+(e:ℂ))‖ ≤ C*(1+|w.im|)^(5/4:ℝ) := by
  let x := (7/4+e)/2
  let y := (-(3/4)+e)/2
  obtain ⟨B,hB,h⟩ := gamma_ratio_reflected_lines (x := x) (y := y)
    (by dsimp [x,y]; linarith) (by dsimp [x,y]; linarith)
  refine ⟨B,hB.le,fun w hw => ?_⟩
  let u := 1-w+(e:ℂ)
  let v := w+(e:ℂ)
  have hu : (u/2).re = x := by simp [u,x,hw,div_ofNat_re]; ring
  have hv : (v/2).re = y := by simp [v,y,hw,div_ofNat_re]
  have hi : (u/2).im = -(v/2).im := by simp [u,v,div_ofNat_im]; ring
  have hgamma := h (u/2) (v/2) hu hv hi
  have him : (v/2).im = w.im/2 := by simp [v,div_ofNat_im]
  rw [show x-y=5/4 by dsimp [x,y]; ring,him] at hgamma
  have hT : 1+|w.im/2| ≤ 1+|w.im| := by rw [abs_div]; norm_num
  have hπ : ‖(Real.pi:ℂ)^(-u/2)‖ / ‖(Real.pi:ℂ)^(-v/2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos,norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      ← Real.rpow_sub Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp [u,v,div_ofNat_re,hw]; linarith
  change ‖Gammaℝ u / Gammaℝ v‖ ≤ _
  rw [Gammaℝ_def,Gammaℝ_def,norm_div,norm_mul,norm_mul,← div_mul_div_comm]
  rw [norm_div] at hgamma
  exact (mul_le_mul hπ hgamma (by positivity) zero_le_one).trans
    (by rw [one_mul]; exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hT (by norm_num)) hB.le)

theorem DirichletSide.gammaRatio_outer_five_fourths :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℂ), w.re = -(3/4) →
      ‖gammaRatio χ w‖ ≤ A*(1+|w.im|)^(5/4:ℝ) := by
  obtain ⟨B,_,h⟩ := gammaReal_precise_parity 0 le_rfl
  obtain ⟨C,_,g⟩ := gammaReal_precise_parity 1 zero_le_one
  refine ⟨max 1 (max B C),le_max_left ..,fun q χ w hw => ?_⟩
  rcases χ.even_or_odd with hp | hp
  · simpa only [gammaRatio,hp.gammaFactor_def,Complex.ofReal_zero,add_zero,div_eq_mul_inv] using
      (h w hw).trans (mul_le_mul_of_nonneg_right ((le_max_left B C).trans (le_max_right 1 _)) (by positivity))
  · simpa only [gammaRatio,hp.gammaFactor_def,Complex.ofReal_one,div_eq_mul_inv] using
      (g w hw).trans (mul_le_mul_of_nonneg_right ((le_max_right B C).trans (le_max_right 1 _)) (by positivity))

theorem ellipticGammaFactor_outer_five_halves :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, w.re = -(3/4) →
      ‖ellipticGammaFactor (1-w)/ellipticGammaFactor w‖ ≤ A*(1+|w.im|)^(5/2:ℝ) := by
  obtain ⟨B,hB,h⟩ := gamma_ratio_reflected_lines (x := 9/4) (y := -(1/4)) (by norm_num) (by norm_num)
  refine ⟨B,hB.le,fun w hw => ?_⟩
  let u := 1-w+1/2
  let v := w+1/2
  have hu : u.re = 9/4 := by simp [u,hw]; norm_num
  have hv : v.re = -(1/4) := by simp [v,hw]; norm_num
  have hgamma := h u v hu hv (by simp [u,v])
  rw [show (9/4:ℝ) - -(1/4) = 5/2 by norm_num,show v.im=w.im by simp [v]] at hgamma
  have hπ : ‖((2*Real.pi:ℝ):ℂ)^(-u)‖ / ‖((2*Real.pi:ℝ):ℂ)^(-v)‖ ≤ 1 := by
    have hp : 0 < 2*Real.pi := by positivity
    rw [norm_cpow_eq_rpow_re_of_pos hp,norm_cpow_eq_rpow_re_of_pos hp,← Real.rpow_sub hp,neg_re,neg_re,hu,hv]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hformula (z : ℂ) : ellipticGammaFactor z = ((2*Real.pi:ℝ):ℂ)^(-(z+1/2))*Gamma (z+1/2) := by
    rw [ellipticGammaFactor,Gammaℂ_def]; push_cast; ring
  rw [hformula,hformula]
  change ‖(((2*Real.pi:ℝ):ℂ)^(-u)*Gamma u)/(((2*Real.pi:ℝ):ℂ)^(-v)*Gamma v)‖ ≤ _
  rw [norm_div,norm_mul,norm_mul,← div_mul_div_comm]
  rw [norm_div] at hgamma
  simpa only [one_mul] using mul_le_mul hπ hgamma (by positivity) zero_le_one

end
end AbcLFunctions
