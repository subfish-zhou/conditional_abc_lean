import AbcLFunctions.DirichletReflectionGrowth
import AbcLFunctions.EllipticReflectionGrowth

open Complex
open scoped ComplexConjugate

namespace AbcLFunctions
noncomputable section

/-- A beta integral and k steps of the gamma recurrence give a specified integer
height exponent when the two real parts differ by less than k. -/
private theorem gamma_ratio_fixed_lines {x y : ℝ} (k : ℕ) (hx : 0 < x) (hxy : x < y+k) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℂ, u.re = x → v.re = y → u.im = -v.im →
      ‖Gamma u / Gamma v‖ ≤ B * (1+‖v‖)^k := by
  let d := y+k-x
  have hd : 0 < d := sub_pos.mpr hxy
  have hd' : 0 < (d:ℂ).re := hd
  obtain ⟨C,hC,hbeta⟩ := beta_norm_bound_of_re_ge hx hd
  refine ⟨C*‖(Gamma (d:ℂ))⁻¹‖*((k:ℝ)+1)^k,by positivity,fun u v hu hv him => ?_⟩
  let z := conj u
  have hz : z.re = x := hu
  have hsum : z+(d:ℂ) = v+k := by
    apply Complex.ext
    · simp [z,d,hu,hv]
    · simp [z,him]
  have he : Gamma z * (Gamma (v+k))⁻¹ = betaIntegral z (d:ℂ) * (Gamma (d:ℂ))⁻¹ := by
    rw [betaIntegral_eq_Gamma_mul_div z _ (hz ▸ hx) hd',hsum,div_eq_mul_inv]
    have hdγ := Gamma_ne_zero_of_re_pos hd'
    field_simp
  have hprod : ‖∏ j ∈ Finset.range k, (v+(j:ℂ))‖ ≤ (((k:ℝ)+1)*(1+‖v‖))^k := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _j ∈ Finset.range k, (((k:ℝ)+1)*(1+‖v‖)) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j hj
        have hjk : (j:ℝ) ≤ k := by exact_mod_cast (Finset.mem_range.mp hj).le
        have h := norm_add_le v (j:ℂ)
        rw [Complex.norm_natCast] at h
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (norm_nonneg v)]
      _ = _ := by simp
  have hbeta' := hbeta z d hz.ge le_rfl
  have h := mul_le_mul (mul_le_mul_of_nonneg_right hbeta' (norm_nonneg (Gamma (d:ℂ))⁻¹))
    hprod (norm_nonneg _) (by positivity)
  rw [← norm_mul,← he,← norm_mul] at h
  have hh : Gamma z / Gamma v = (Gamma z * (Gamma (v+k))⁻¹) *
      ∏ j ∈ Finset.range k, (v+(j:ℂ)) := by
    rw [div_eq_mul_inv,inv_gamma_eq_prod_mul_inv_shift v k]; ring
  rw [← hh,norm_div,show ‖Gamma z‖ = ‖Gamma u‖ by simp [z,Gamma_conj],mul_pow] at h
  rw [norm_div]
  exact h.trans_eq (by ring)

private theorem gammaReal_fixed_parity (e : ℝ) (he : 0 ≤ e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, w.re = -(3/4) →
      ‖Gammaℝ (1-w+(e:ℂ)) / Gammaℝ (w+(e:ℂ))‖ ≤ C*(1+|w.im|)^2 := by
  let x := (7/4+e)/2
  let y := (-(3/4)+e)/2
  obtain ⟨B,hB,h⟩ := gamma_ratio_fixed_lines (x := x) (y := y) 2
    (by dsimp [x]; linarith) (by dsimp [x,y]; norm_num; linarith)
  let K := 1+|y|
  have hK : 1 ≤ K := le_add_of_nonneg_right (abs_nonneg _)
  refine ⟨B*K^2,by positivity,fun w hw => ?_⟩
  let u := 1-w+(e:ℂ)
  let v := w+(e:ℂ)
  have hu : (u/2).re = x := by simp [u,x,hw,div_ofNat_re]; ring
  have hv : (v/2).re = y := by simp [v,y,hw,div_ofNat_re]
  have hi : (u/2).im = -(v/2).im := by simp [u,v,div_ofNat_im]; ring
  have hgamma := h (u/2) (v/2) hu hv hi
  have him : (v/2).im = w.im/2 := by simp [v,div_ofNat_im]
  have hT : 1+‖v/2‖ ≤ K*(1+|w.im|) := by
    have h₀ := norm_le_abs_re_add_abs_im (v/2)
    rw [hv,him] at h₀
    have ht : |w.im/2| ≤ |w.im| := by rw [abs_div]; norm_num
    dsimp [K]
    nlinarith [abs_nonneg w.im, mul_nonneg (abs_nonneg y) (abs_nonneg w.im)]
  have hπ : ‖(Real.pi:ℂ)^(-u/2)‖ / ‖(Real.pi:ℂ)^(-v/2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos Real.pi_pos,norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      ← Real.rpow_sub Real.pi_pos]
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp [u,v,div_ofNat_re,hw]; linarith
  change ‖Gammaℝ u / Gammaℝ v‖ ≤ _
  rw [Gammaℝ_def,Gammaℝ_def,norm_div,norm_mul,norm_mul,← div_mul_div_comm]
  rw [norm_div] at hgamma
  exact (mul_le_mul hπ hgamma (by positivity) zero_le_one).trans
    (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 2) hB).trans_eq (by ring))

theorem DirichletSide.gammaRatio_outer_quadratic :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (w : ℂ), w.re = -(3/4) →
      ‖gammaRatio χ w‖ ≤ A*(1+|w.im|)^2 := by
  obtain ⟨B,_,h⟩ := gammaReal_fixed_parity 0 le_rfl
  obtain ⟨C,_,g⟩ := gammaReal_fixed_parity 1 zero_le_one
  refine ⟨max 1 (max B C),le_max_left ..,fun q χ w hw => ?_⟩
  rcases χ.even_or_odd with hp | hp
  · simpa only [gammaRatio,hp.gammaFactor_def,Complex.ofReal_zero,add_zero,div_eq_mul_inv] using
      (h w hw).trans (mul_le_mul_of_nonneg_right ((le_max_left B C).trans (le_max_right 1 _)) (by positivity))
  · simpa only [gammaRatio,hp.gammaFactor_def,Complex.ofReal_one,div_eq_mul_inv] using
      (g w hw).trans (mul_le_mul_of_nonneg_right ((le_max_right B C).trans (le_max_right 1 _)) (by positivity))

theorem ellipticGammaFactor_outer_cubic :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, w.re = -(3/4) →
      ‖ellipticGammaFactor (1-w)/ellipticGammaFactor w‖ ≤ A*(1+|w.im|)^3 := by
  obtain ⟨B,hB,h⟩ := gamma_ratio_fixed_lines (x := 9/4) (y := -(1/4)) 3 (by norm_num) (by norm_num)
  refine ⟨B*2^3,by positivity,fun w hw => ?_⟩
  let u := 1-w+1/2
  let v := w+1/2
  have hu : u.re = 9/4 := by simp [u,hw]; norm_num
  have hv : v.re = -(1/4) := by simp [v,hw]; norm_num
  have hgamma := h u v hu hv (by simp [u,v])
  have hT : 1+‖v‖ ≤ 2*(1+|w.im|) := by
    have h₀ := norm_le_abs_re_add_abs_im v
    rw [hv,abs_neg,abs_of_nonneg (by norm_num : 0 ≤ (1/4:ℝ)),show v.im=w.im by simp [v]] at h₀
    linarith [abs_nonneg w.im]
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
  exact (mul_le_mul hπ hgamma (by positivity) zero_le_one).trans
    (by rw [one_mul]; exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hT 3) hB).trans_eq (by ring))

end
end AbcLFunctions

