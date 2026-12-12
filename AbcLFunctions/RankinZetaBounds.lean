import AbcLFunctions.ActualRankinSelberg
import AbcLFunctions.ZetaVerticalGrowth
import AbcLFunctions.EulerBounds
import Mathlib.Analysis.Complex.Liouville

/-! Polynomial reciprocal zeta bounds on the one-line for Proposition 3.5. -/

namespace AbcLFunctions.RankinSelberg
open Complex Set
open scoped Topology BigOperators

noncomputable section

private lemma zeta_norm_away {C : ℝ}
    (h : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖riemannZeta₁ s‖ ≤ C * (1 + ‖s‖) ^ 2)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) (hd : 1 / 2 ≤ ‖s - 1‖) :
    ‖riemannZeta s‖ ≤ 2 * C * (1 + ‖s‖) ^ 2 := by
  have hd' : 0 < ‖s - 1‖ := lt_of_lt_of_le (by norm_num) hd
  have hne := sub_ne_zero.mp (norm_pos_iff.mp hd')
  rw [riemannZeta_eq_inv_sub_mul hne, norm_mul, norm_inv]
  have hi : ‖s - 1‖⁻¹ ≤ 2 := by
    convert inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hd using 1; norm_num
  simpa only [mul_assoc] using mul_le_mul hi (h s hs) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)

private lemma zeta_local_bounds {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s : ℂ, 1 / 2 ≤ s.re → ‖riemannZeta₁ s‖ ≤ C * (1 + ‖s‖) ^ 2)
    (t : ℝ) (ht : 1 ≤ |t|) :
    let c := (1:ℂ) + line t
    let B := (1 + 128 * C) * (1 + |t|) ^ 2
    ∀ x : ℝ, 0 < x → x ≤ 1/4 →
      ‖riemannZeta (1 + (x:ℂ))‖ ≤ B / x ∧
      ‖riemannZeta (1 + (x:ℂ) + 2 * line t)‖ ≤ B ∧
      ‖riemannZeta (c + (x:ℂ)) - riemannZeta c‖ ≤ B * x := by
  dsimp only
  let c := (1:ℂ) + line t
  let T := 1 + |t|
  have hT : 1 ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT2 : 1 ≤ T^2 := one_le_pow₀ hT
  have hc : ‖c‖ ≤ T := by simpa [c,T,norm_line] using norm_add_le (1:ℂ) (line t)
  have local_data {s : ℂ} (hs : dist s c ≤ 1/2) :
      1/2 ≤ s.re ∧ 1/2 ≤ ‖s-1‖ ∧ 1 + ‖s‖ ≤ 4 * T := by
    rw [dist_eq_norm] at hs
    have hr := (abs_le.mp ((abs_re_le_norm (s-c)).trans hs)).1
    have hd := norm_add_le (c-s) (s-1)
    rw [norm_sub_rev c s, sub_add_sub_cancel] at hd
    simp only [c,add_sub_cancel_left,norm_line] at hd
    have hn := norm_add_le (s-c) c
    rw [sub_add_cancel] at hn
    simp only [c,sub_re,add_re,one_re,line_re,add_zero] at hr
    exact ⟨by linarith,by linarith,by linarith⟩
  have local_norm {s : ℂ} (hs : dist s c ≤ 1/2) :
      ‖riemannZeta s‖ ≤ 32 * C * T ^ 2 := by
    obtain ⟨hr,hd,hsize⟩ := local_data hs
    calc
      _ ≤ 2*C*(1+‖s‖)^2 := zeta_norm_away h hr hd
      _ ≤ 2*C*(4*T)^2 := by gcongr
      _ = _ := by ring
  have local_diff {s : ℂ} (hs : dist s c ≤ 1/2) : DifferentiableAt ℂ riemannZeta s := by
    apply differentiableAt_riemannZeta
    intro he
    have := (local_data hs).2.1
    norm_num [he] at this
  have derivative {s : ℂ} (hs : dist s c ≤ 1/4) :
      ‖deriv riemannZeta s‖ ≤ 128*C*T^2 := by
    have inside {w : ℂ} (hw : dist w s ≤ 1/4) : dist w c ≤ 1/2 :=
      (dist_triangle w s c).trans (by linarith)
    have hd : DiffContOnCl ℂ riemannZeta (Metric.ball s (1/4)) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball s (by norm_num : (1/4:ℝ) ≠ 0)]
      exact fun w hw => (local_diff (inside hw)).differentiableWithinAt
    have H := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0:ℝ)<1/4)
      hd (fun w hw => local_norm (inside (le_of_eq (Metric.mem_sphere.mp hw))))
    linarith
  intro x hx hx'
  have hxn : ‖(x:ℂ)‖ = x := by simp [Real.norm_eq_abs,abs_of_pos hx]
  have xr : 1/2 ≤ (1+(x:ℂ)).re := by simp; linarith
  have hne : (1+(x:ℂ)) ≠ 1 := by simpa using hx.ne'
  have xnorm : 1+‖1+(x:ℂ)‖ ≤ 4*T := by
    have H := norm_add_le (1:ℂ) (x:ℂ)
    rw [norm_one,hxn] at H
    linarith
  constructor
  · rw [riemannZeta_eq_inv_sub_mul hne,norm_mul,norm_inv,add_sub_cancel_left,hxn]
    apply (le_div_iff₀ hx).2
    rw [mul_right_comm,inv_mul_cancel₀ hx.ne',one_mul]
    calc
      _ ≤ C * (1+‖1+(x:ℂ)‖)^2 := h _ xr
      _ ≤ C * (4*T)^2 := by gcongr
      _ ≤ (1+128*C)*T^2 := by nlinarith [mul_nonneg hC (sq_nonneg T)]
  constructor
  · let s := (1:ℂ) + x + 2 * line t
    have sr : 1/2 ≤ s.re := by simpa [s,Complex.mul_re] using xr
    have sd : 1/2 ≤ ‖s-1‖ := by
      have H := abs_im_le_norm (s-1)
      simp [s,Complex.mul_im,abs_mul] at H
      linarith
    have sz : 1+‖s‖ ≤ 4*T := by
      have H := norm_add_le (1+(x:ℂ)) (2*line t)
      rw [norm_mul,norm_line] at H
      norm_num at H
      have H' := norm_add_le (1:ℂ) (x:ℂ)
      rw [norm_one,hxn] at H'
      dsimp [s,T] at *
      linarith
    calc
      _ ≤ 2*C*(1+‖s‖)^2 := zeta_norm_away h sr sd
      _ ≤ 2*C*(4*T)^2 := by gcongr
      _ ≤ (1+128*C)*T^2 := by nlinarith [mul_nonneg hC (sq_nonneg T)]
  · have H := (convex_closedBall c (1/4:ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := riemannZeta)
      (fun w hw => local_diff (show dist w c ≤ 1/2 from (le_trans hw (by norm_num : (1/4:ℝ) ≤ 1/2))))
      (fun w hw => derivative hw) (Metric.mem_closedBall_self (by norm_num))
      (show c+(x:ℂ) ∈ Metric.closedBall c (1/4) by
        rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,hxn]; exact hx')
    rw [add_sub_cancel_left,hxn] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (by change 128*C*T^2 ≤ (1+128*C)*T^2; nlinarith [sq_nonneg T]) hx.le)

private lemma inverse_bound_of_three_four_one {b x y v d : ℝ}
    (hb : 1 ≤ b) (hx : x = (32 * b ^ 8)⁻¹)
    (hy : 0 ≤ y) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (hprod : 1 ≤ y^3 * v^4 * d)
    (hz : y ≤ b / x) (hz₂ : d ≤ b)
    {z : ℝ} (hz₀ : v ≤ z + b*x) :
    z⁻¹ ≤ 32 * b^7 := by
  have hb₀ : 0 < b := by linarith
  have hx₀ : 0 < x := by rw [hx]; positivity
  have hgt : b*x < z := by
    by_contra! hsmall
    have hfour : v ≤ 2*b*x := by linarith
    have h : y^3 * v^4 * d ≤ (b/x)^3 * (2*b*x)^4 * b := by gcongr
    have heq : (b/x)^3 * (2*b*x)^4 * b = 1/2 := by
      rw [hx]
      field_simp
      ring
    linarith
  convert inv_anti₀ (mul_pos hb₀ hx₀) hgt.le using 1
  rw [hx]
  field_simp

/-- A polynomial reciprocal bound suffices for transferring the height aspect in
Proposition 3.5. The large heights use de la Vallée Poussin's product inequality. -/
theorem norm_inv_riemannZeta_one_line :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, t ≠ 0 →
      ‖(riemannZeta (1 + line t))⁻¹‖ ≤ K * (1 + |t|) ^ (14:ℕ) := by
  obtain ⟨C,hC,h⟩ := norm_riemannZeta₁_le_right_halfplane (by norm_num : (0:ℝ) < 1/2)
  let H := 1 + 128*C
  have hH : 1 ≤ H := by dsimp [H]; linarith
  let compactInv := fun t : ℝ => (riemannZeta₁ (1 + line t))⁻¹
  have hline : Continuous line := by
    have he : line = fun t : ℝ => (t:ℂ) * I := by
      funext t
      apply Complex.ext <;> simp [line]
    rw [he]
    fun_prop
  have hne (t : ℝ) : riemannZeta₁ (1 + line t) ≠ 0 := by
    by_cases hz : t = 0
    · simp [hz]
    have hn : (1:ℂ) + line t ≠ 1 := by
      intro he
      have := congrArg Complex.im he
      simp at this
      exact hz this
    have hh := riemannZeta_ne_zero_of_one_le_re (s := 1 + line t) (by simp)
    rw [riemannZeta_eq_inv_sub_mul hn] at hh
    exact (mul_ne_zero_iff.mp hh).2
  have hcont : Continuous compactInv :=
    (differentiable_riemannZeta₁.continuous.comp (continuous_const.add hline)).inv₀ hne
  obtain ⟨J,hJ⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image hcont.norm.continuousOn
  refine ⟨max (32*H^7) J,lt_of_lt_of_le (by dsimp [H]; positivity) (le_max_left _ _),fun t ht => ?_⟩
  have hT : 1 ≤ 1+|t| := by linarith [abs_nonneg t]
  by_cases hlarge : 1 ≤ |t|
  · let B := H * (1+|t|)^2
    have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hT)
    let x := (32 * B^8)⁻¹
    have hB₀ : 0 < B := by linarith
    have hx : 0 < x := by dsimp [x]; positivity
    have hx' : x ≤ 1/4 := by
      change (32*B^8)⁻¹ ≤ 1/4
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by nlinarith [one_le_pow₀ (n:=8) hB])
    obtain ⟨hy,hd,hder⟩ := zeta_local_bounds hC h t hlarge x hx hx'
    have hpos := (1 : DirichletCharacter ℂ 1).norm_LFunction_product_ge_one hx t
    simp only [DirichletCharacter.LFunctionTrivChar,DirichletCharacter.LFunction_modOne_eq,
      norm_mul,norm_pow] at hpos
    have he : I * (t:ℂ) = line t := by apply Complex.ext <;> simp [mul_re,mul_im]
    rw [he, mul_assoc (2:ℂ) I _, he] at hpos
    have hh : ‖riemannZeta (1+(x:ℂ)+line t)‖ ≤ ‖riemannZeta (1+line t)‖ + B*x := by
      rw [add_right_comm (1:ℂ) (x:ℂ) (line t)]
      exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add_right hder _)
    have hbnd := inverse_bound_of_three_four_one hB (show x = _ from rfl) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) hpos hy hd hh
    rw [norm_inv]
    refine hbnd.trans ?_
    calc
      32*B^7 = 32*H^7*(1+|t|)^14 := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hsmall : |t| ≤ 1 := (le_of_not_ge hlarge)
    have htI := abs_le.mp hsmall
    have hJ' : ‖compactInv t‖ ≤ J := hJ ⟨t,htI,rfl⟩
    have hn : (1:ℂ) + line t ≠ 1 := by
      intro he
      have := congrArg Complex.im he
      simp at this
      exact ht this
    rw [riemannZeta_eq_inv_sub_mul hn,mul_inv_rev,inv_inv,add_sub_cancel_left,norm_mul,norm_line]
    calc
      _ ≤ ‖compactInv t‖ := mul_le_of_le_one_right (norm_nonneg _) hsmall
      _ ≤ max (32*H^7) J := hJ'.trans (le_max_right _ _)
      _ ≤ _ := le_mul_of_one_le_right (by exact (norm_nonneg _).trans (hJ'.trans (le_max_right _ _)))
        (one_le_pow₀ hT)

theorem deletion_norms {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N : ℕ), 0 < N → ∀ u : ℂ, u.re = 1 →
      ‖zetaDeletion (2*N) u‖ ≤ K * (N:ℝ)^ε ∧
      ‖(zetaDeletion (2*N) u)⁻¹‖ ≤ K * (N:ℝ)^ε := by
  obtain ⟨c,hc,h⟩ := primeFactorProduct_lower (b := 2) hε (by norm_num)
  refine ⟨c⁻¹ * (2:ℝ)^ε, by positivity, fun N hN u hu => ?_⟩
  let M := 2*N
  have hM : 0 < M := Nat.mul_pos (by decide) hN
  have hb := h M hM M.primeFactors (fun _ hp => hp) (fun _ => (2:ℝ)⁻¹) (by simp)
  have hprod : (∏ _ ∈ M.primeFactors, (2:ℝ)) ≤ c⁻¹*(2:ℝ)^ε*(N:ℝ)^ε := by
    simp only [Finset.prod_const] at hb ⊢
    have hinv := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hM) _)) hb
    rw [inv_pow,inv_inv,mul_inv_rev,Real.rpow_neg (by positivity : (0:ℝ) ≤ M),inv_inv] at hinv
    dsimp [M] at hinv ⊢
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Nat.cast_nonneg _)] at hinv
    linarith only [hinv, show (2:ℝ)^ε*(N:ℝ)^ε*c⁻¹ = c⁻¹*2^ε*(N:ℝ)^ε by ring]
  have hfac (p : ℕ) (hp : p ∈ M.primeFactors) :
      ‖1-(p:ℂ)^(-u)‖ ≤ 2 ∧ ‖(1-(p:ℂ)^(-u))⁻¹‖ ≤ 2 := by
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hp₀ : (0:ℝ) < p := by linarith
    have hn : ‖(p:ℂ)^(-u)‖ ≤ (2:ℝ)⁻¹ := by
      rw [← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hp₀,neg_re,hu,Real.rpow_neg_one]
      exact inv_anti₀ (by norm_num) hp₂
    constructor
    · have H := norm_sub_le (1:ℂ) ((p:ℂ)^(-u))
      rw [norm_one] at H
      linarith
    · have H := norm_sub_norm_le (1:ℂ) ((p:ℂ)^(-u))
      rw [norm_one] at H
      have hlow : 1/2 ≤ ‖1-(p:ℂ)^(-u)‖ := by linarith
      rw [norm_inv]
      convert inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hlow using 1; norm_num
  constructor
  · change ‖∏ p ∈ M.primeFactors, (1-(p:ℂ)^(-u))‖ ≤ _
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => (hfac p hp).1)).trans hprod
  · change ‖(∏ p ∈ M.primeFactors, (1-(p:ℂ)^(-u)))⁻¹‖ ≤ _
    rw [← Finset.prod_inv_distrib,norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => (hfac p hp).2)).trans hprod

/-- Both zeta estimates (including finite Euler omissions), uniformly in the conductor. -/
theorem incompleteZeta_line_bounds {ι : Type*} (N : ι → ℕ) (hN : ∀ i, 0 < N i) :
    ZetaBounds (fun i => (N i:ℝ))
      (fun i t => incompleteZeta (2*N i) (1+line (2*t))) := by
  refine ⟨fun i t _ => incompleteZeta_ne_zero _ (by simp), ?_, ?_⟩
  · intro ε hε
    obtain ⟨K,hK,hdel⟩ := deletion_norms hε
    obtain ⟨C,hC,hζ⟩ := norm_riemannZeta₁_le_right_halfplane (by norm_num : (0:ℝ)<1)
    refine ⟨4*K*(C+1),2,by positivity,by norm_num,fun i t ht => ?_⟩
    let s := (1:ℂ)+line (2*t)
    have hsr : s.re = 1 := by simp [s]
    have hne : s ≠ 1 := by
      intro he
      have h0 := congrArg Complex.im he
      simp [s,ht] at h0
    have hsn : ‖s-1‖ = 2*|t| := by simp [s,norm_line,abs_mul]
    have hz : |t| *‖riemannZeta s‖ = ‖riemannZeta₁ s‖/2 := by
      rw [riemannZeta_eq_inv_sub_mul hne,norm_mul,norm_inv,hsn]
      field_simp [abs_ne_zero.mpr ht]
    have hsize : 1+‖s‖ ≤ 2*(1+|t|) := by
      have H := norm_add_le (1:ℂ) (line (2*t))
      simp [norm_line,abs_mul] at H
      dsimp [s]
      linarith
    have half : |t| *‖riemannZeta s‖ ≤ (4*(C+1))*(1+|t|)^2 := by
      rw [hz]
      have hz' := hζ s hsr.ge
      have hu : C*(1+‖s‖)^2 ≤ C*(2*(1+|t|))^2 := by gcongr
      nlinarith [sq_nonneg (1+|t|), mul_nonneg hC (sq_nonneg (1+|t|))]
    change |t| *‖zetaDeletion (2*N i) s * riemannZeta s‖ ≤ _
    rw [norm_mul,mul_left_comm,Real.rpow_two]
    calc
      _ ≤ (K*(N i:ℝ)^ε)*((4*(C+1))*(1+|t|)^2) :=
        mul_le_mul (hdel _ (hN i) s hsr).1 half (by positivity) (by positivity)
      _ = _ := by ring
  · intro ε hε
    obtain ⟨K,hK,hdel⟩ := deletion_norms hε
    obtain ⟨C,hC,hζ⟩ := norm_inv_riemannZeta_one_line
    refine ⟨C*K*2^14,14,by positivity,by norm_num,fun i t ht => ?_⟩
    let s := (1:ℂ)+line (2*t)
    have hsr : s.re = 1 := by simp [s]
    have hz := hζ (2*t) (mul_ne_zero (by norm_num) ht)
    have hT : 1+|2*t| ≤ 2*(1+|t|) := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
    change ‖(zetaDeletion (2*N i) s * riemannZeta s)⁻¹‖ ≤ _
    rw [mul_inv_rev,norm_mul,show (14:ℝ) = ((14:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    calc
      _ ≤ (C*(2*(1+|t|))^14)*(K*(N i:ℝ)^ε) :=
        mul_le_mul (hz.trans (by gcongr)) (hdel _ (hN i) s hsr).2 (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- The actual curves' Proposition 3.5 with the factorization, central vanishing,
and both one-line zeta estimates supplied by the project. -/
theorem actual_proposition3_5 {I : CurveInvariants} (D : DoubleDirichlet I) (θ : ℝ)
    (S : StripInputs (fun E => (I.conductor E:ℝ))
      (fun E z => D.Z E (1/2) (1/2+z)) θ) :
    LineBound (fun E => (I.conductor E:ℝ)) (fun E z => D.Z E (1/2) (1/2+z)) θ ↔
    LineBound (fun E => (I.conductor E:ℝ)) (fun E z => actualRankinContinuation D E (1/2+z)) θ := by
  apply proposition3_5 (fun i => by exact_mod_cast I.conductor_pos i)
    (incompleteZeta_line_bounds I.conductor I.conductor_pos) S
  · intro E t ht
    have he : 2*((1/2:ℂ)+line t) = 1+line (2*t) := by
      apply Complex.ext <;> simp [mul_re,mul_im]
    have hn : 2*((1/2:ℂ)+line t) ≠ 1 := by
      rw [he]
      intro h
      have := congrArg Complex.im h
      simp [ht] at this
    rw [← he]
    exact centralSlice_eq_zeta_mul_actualRankinContinuation D E hn (by simp)
  · intro E
    simpa using actualRankinContinuation_center D E

end
end AbcLFunctions.RankinSelberg

