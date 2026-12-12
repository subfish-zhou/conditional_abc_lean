import PaperLib.NumberTheory.ModularForms.SymmetricPowerPillar

open Complex Set HeckeRing.GL2 UpperHalfPlane TauCeti.LFunctions
open HeckeRing.GL2.Newform
noncomputable section

private theorem continuous_digamma_pos {z : ℂ} (hz : 0 < z.re) :
    ContinuousAt Complex.digamma z := by
  have hp (w : ℂ) (hw : 0 < w.re) : ∀ n : ℕ, w ≠ -(n:ℂ) := by
    intro n he
    simp only [he, neg_re, natCast_re] at hw
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd : DifferentiableOn ℂ Gamma {w : ℂ | 0 < w.re} :=
    fun w hw => (differentiableAt_Gamma w (hp w hw)).differentiableWithinAt
  have ha := hd.analyticOnNhd (isOpen_lt continuous_const continuous_re) z hz
  exact ha.deriv.continuousAt.div ha.continuousAt (Gamma_ne_zero (hp z hz))

private def fourthArchimedean (x : ℝ) :=
  (Complex.digamma ((x:ℂ)/2)).re/2 - Real.log Real.pi/2 +
    ((Complex.digamma ((x:ℂ)+1)).re + (Complex.digamma ((x:ℂ)+2)).re -
      2*Real.log (2*Real.pi))

private theorem fourthArchimedean_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc (1:ℝ) 2, fourthArchimedean x ≤ K := by
  have hc : ContinuousOn fourthArchimedean (Icc 1 2) := by
    intro x hx
    have hp : 0 < x := zero_lt_one.trans_le hx.1
    have h₀ := continuous_digamma_pos (z := (x:ℂ)/2) (by simpa using half_pos hp)
    have h₁ := continuous_digamma_pos (z := (x:ℂ)+1) (by simp; linarith)
    have h₂ := continuous_digamma_pos (z := (x:ℂ)+2) (by simp; linarith)
    apply ContinuousAt.continuousWithinAt
    have dig (g : ℝ → ℂ) (hg : ContinuousAt g x) (hψ : ContinuousAt Complex.digamma (g x)) :
        ContinuousAt (fun y => (Complex.digamma (g y)).re) x :=
      Filter.Tendsto.comp (g := Complex.re) (f := Complex.digamma ∘ g)
        continuous_re.continuousAt (Filter.Tendsto.comp (g := Complex.digamma) (f := g) hψ hg)
    have c₀ : ContinuousAt (fun y : ℝ => (Complex.digamma ((y:ℂ)/2)).re) x :=
      dig (fun y => (y:ℂ)/2) (by fun_prop) h₀
    have c₁ : ContinuousAt (fun y : ℝ => (Complex.digamma ((y:ℂ)+1)).re) x :=
      dig (fun y => (y:ℂ)+1) (by fun_prop) h₁
    have c₂ : ContinuousAt (fun y : ℝ => (Complex.digamma ((y:ℂ)+2)).re) x :=
      dig (fun y => (y:ℂ)+2) (by fun_prop) h₂
    exact ((c₀.div_const 2).sub continuousAt_const).add ((c₁.add c₂).sub continuousAt_const)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hc).bddAbove
  exact ⟨max 0 K,le_max_left ..,fun x hx => (hK (mem_image_of_mem _ hx)).trans (le_max_right ..)⟩

/-- The constant in the fourth-power logarithmic derivative bound is
independent of the squarefree level and of the normalized weight-two newform. -/
theorem squarefreeNewform_fourth_logDeriv :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N], Squarefree N →
      ∀ f : Newform N 2, f.χ = 1 → ∀ x ∈ Ioc (1:ℝ) 2,
        -(logDeriv (LSeries (f.symmPowerCoeff 4)) (x:ℂ)).re ≤ K + 2*Real.log N := by
  obtain ⟨K,hK,harch⟩ := fourthArchimedean_bound
  refine ⟨K,hK, fun N _ hN f hχ x hx => ?_⟩
  have hfour : 1 ≤ 4 := by decide
  have hk : (2:ℤ) ≤ 2 := le_rfl
  have hev : Even (2:ℤ) := even_two
  let D := f.symmPowerLData 4
  have hM := f.symmPowerLData_hasMeromorphicContinuation hN hk hev hχ hfour
  have he := f.symmPowerLData_entireCompletion_eq_completed hN hk hev hχ hfour
  have hne : ∃ z : ℂ, D.entireCompletion z ≠ 0 :=
    ⟨2, by rw [show D.entireCompletion = D.completed from he]
           exact f.symmPowerLData_completed_two_ne_zero hN hk hev hχ hfour⟩
  have hz (r : D.completedZeroSupport) : (r:ℂ).re ≤ 1 := by
    have H := (AnalyticLFunctionData.mem_completedZeroSupport_iff hM hne).mp r.property
    rw [he] at H
    exact (f.symmPowerLData_zero_mem_strip hN hk hev hχ hfour _ H).2
  have hsum : 0 ≤ ∑' r : D.completedZeroSupport,
      (D.completedZeroMult r:ℝ)*(((x:ℂ)-(r:ℂ))⁻¹).re := by
    apply tsum_nonneg
    intro r
    apply mul_nonneg (Nat.cast_nonneg _)
    rw [Complex.inv_re,sub_re,ofReal_re]
    exact div_nonneg (by linarith [hz r,hx.1]) (normSq_nonneg _)
  have H := f.neg_re_logDeriv_LSeries_symmPowerCoeff_four_eq_tsum hN hk hev hχ
    (s := (x:ℂ)) hx.1
  norm_num only [Int.cast_ofNat,show (2:ℂ)-1=1 by norm_num,mul_one] at H
  change _ = 2*Real.log N + fourthArchimedean x - _ at H
  linarith [harch x ⟨hx.1.le,hx.2⟩]

private def fourthRow (a b : ℂ) : List ℂ := [a^4,a^3*b,a^2*b^2,a*b^3,b^4]

private theorem local_fourth (a b u : ℂ) :
    (symmPowerLocalFactor 4 {a,b} u)⁻¹ =
      ((fourthRow a b).map fun r => (1-r*u)⁻¹).prod := by
  rw [symmPowerLocalFactor_pair]
  norm_num [fourthRow,Finset.prod_range_succ,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]

private theorem local_fourth_unit (a b u : ℂ) (hab : a*b=1) :
    ((fourthRow a b).map fun r => (1-r*u)⁻¹).prod =
      (([1,a^2,b^2,(a^2)^2,(b^2)^2]:List ℂ).map fun r => (1-r*u)⁻¹).prod := by
  have h₃ : a^3*b = a^2 := by calc
    _ = a^2*(a*b) := by ring
    _ = _ := by rw [hab,mul_one]
  have h₂ : a^2*b^2 = 1 := by rw [← mul_pow,hab,one_pow]
  have h₁ : a*b^3 = b^2 := by calc
    _ = (a*b)*b^2 := by ring
    _ = _ := by rw [hab,one_mul]
  simp [fourthRow,h₃,h₂,h₁,← pow_mul,mul_comm,mul_left_comm]

/-- Express the upstream Euler product using ordinary lists of complex roots,
so a consuming project can compare its own Satake parameters at good primes. -/
theorem squarefreeNewform_fourth_data :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) [NeZero N], Squarefree N → ∀ f : Newform N 2,
      f.χ = 1 → ∀ a b : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → p.Coprime (2*N) →
        (Real.sqrt p:ℂ)*(a p+b p) = (qExpansion 1 f.toCuspForm).coeff p ∧ a p*b p=1) →
      ∃ (R : ℕ → List ℂ) (G : ℂ → ℂ),
        (∀ p, p.Prime → (R p).length ≤ 5) ∧
        (∀ p, p.Prime → ∀ r ∈ R p, ‖r‖ ≤ 1) ∧
        (∀ p : Nat.Primes, (p:ℕ).Coprime (2*N) → ∀ u : ℂ,
          ((R p).map fun r => (1-r*u)⁻¹).prod =
          (([1,(a p)^2,(b p)^2,((a p)^2)^2,((b p)^2)^2]:List ℂ).map fun r => (1-r*u)⁻¹).prod) ∧
        (∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
          ((R p).map fun r => (1-r*(p:ℂ)^(-s))⁻¹).prod) (G s)) ∧
        ∀ x ∈ Ioc (1:ℝ) 2, -(logDeriv G (x:ℂ)).re ≤ K+2*Real.log N := by
  classical
  obtain ⟨K,hK,H⟩ := squarefreeNewform_fourth_logDeriv
  refine ⟨K,hK,fun N _ hN f hχ a b hgood => ?_⟩
  choose A B hAB using f.exists_unitarySatakeParameters_eq_pair
  let R p := fourthRow (A p) (B p)
  refine ⟨R,LSeries (f.symmPowerCoeff 4),fun _ _ => by simp [R,fourthRow],?_,?_,?_,H N hN f hχ⟩
  · intro p hp r hr
    have hb (c : ℂ) (hc : c ∈ f.unitarySatakeParameters p) :=
      f.norm_mem_unitarySatakeParameters_le_one_of_two_le (by decide) hp hc
    have hA : ‖A p‖ ≤ 1 := hb _ (by rw [hAB]; simp)
    have hB : ‖B p‖ ≤ 1 := hb _ (by rw [hAB]; simp)
    simp only [R,fourthRow,List.mem_cons,List.not_mem_nil,or_false] at hr
    have A₁ (j : ℕ) : ‖A p‖^j ≤ 1 := pow_le_one₀ (norm_nonneg (A p)) hA
    have B₁ (j : ℕ) : ‖B p‖^j ≤ 1 := pow_le_one₀ (norm_nonneg (B p)) hB
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp only [norm_pow,norm_mul]
    · exact A₁ 4
    · exact (mul_le_of_le_one_left (norm_nonneg _) (A₁ 3)).trans hB
    · exact (mul_le_of_le_one_left (sq_nonneg _) (A₁ 2)).trans (B₁ 2)
    · exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) 3) hA).trans (B₁ 3)
    · exact B₁ 4
  · intro p hc u
    obtain ⟨hs,hp⟩ := hgood p p.property hc
    have pair : f.unitarySatakeParameters p = {a p,b p} := by
      apply (f.unitarySatakeParameters_eq_pair_iff p.property.ne_zero).mpr
      constructor
      · norm_num only [Int.cast_ofNat,show (2:ℝ)-1=1 by norm_num, ← Real.sqrt_eq_rpow]
        apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos)).ne')).mpr
        simpa only [mul_comm] using hs
      · rw [hp,f.dirichletLift_apply_of_coprime ((Nat.coprime_mul_iff_right.mp hc).2),hχ]
        rfl
    change ((fourthRow (A p) (B p)).map _).prod = _
    rw [← local_fourth,← hAB p,pair,local_fourth,local_fourth_unit _ _ _ hp]
  · intro s hs
    convert f.LSeries_eulerProduct_hasProd_symmPowerCoeff_of_two_le (by decide) 4 hs using 1
    funext p
    rw [hAB,local_fourth]

#print axioms squarefreeNewform_fourth_data
end
