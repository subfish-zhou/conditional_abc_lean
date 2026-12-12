import AbcLFunctions.WatkinsEulerSign


namespace AbcLFunctions
open Filter Complex Set
open scoped Topology
noncomputable section

/-- For any prescribed logarithmic loss, the sum of the ramified local
logarithmic derivatives is bounded by that loss plus an absolute constant. -/
theorem primeFactors_log_over_sub_one (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, m ≠ 0 →
      ∑ p ∈ m.primeFactors, (d:ℝ)*Real.log p/(p-1) ≤ C+ε*Real.log m := by
  obtain ⟨K,hK⟩ := exists_nat_gt ((d:ℝ)/ε+1)
  let f (p : ℕ) := (d:ℝ)*Real.log p/(p-1)
  let S := (Finset.range K).filter Nat.Prime
  refine ⟨∑ p ∈ S, f p,Finset.sum_nonneg (fun p hp => ?_),fun m hm => ?_⟩
  · have h : (1:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h)) (sub_nonneg.mpr h)
  have hlog (p : ℕ) (hp : p.Prime) : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hsum : ∑ p ∈ m.primeFactors, Real.log p ≤ Real.log m := by
    rw [← Real.log_prod (fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    apply Real.log_le_log (Finset.prod_pos (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos))
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)
  have htail : ∀ p ∈ m.primeFactors, p ∉ S → f p ≤ ε*Real.log p := by
    intro p hp h
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hk : K ≤ p := by simpa [S,hprime] using h
    have hp' : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    apply (div_le_iff₀ (sub_pos.mpr hp')).mpr
    have h1 : (d:ℝ)/ε ≤ p-1 := by linarith [show (K:ℝ) ≤ p by exact_mod_cast hk]
    have hd := (div_le_iff₀ hε).mp h1
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (hlog p hprime)]
  calc
    ∑ p ∈ m.primeFactors, f p =
      ∑ p ∈ m.primeFactors ∩ S, f p + ∑ p ∈ m.primeFactors \ S, f p := by
        rw [← Finset.sum_union (Finset.disjoint_iff_ne.mpr (by
          intro a ha b hb hab
          exact (Finset.mem_sdiff.mp hb).2 (hab ▸ (Finset.mem_inter.mp ha).2)))]
        congr 1
        ext p
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        tauto
    _ ≤ ∑ p ∈ S, f p + ∑ p ∈ m.primeFactors \ S, ε*Real.log p := by
      apply add_le_add
      · apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        intro p hp _
        have hl : (1:ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le
        exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hl)) (sub_nonneg.mpr hl)
      · exact Finset.sum_le_sum (fun p hp => htail p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
    _ ≤ ∑ p ∈ S, f p + ε*Real.log m := by
      apply add_le_add_right
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hε.le
      exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun p hp _ => hlog p (Nat.prime_of_mem_primeFactors hp))).trans hsum


private theorem omitted_prime_derivative (p : ℕ) (hp : p.Prime) (d : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    let f := fun s : ℂ => (1-(p:ℂ)^(-s))^d
    f σ ≠ 0 ∧ DifferentiableAt ℂ f σ ∧ (logDeriv f (σ:ℂ)).re ≤ (d:ℝ)*Real.log p/(p-1) := by
  let l := Real.log (p:ℝ)
  let P := (p:ℝ)^σ
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : 0 < (p:ℝ) := zero_lt_one.trans hp'
  have hl : 0 ≤ l := Real.log_nonneg hp'.le
  have hP : (p:ℝ) ≤ P := by
    rw [← Real.rpow_one (p:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hp'.le hσ.le
  have hP' := hp'.trans_le hP
  have hPn := (zero_lt_one.trans hP').ne'
  have hne : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let f (s : ℂ) := 1-Complex.exp (-(l:ℂ)*s)
  have he (s : ℂ) : 1-(p:ℂ)^(-s) = f s := by
    rw [Complex.cpow_def_of_ne_zero hne,← Complex.ofReal_natCast,← Complex.ofReal_log hpos.le]
    simp [f,l]
  have hval : Complex.exp (-(l:ℂ)*(σ:ℂ)) = ((P⁻¹:ℝ):ℂ) := by
    rw [show -(l:ℂ)*(σ:ℂ) = -((l*σ:ℝ):ℂ) by push_cast; ring,Complex.exp_neg,← Complex.ofReal_exp,
      ← Real.rpow_def_of_pos hpos]
    simp [P]
  have hv : f σ = ((1-P⁻¹:ℝ):ℂ) := by dsimp only [f]; rw [hval,Complex.ofReal_sub,Complex.ofReal_one]
  have hn : f σ ≠ 0 := by rw [hv]; exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ hP')).ne'
  have hd : HasDerivAt f (((l:ℂ)*((P⁻¹:ℝ):ℂ))) (σ:ℂ) := by
    have h := (((hasDerivAt_id (σ:ℂ)).const_mul (-(l:ℂ))).cexp).const_sub 1
    change HasDerivAt f (-(Complex.exp (-(l:ℂ)*(σ:ℂ)) * (-(l:ℂ)*1))) (σ:ℂ) at h
    rw [hval,mul_one,mul_neg,neg_neg,mul_comm] at h
    exact h
  simp only [he]
  refine ⟨pow_ne_zero _ hn,hd.differentiableAt.pow _,?_⟩
  rw [logDeriv_fun_pow hd.differentiableAt, logDeriv_apply, hd.deriv, hv]
  change (((d:ℂ)*((l:ℂ)*(P⁻¹:ℝ)/(1-P⁻¹:ℝ)))).re ≤ _
  push_cast
  have hreal : (d:ℂ)*((l:ℂ)*((P:ℂ)⁻¹)/(1-(P:ℂ)⁻¹)) = (((d:ℝ)*l/(P-1):ℝ):ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hPn,sub_ne_zero.mpr (show (P:ℂ) ≠ 1 by exact_mod_cast hP'.ne')]
  rw [hreal,Complex.ofReal_re]
  exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hl) (sub_pos.mpr hp') (by linarith)

private theorem supplement_trace (R : List ℂ) (d : ℕ) (h : R.length ≤ d)
    (hn : ∀ r ∈ R, ‖r‖ ≤ 1) (k : ℕ) :
    0 ≤ ((R ++ List.replicate d (1:ℂ)).map fun r => r^k).sum.re := by
  have hl : -((R.length:ℕ):ℝ) ≤ (R.map fun r => r^k).sum.re := by
    induction R with
    | nil => simp
    | cons r R ih =>
      have hr : -(1:ℝ) ≤ (r^k).re := by
        have hnorm : ‖r^k‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hn _ List.mem_cons_self)
        exact (neg_le_neg hnorm).trans (abs_le.mp (Complex.abs_re_le_norm (r^k))).1
      have hrest := ih (Nat.le_of_succ_le h) (fun a ha => hn a (List.mem_cons_of_mem _ ha))
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one,List.map_cons,List.sum_cons,Complex.add_re]
      linarith
  simp only [List.map_append,List.sum_append,List.map_replicate,one_pow,List.sum_replicate,nsmul_eq_mul,
    mul_one,Complex.add_re,Complex.natCast_re]
  linarith [show (R.length:ℝ) ≤ d by exact_mod_cast h]

/-- Keeping good-prime trace positivity and bounding the degrees and weights
at all other primes quantitatively bounds the real logarithmic derivative. -/
theorem logDeriv_le_of_good_prime_traces (roots : ℕ → List ℂ) (d m : ℕ)
    (hR : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1)
    (hd : ∀ p ∈ m.primeFactors, (roots p).length ≤ d)
    (ht : ∀ p, p.Prime → p ∉ m.primeFactors → ∀ k : ℕ, 0 ≤ ((roots p).map fun r => r^k).sum.re)
    {F : ℂ → ℂ} (hprod : ∀ x : ℝ, 1<x → HasProd
      (fun p : Nat.Primes => symmetricSquareEulerFactor roots p (x:ℂ)) (F (x:ℂ)))
    {σ : ℝ} (hσ : 1<σ) :
    (logDeriv F (σ:ℂ)).re ≤ ∑ p ∈ m.primeFactors, (d:ℝ)*Real.log p/(p-1) := by
  classical
  let T : Finset Nat.Primes := m.primeFactors.subtype Nat.Prime
  let A (p : ℕ) (s : ℂ) := (1-(p:ℂ)^(-s))^d
  let B := ∏ p ∈ T, A p.val
  let R (p : ℕ) := if p ∈ m.primeFactors then roots p ++ List.replicate d (1:ℂ) else roots p
  have ha (p : Nat.Primes) := omitted_prime_derivative p.val p.property d hσ
  have hB₀ : B (σ:ℂ) ≠ 0 := by simpa only [B,Finset.prod_apply] using Finset.prod_ne_zero_iff.mpr (fun p (_ : p ∈ T) => (ha p).1)
  have hB : DifferentiableAt ℂ B (σ:ℂ) := DifferentiableAt.finsetProd (fun p (_ : p ∈ T) => (ha p).2.1)
  have hcap : (logDeriv B (σ:ℂ)).re ≤ ∑ p ∈ m.primeFactors, (d:ℝ)*Real.log p/(p-1) := by
    dsimp only [B]
    rw [logDeriv_prod (s := T) (f := fun p : Nat.Primes => A p.val) (fun p _ => (ha p).1) (fun p _ => (ha p).2.1),Complex.re_sum]
    refine (Finset.sum_le_sum (fun p _ => (ha p).2.2)).trans_eq ?_
    let g := fun p : ℕ => (d:ℝ)*Real.log p/(p-1)
    change (∑ p ∈ m.primeFactors.subtype Nat.Prime, g p.val) = ∑ p ∈ m.primeFactors, g p
    rw [Finset.sum_subtype_eq_sum_filter]
    congr 1
    exact Finset.filter_true_of_mem fun p hp => Nat.prime_of_mem_primeFactors hp
  by_cases hF₀ : F (σ:ℂ) = 0
  · rw [logDeriv_apply,hF₀,div_zero,Complex.zero_re]
    exact Finset.sum_nonneg (fun p hp => by
      have hh := Nat.prime_of_mem_primeFactors hp
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hh.one_le))) (sub_nonneg.mpr (by exact_mod_cast hh.one_le)))
  by_cases hF : DifferentiableAt ℂ F (σ:ℂ)
  swap
  · rw [logDeriv_eq_zero_of_not_differentiableAt _ _ hF,Complex.zero_re]
    exact Finset.sum_nonneg (fun p hp => by
      have hh := Nat.prime_of_mem_primeFactors hp
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hh.one_le))) (sub_nonneg.mpr (by exact_mod_cast hh.one_le)))
  have hpos : (logDeriv (F/B) (σ:ℂ)).re ≤ 0 := by
    apply watkins_logDeriv_nonpos_of_prime_traces R _ _ _ hσ
    · intro p hp a h
      dsimp [R] at h
      split at h
      · rcases List.mem_append.mp h with h₁ | h₁
        · exact hR p hp a h₁
        · simp_all
      · exact hR p hp a h
    · intro p hp k
      dsimp only [R]
      split_ifs with h
      · exact supplement_trace _ _ (hd p h) (hR p hp) k
      · exact ht p hp h k
    · intro x hx
      let U (p : Nat.Primes) := if p ∈ T then (A p.val (x:ℂ))⁻¹ else 1
      have hU : HasProd U ((B (x:ℂ))⁻¹) := by
        have h : HasProd U (∏ p ∈ T, U p) := hasProd_prod_of_ne_finset_one (s := T) (f := U) (fun p hp => ite_eq_right hp)
        convert h using 1
        simp only [B,Finset.prod_apply]
        rw [← Finset.prod_inv_distrib]
        exact Finset.prod_congr rfl (fun p hp => (ite_eq_left hp).symm)
      convert (hprod x hx).mul hU using 1
      · funext p
        by_cases h : (p:ℕ) ∈ m.primeFactors
        · have hp : p ∈ T := Finset.mem_subtype.mpr h
          simp only [symmetricSquareEulerFactor,R,ite_eq_left h,U,ite_eq_left hp,A,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,one_mul,inv_pow]
        · have hp : p ∉ T := fun hh => h (Finset.mem_subtype.mp hh)
          simp only [symmetricSquareEulerFactor,R,ite_eq_right h,U,ite_eq_right hp,mul_one]
      · rfl
  rw [logDeriv_div _ hF₀ hB₀ hF hB,Complex.sub_re] at hpos
  linarith


/-- The uniform error at the bad primes is a small fraction of log Q whenever
the bad support divides a fixed multiple of Q and Q is sufficiently large. -/
theorem good_prime_traces_eventual_logDeriv_bound (d : ℕ) (K δ : ℝ) (hK : 0<K) (hδ : 0<δ) :
    ∃ Q₀ : ℝ, ∀ Q : ℝ, Q₀ ≤ Q → ∀ m : ℕ, m ≠ 0 → (m:ℝ) ≤ K*Q →
      ∀ roots : ℕ → List ℂ, (∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1) →
      (∀ p ∈ m.primeFactors, (roots p).length ≤ d) →
      (∀ p, p.Prime → p ∉ m.primeFactors → ∀ k : ℕ, 0 ≤ ((roots p).map fun r => r^k).sum.re) →
      ∀ F : ℂ → ℂ, (∀ x : ℝ, 1<x → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor roots p (x:ℂ)) (F (x:ℂ))) →
      ∀ σ : ℝ, 1<σ → (logDeriv F (σ:ℂ)).re ≤ δ*Real.log Q := by
  let ε := δ/2
  have hε : 0<ε := half_pos hδ
  obtain ⟨C,_,hC⟩ := primeFactors_log_over_sub_one d ε hε
  refine ⟨Real.exp ((C+ε*Real.log K)/ε),fun Q hQ m hm hb R hn hd ht F hF σ hσ => ?_⟩
  have hQ' := (Real.exp_pos _).trans_le hQ
  have hlog := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hb
  rw [Real.log_mul hK.ne' hQ'.ne'] at hlog
  have hconst := Real.log_le_log (Real.exp_pos _) hQ
  rw [Real.log_exp] at hconst
  have hc := (div_le_iff₀ hε).mp hconst
  have heps := mul_le_mul_of_nonneg_left hlog hε.le
  have h := (logDeriv_le_of_good_prime_traces R d m hn hd ht hF hσ).trans (hC m hm)
  dsimp only [ε] at hc heps h
  linarith

end
end AbcLFunctions

