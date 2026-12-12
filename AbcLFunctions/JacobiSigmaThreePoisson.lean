import AbcLFunctions.JacobiCoprimePoisson

namespace AbcLFunctions.HeathBrown
open Finset ArithmeticFunction DirichletSide
open scoped FourierTransform SchwartzMap
noncomputable section

/-- The Poisson expansion in Heath–Brown §5 of the inner sum in (12) after
removing the column gcd. The puncture is justified by q > 1. -/
theorem sigmaThree_coprime_poisson {q k : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (hq1 : 1<q) (hk : 0<k) (W : 𝓢(ℝ,ℂ)) {M : ℝ} (hM : 0<M) :
    (∑' m : ℤ, if k.Coprime m.natAbs then (jacobiSym m q:ℂ)*W ((m:ℝ)/M) else 0) =
      ∑ e∈k.divisors,(moebius e:ℂ)*(jacobiSym e q:ℂ)*
        (((M/e)/q:ℝ):ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
        ∑' h : ℤ,if h=0 then 0 else (𝓕 W) ((h:ℝ)*(M/e)/q)*(jacobiSym h q:ℂ) := by
  let f (m : ℤ) := (jacobiSym m q:ℂ)*W ((m:ℝ)/M)
  let u (d : ℕ) (m : ℤ) := if (d:ℤ) ∣ m then f m else 0
  have hu (d : ℕ) : Summable (u d) := by
    apply Summable.of_norm
    apply (schwartz_summable_scaled_lattice W hM).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro m
    dsimp only [u,f]
    split_ifs
    · rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rcases jacobiSym.trichotomy m q with e|e|e <;> rw [e] <;> norm_num
    · simp
  calc
    _ = ∑' m : ℤ,∑ d∈k.divisors,(moebius d:ℂ)*u d m := by
      apply tsum_congr
      intro m
      have hj := congrArg (fun z : ℂ => z*f m) (coprime_mobius k hk.ne' m)
      simpa only [f,u,sum_mul,ite_mul,mul_ite,zero_mul,one_mul,mul_zero] using hj.symm
    _ = ∑ d∈k.divisors,(moebius d:ℂ)*∑' m : ℤ,u d m := by
      rw [Summable.tsum_finsetSum (fun d _ => (hu d).mul_left (moebius d:ℂ))]
      simp only [tsum_mul_left]
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      have hp := Nat.pos_of_mem_divisors hd
      have hlat := (mul_right_injective₀ (Int.natCast_ne_zero.mpr hp.ne')).tsum_eq
        (f:=u d) (by
          intro n hn
          have hdiv : (d:ℤ) ∣ n := by
            by_contra hh
            exact hn (ite_eq_right hh)
          obtain ⟨m,hm⟩ := hdiv
          exact ⟨m,hm.symm⟩)
      have harg (m : ℤ) : (d:ℝ)*m/M = m/(M/d) := by field_simp
      rw [←hlat]
      simp only [u,f,dvd_mul_right,ite_true,Int.cast_mul,jacobiSym.mul_left,
        Int.cast_natCast,harg,mul_assoc,tsum_mul_left]
      rw [heathBrown_jacobi_poisson hq ho W (div_pos hM (Nat.cast_pos.mpr hp))]
      have hfreq (h : ℤ) :
          (if h=0 then 0 else (𝓕 W) ((h:ℝ)*(M/d)/q)*(jacobiSym h q:ℂ)) =
          (𝓕 W) ((h:ℝ)*(M/d)/q)*(jacobiSym h q:ℂ) := by
        split_ifs with he
        · simp [he,jacobiSym.zero_left hq1]
        · rfl
      simp only [hfreq]
      ring

private theorem original_symbol {Δ q m : ℕ} (hd : 0<Δ) (hq : 0<q) :
    (if Odd m then (jacobiSym m (Δ^2*q):ℂ) else 0) =
      if (2*Δ).Coprime m then (jacobiSym m q:ℂ) else 0 := by
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_two_left]
  have hsq := jacobiSym.pow_right (m:ℤ) Δ 2
  rw [jacobiSym.mul_right' (m:ℤ) (pow_pos hd 2).ne' hq.ne',hsq,Int.cast_mul]
  by_cases h₁ : Odd m
  · by_cases h₂ : Δ.Coprime m
    · have hs := jacobiSym.sq_one (a:=(m:ℤ)) (b:=Δ) (by
        simpa only [Int.gcd_natCast_natCast] using h₂.symm)
      simp [h₁,h₂,hs]
    · have hs := (jacobiSym.eq_zero_iff (a:=(m:ℤ))).mpr ⟨hd.ne',by
        simpa only [Int.gcd_natCast_natCast] using (fun h => h₂ (Nat.Coprime.symm h))⟩
      simp [h₁,h₂,hs]
  · simp [h₁]

/-- The actual positive odd m-lattice in (12), including the square of its
common column gcd and all conductor factors on the Fourier side. -/
theorem sigmaThree_original_kernel {q Δ : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (hq1 : 1<q) (hd : 0<Δ) (W : 𝓢(ℝ,ℂ)) (hW : ∀ x : ℝ,x≤0 → W x=0)
    {M : ℝ} (hM : 0<M) :
    (∑' m : ℕ,if Odd m then (jacobiSym m (Δ^2*q):ℂ)*W ((m:ℝ)/M) else 0) =
      ∑ e∈(2*Δ).divisors,(moebius e:ℂ)*(jacobiSym e q:ℂ)*
        (((M/e)/q:ℝ):ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
        ∑' h : ℤ,if h=0 then 0 else (𝓕 W) ((h:ℝ)*(M/e)/q)*(jacobiSym h q:ℂ) := by
  rw [←sigmaThree_coprime_poisson hq ho hq1 (Nat.mul_pos (by decide) hd) W hM]
  let f (m : ℤ) : ℂ := if (2*Δ).Coprime m.natAbs then
    (jacobiSym m q:ℂ)*W ((m:ℝ)/M) else 0
  have hf : Summable f := by
    apply Summable.of_norm
    apply (schwartz_summable_scaled_lattice W hM).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro m
    dsimp only [f]
    split_ifs
    · rw [norm_mul]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rcases jacobiSym.trichotomy m q with e|e|e <;> rw [e] <;> norm_num
    · simp
  have hneg (n : ℕ) : f (-(n+1))=0 := by
    dsimp only [f]
    rw [hW _ (div_nonpos_of_nonpos_of_nonneg (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) n]) hM.le)]
    simp
  have hnat : (∑' m : ℕ,f (m:ℤ)) = ∑' m : ℤ,f m := by
    simpa only [hneg,add_zero] using tsum_nat_add_neg_add_one hf
  apply Eq.trans _ hnat
  apply tsum_congr
  intro m
  simpa only [f,Int.natAbs_natCast,Int.cast_natCast,ite_mul,zero_mul] using
    congrArg (fun z : ℂ => z*W ((m:ℝ)/M)) (original_symbol (m:=m) hd (by omega : 0<q))

end
end AbcLFunctions.HeathBrown
