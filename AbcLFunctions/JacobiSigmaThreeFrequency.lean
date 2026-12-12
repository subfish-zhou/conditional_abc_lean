import AbcLFunctions.JacobiSigmaThreePoisson
import AbcLFunctions.DirichletRearrangement

namespace AbcLFunctions.HeathBrown
open DirichletSide
open scoped FourierTransform SchwartzMap
noncomputable section

private abbrev OddPart := {b : ℕ // Odd b ∧ Squarefree b}

private def frequencyPart (i : Bool) (b : OddPart) : ℕ := if i then 2*b.val else b.val

private theorem frequencyPart_squarefree (i : Bool) (b : OddPart) :
    Squarefree (frequencyPart i b) := by
  cases i
  · exact b.property.2
  · exact (Nat.squarefree_mul (Nat.coprime_two_left.mpr b.property.1)).mpr
      ⟨Nat.prime_two.squarefree,b.property.2⟩

private theorem frequencyPart_injective {i j : Bool} {b d : OddPart}
    (h : frequencyPart i b=frequencyPart j d) : i=j ∧ b=d := by
  have hb := b.property.1
  have hd := d.property.1
  cases i <;> cases j <;> simp only [frequencyPart,Bool.false_eq_true,ite_false,ite_true] at h
  · exact ⟨rfl,Subtype.ext h⟩
  · exact False.elim (by obtain ⟨k,hk⟩ := hb;omega)
  · exact False.elim (by obtain ⟨k,hk⟩ := hd;omega)
  · exact ⟨rfl,Subtype.ext (by omega)⟩

private theorem frequencyPart_surjective {v : ℕ} (hv : Squarefree v) :
    ∃ i b,frequencyPart i b=v := by
  by_cases ho : Odd v
  · exact ⟨false,⟨v,ho,hv⟩,rfl⟩
  · obtain ⟨b,hb⟩ := (Nat.dvd_of_mod_eq_zero (show v%2=0 by
        rw [Nat.odd_iff] at ho;omega) : 2∣v)
    rw [hb] at hv
    exact ⟨true,⟨b,Nat.coprime_two_left.mp (Nat.coprime_of_squarefree_mul hv),
      hv.of_mul_right⟩,hb.symm⟩

private def frequencyMap (p : Bool × OddPart × ℕ+) : ℕ :=
  frequencyPart p.1 p.2.1*(p.2.2:ℕ)^2

private theorem frequencyMap_injective : Function.Injective frequencyMap := by
  have hu (p : Bool × OddPart × ℕ+) :
      squarefreePart (frequencyMap p)=frequencyPart p.1 p.2.1 ∧ squarePart (frequencyMap p)=p.2.2 := by
    let x : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1*i.2).Coprime 1} :=
      ⟨(frequencyPart p.1 p.2.1,p.2.2.val),frequencyPart_squarefree p.1 p.2.1,p.2.2.property,Nat.coprime_one_right _⟩
    exact Prod.mk.inj (congrArg Subtype.val ((squarefreeIndexEquiv 1).left_inv x))
  intro p t he
  have hp := frequencyPart_injective ((hu p).1.symm.trans ((congrArg squarefreePart he).trans (hu t).1))
  exact Prod.ext hp.1 (Prod.ext hp.2 (Subtype.ext ((hu p).2.symm.trans ((congrArg squarePart he).trans (hu t).2))))

private theorem frequencyMap_covers {n : ℕ} (hn : n≠0) : n∈Set.range frequencyMap := by
  obtain ⟨i,b,hb⟩ := frequencyPart_surjective (squarefree_squarefreePart n)
  refine ⟨(i,b,⟨squarePart n,Nat.pos_of_ne_zero (squarePart_ne_zero _)⟩),?_⟩
  change frequencyPart i b*squarePart n^2=n
  rw [hb]
  exact squarefreePart_mul_squarePart n hn

/-- The positive half of the h=abc² reindexing. All b are odd and squarefree
and c is strictly positive, so the two parity branches do not overlap. -/
theorem sigmaThree_positive_frequency_sum (f : ℕ → ℂ) (hf : Summable f) (hz : f 0=0) :
    ∑' h,f h = ∑' i : Bool,∑' b : {v : ℕ // Odd v ∧ Squarefree v},∑' c : ℕ+,
      f ((if i then 2*b.val else b.val)*(c:ℕ)^2) := by
  rw [←frequencyMap_injective.tsum_eq (fun n hn => frequencyMap_covers (fun he => hn (he ▸ hz)))]
  have hp := hf.comp_injective frequencyMap_injective
  change ∑' p,(f ∘ frequencyMap) p = _
  rw [hp.tsum_prod]
  apply tsum_congr
  intro i
  exact (hp.prod_factor i).tsum_prod

/-- Each nonzero signed frequency occurs in exactly one of the branches
a=1,-1,2,-2 with positive odd squarefree b and positive c. -/
theorem sigmaThree_signed_frequency_sum (f : ℤ → ℂ) (hf : Summable f) (hz : f 0=0) :
    ∑' h,f h = ∑' i : Bool,∑' b : {v : ℕ // Odd v ∧ Squarefree v},∑' c : ℕ+,
      let t : ℤ := ((if i then 2*b.val else b.val)*(c:ℕ)^2:ℕ)
      f t+f (-t) := by
  have h := sigmaThree_positive_frequency_sum (fun n => f n+f (-n)) hf.nat_add_neg (by simp [hz])
  simpa only [tsum_nat_add_neg hf,hz,add_zero] using h

/-- Fourier summand with the actual Gauss character on either sign. -/
def sigmaThreeFrequency (W : 𝓢(ℝ,ℂ)) (A : ℝ) (q : ℕ) (h : ℤ) : ℂ :=
  (𝓕 W) ((h:ℝ)*A)*(jacobiSym h q:ℂ)

theorem sigmaThreeFrequency_summable (W : 𝓢(ℝ,ℂ)) {A : ℝ} (hA : 0<A) (q : ℕ) :
    Summable (sigmaThreeFrequency W A q) := by
  apply Summable.of_norm
  have h := (schwartz_summable_scaled_lattice (𝓕 W) (inv_pos.mpr hA)).norm
  apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro m
  simp only [sigmaThreeFrequency,norm_mul,div_inv_eq_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rcases jacobiSym.trichotomy m q with e|e|e <;> rw [e] <;> norm_num

/-- End-to-end reindexing of the actual inner sum in (12). Its four branches
retain the Fourier weight, signs, Möbius coefficient, and Gauss factor. -/
theorem sigmaThree_original_frequency_sum {q Δ : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (hq1 : 1<q) (hd : 0<Δ) (W : 𝓢(ℝ,ℂ)) (hW : ∀ x : ℝ,x≤0 → W x=0)
    {M : ℝ} (hM : 0<M) :
    (∑' m : ℕ,if Odd m then (jacobiSym m (Δ^2*q):ℂ)*W ((m:ℝ)/M) else 0) =
      ∑ e∈(2*Δ).divisors,(ArithmeticFunction.moebius e:ℂ)*(jacobiSym e q:ℂ)*
        (((M/e)/q:ℝ):ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
        ∑' i : Bool,∑' b : {v : ℕ // Odd v ∧ Squarefree v},∑' c : ℕ+,
          let t : ℤ := ((if i then 2*b.val else b.val)*(c:ℕ)^2:ℕ)
          sigmaThreeFrequency W (M/e/q) q t+sigmaThreeFrequency W (M/e/q) q (-t) := by
  rw [sigmaThree_original_kernel hq ho hq1 hd W hW hM]
  apply Finset.sum_congr rfl
  intro e he
  congr 1
  have hepos := Nat.pos_of_mem_divisors he
  have hA : 0<M/e/q := div_pos (div_pos hM (Nat.cast_pos.mpr hepos)) (Nat.cast_pos.mpr (by omega))
  have hzero : sigmaThreeFrequency W (M/e/q) q 0=0 := by simp [sigmaThreeFrequency,jacobiSym.zero_left hq1]
  rw [←sigmaThree_signed_frequency_sum _ (sigmaThreeFrequency_summable W hA q) hzero]
  apply tsum_congr
  intro h
  by_cases hh : h=0
  · simp [hh,hzero]
  · simp only [hh,ite_false,sigmaThreeFrequency,mul_div_assoc]

end
end AbcLFunctions.HeathBrown
