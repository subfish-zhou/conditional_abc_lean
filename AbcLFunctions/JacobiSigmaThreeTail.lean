import AbcLFunctions.JacobiSigmaThreeFrequency
import AbcLFunctions.JacobiPoissonTail
import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace AbcLFunctions.HeathBrown
open DirichletSide
open scoped FourierTransform SchwartzMap
noncomputable section

/-- The odd squarefree index b of a nonzero frequency h=±bc² or ±2bc². -/
def frequencyOddPart (n : ℕ) : ℕ :=
  let v := squarefreePart n
  if Odd v then v else v/2

theorem frequencyOddPart_le {n : ℕ} (hn : 0<n) : frequencyOddPart n≤n := by
  apply le_trans _ (Nat.le_of_dvd hn (squarefreePart_dvd n hn.ne'))
  dsimp only [frequencyOddPart]
  split_ifs
  · exact le_rfl
  · exact Nat.div_le_self _ _

theorem frequencyOddPart_branch (i : Bool) {b c : ℕ} (hb : Odd b) (hs : Squarefree b) (hc : 0<c) :
    frequencyOddPart ((if i then 2*b else b)*c^2)=b := by
  let v := if i then 2*b else b
  have hv : Squarefree v := by
    cases i
    · exact hs
    · exact (Nat.squarefree_mul (Nat.coprime_two_left.mpr hb)).mpr ⟨Nat.prime_two.squarefree,hs⟩
  let z : {j : ℕ × ℕ // Squarefree j.1 ∧ 0 < j.2 ∧ (j.1*j.2).Coprime 1} :=
    ⟨(v,c),hv,hc,Nat.coprime_one_right _⟩
  have hv' : squarefreePart (v*c^2)=v :=
    (Prod.mk.inj (congrArg Subtype.val ((squarefreeIndexEquiv 1).left_inv z))).1
  change (if Odd (squarefreePart (v*c^2)) then _ else _)=_
  rw [hv']
  cases i <;> simp [v,hb]

/-- The b>K contribution, indexed on the original signed frequency lattice. -/
def sigmaThreeTail (W : 𝓢(ℝ,ℂ)) (a : ℝ) (q : ℕ) (K : ℝ) : ℂ :=
  ∑' h : ℤ,if h≠0 ∧ K<(frequencyOddPart h.natAbs:ℝ) then sigmaThreeFrequency W a q h else 0

/-- Decay for the Jacobi-weighted b>K subseries, with constant independent
of the conductor, the lattice spacing and the threshold. -/
theorem sigmaThree_tail_bound (W : 𝓢(ℝ,ℂ)) (s : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ {a K : ℝ},0<a → 0<K → ∀ q : ℕ,
      ‖sigmaThreeTail W a q K‖ ≤ C/(a^2*(a*K)^s) := by
  obtain ⟨C,hC,h⟩ := schwartz_lattice_tail_bound (𝓕 W) s
  refine ⟨2*C,by positivity,?_⟩
  intro a K ha hK q
  let P (m : ℤ) := m≠0 ∧ K<(frequencyOddPart m.natAbs:ℝ)
  let S (u : ℤ) (m : ℤ) : ℂ := if P m ∧ jacobiSym m q=u then (𝓕 W) ((m:ℝ)*a) else 0
  have hf := (schwartz_summable_scaled_lattice (𝓕 W) (inv_pos.mpr ha)).norm
  simp only [div_inv_eq_mul] at hf
  have hS (u : ℤ) : Summable (S u) := by
    apply Summable.of_norm
    apply hf.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro m
    dsimp only [S];split_ifs <;> simp
  have hB (u : ℤ) : ‖∑' m,S u m‖≤C/(a^(s+2)*K^s) := by
    apply h a K ha hK (fun m => P m ∧ jacobiSym m q=u)
    intro m hm
    have hp := frequencyOddPart_le (Int.natAbs_pos.mpr hm.1.1)
    exact hm.1.2.le.trans (by exact_mod_cast (show (frequencyOddPart m.natAbs:ℤ)≤|m| by
      rw [←Int.natCast_natAbs];exact_mod_cast hp))
  have he (m : ℤ) : (if P m then sigmaThreeFrequency W a q m else 0)= S 1 m-S (-1) m := by
    rcases jacobiSym.trichotomy m q with h|h|h <;> by_cases hp : P m <;> simp [sigmaThreeFrequency,S,h,hp]
  change ‖∑' m,if P m then sigmaThreeFrequency W a q m else 0‖ ≤ _
  simp only [he,(hS 1).tsum_sub (hS (-1))]
  apply (norm_sub_le ..).trans
  apply (add_le_add (hB 1) (hB (-1))).trans_eq
  rw [mul_pow,pow_add]
  ring

/-- The full large-b tail of the inner kernel in (12), with the coefficients
of the conductor-divisor expansion. -/
def sigmaThreeKernelTail (W : 𝓢(ℝ,ℂ)) (M K : ℝ) (Δ q : ℕ) [NeZero q] : ℂ :=
  ∑ e∈(2*Δ).divisors,(ArithmeticFunction.moebius e:ℂ)*(jacobiSym e q:ℂ)*
    (((M/e)/q:ℝ):ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
    sigmaThreeTail W (M/e/q) q K

/-- Reduction of the conductor-divisor sum to uniform bounds X≥eq/M
and Y≤MK/(eq), with no epsilon loss. -/
theorem sigmaThree_kernel_tail_scales (W : 𝓢(ℝ,ℂ)) (s : ℕ) :
    ∃ C : ℝ,0<C ∧ ∀ {M K X Y : ℝ} {Δ q : ℕ} [NeZero q], 0<M → 0<K → 0<Y →
      Squarefree q → Odd q →
      (∀ e∈(2*Δ).divisors,(e:ℝ)*q/M≤X ∧ Y≤M/e/q*K) →
      ‖sigmaThreeKernelTail W M K Δ q‖ ≤ (2*Δ).divisors.card*(C*Real.sqrt q*X/Y^s) := by
  obtain ⟨C,hC,h⟩ := sigmaThree_tail_bound W s
  refine ⟨C,hC,?_⟩
  intro M K X Y Δ q _ hM hK hY hq ho hr
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _e∈(2*Δ).divisors,C*Real.sqrt q*X/Y^s := by
      apply Finset.sum_le_sum
      intro e he
      let a := M/e/q
      have hp := Nat.pos_of_mem_divisors he
      have ha : 0<a := div_pos (div_pos hM (Nat.cast_pos.mpr hp)) (Nat.cast_pos.mpr (NeZero.pos q))
      have hi : 1/a≤X := by
        calc
          _ = (e:ℝ)*q/M := by dsimp [a];field_simp
          _ ≤ _ := (hr e he).1
      have hX : 0≤X := (one_div_nonneg.mpr ha.le).trans hi
      have hj : ‖(jacobiSym e q:ℂ)‖≤1 := by
        rcases jacobiSym.trichotomy e q with t|t|t <;> rw [t] <;> norm_num
      have hμ : ‖(ArithmeticFunction.moebius e:ℂ)‖≤1 := by
        rcases ArithmeticFunction.moebius_eq_or e with t|t|t <;> rw [t] <;> norm_num
      have hsmall := h ha hK q
      have hg := DirichletCharacter.norm_gaussSum_stdAddChar (squarefreeJacobiChar_isPrimitive hq ho)
      change ‖_ * _ * (a:ℂ) * gaussSum _ _ * sigmaThreeTail W a q K‖≤_
      simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,hg]
      calc
        _ ≤ 1*1*a*Real.sqrt q*(C/(a^2*(a*K)^s)) := by gcongr
        _ = C*Real.sqrt q*(1/a)/(a*K)^s := by field_simp
        _ ≤ C*Real.sqrt q*X/Y^s := by
          have hy := pow_le_pow_left₀ hY.le (hr e he).2 s
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hi (by positivity))
            (pow_pos hY s) hy
    _ = _ := by simp

/-- In the original dyadic column range Δ²q≤4N² and under the lower bound
on K from Lemma 3, the entire large-b kernel decays to arbitrary order. -/
theorem sigmaThree_kernel_tail_power (W : 𝓢(ℝ,ℂ)) {ε R : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M N K : ℝ} {Δ q : ℕ} [NeZero q],1≤M → 1≤N →
      0<Δ → (Δ:ℝ)≤N → Squarefree q → Odd q →
      (Δ:ℝ)^2*q≤4*N^2 → N^2/M*(M*N)^ε≤K →
      ‖sigmaThreeKernelTail W M K Δ q‖ ≤ C/(M*N)^R := by
  obtain ⟨s,hs⟩ := exists_nat_gt ((R+4)/ε)
  obtain ⟨C,hC,h⟩ := sigmaThree_kernel_tail_scales W s
  refine ⟨32*C*8^s,by positivity,?_⟩
  intro M N K Δ q _ hM hN hΔ hd hq ho hsize hK
  let P := M*N
  have hP : 1≤P := one_le_mul_of_one_le_of_one_le hM hN
  have hMp := zero_lt_one.trans_le hM
  have hNp := zero_lt_one.trans_le hN
  have hPp := zero_lt_one.trans_le hP
  have hNle : N≤P := le_mul_of_one_le_left hNp.le hM
  have hd1 : (1:ℝ)≤Δ := by exact_mod_cast hΔ
  have hqp : 0<(q:ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hqle : (q:ℝ)≤4*N^2 := (le_mul_of_one_le_left hqp.le (one_le_pow₀ hd1)).trans hsize
  have hrq : Real.sqrt q≤2*P := (Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hqle]⟩ :
      Real.sqrt q≤2*N).trans (by linarith only [hNle])
  have hc : ((2*Δ).divisors.card:ℝ)≤2*P := by
    have hcard := Nat.card_divisors_le_self (2*Δ)
    exact (Nat.cast_le.mpr hcard).trans (by push_cast;linarith only [hd,hNle])
  have hkpos : 0<K := lt_of_lt_of_le (by positivity) hK
  have hy : 0<P^ε/8 := by positivity
  have hx : 8*N^2/M≤8*P^2 :=
    (div_le_self (by positivity) hM).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNp.le hNle 2) (by norm_num))
  have hh := h hMp hkpos hy hq ho (Δ:=Δ) (X:=8*P^2) (fun e he => by
    have hepos := Nat.pos_of_mem_divisors he
    have her : (e:ℝ)≤2*Δ := by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (by decide) hΔ) (Nat.dvd_of_mem_divisors he)
    have heq : (e:ℝ)*q≤8*N^2 := by
      have hdq : (Δ:ℝ)*q≤(Δ:ℝ)^2*q :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd1) (Nat.cast_nonneg (α:=ℝ) Δ)]) hqp.le
      nlinarith only [hdq,hsize,mul_le_mul_of_nonneg_right her hqp.le]
    refine ⟨(div_le_div_of_nonneg_right heq hMp.le).trans hx,?_⟩
    rw [div_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hepos) hqp)]
    calc
      _ ≤ P^ε/8*(8*N^2) := mul_le_mul_of_nonneg_left heq hy.le
      _ ≤ _ := by
        have hk := mul_le_mul_of_nonneg_left hK hMp.le
        dsimp only [P]
        field_simp at hk ⊢
        linarith only [hk])
  have hpow : P^(R+4)≤(P^ε)^s := by
    rw [←Real.rpow_mul_natCast hPp.le]
    apply Real.rpow_le_rpow_of_exponent_le hP
    linarith only [(div_lt_iff₀ hε).mp hs]
  apply hh.trans
  apply (mul_le_mul hc (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrq hC.le) (by positivity))
    (pow_nonneg hy.le s)) (by positivity) (by positivity)).trans
  rw [div_pow]
  have hhpos : 0<(P^ε)^s := by positivity
  have hpR : 0<P^R := by positivity
  apply (le_div_iff₀ hpR).mpr
  field_simp
  rw [Real.rpow_add hPp] at hpow
  norm_num at hpow
  nlinarith only [hpow]

/-- The complementary lower-b Fourier kernel, before applying the second
Poisson summation on its square factor. -/
def sigmaThreeKernelLow (W : 𝓢(ℝ,ℂ)) (M K : ℝ) (Δ q : ℕ) [NeZero q] : ℂ :=
  ∑ e∈(2*Δ).divisors,(ArithmeticFunction.moebius e:ℂ)*(jacobiSym e q:ℂ)*
    (((M/e)/q:ℝ):ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
    ∑' h : ℤ,if h≠0 ∧ (frequencyOddPart h.natAbs:ℝ)≤K then sigmaThreeFrequency W (M/e/q) q h else 0

theorem sigmaThree_kernel_split {q Δ : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (hq1 : 1<q) (hd : 0<Δ) (W : 𝓢(ℝ,ℂ)) (hW : ∀ x : ℝ,x≤0 → W x=0)
    {M : ℝ} (hM : 0<M) (K : ℝ) :
    (∑' m : ℕ,if Odd m then (jacobiSym m (Δ^2*q):ℂ)*W ((m:ℝ)/M) else 0) -
      sigmaThreeKernelLow W M K Δ q = sigmaThreeKernelTail W M K Δ q := by
  rw [sigmaThree_original_kernel hq ho hq1 hd W hW hM]
  unfold sigmaThreeKernelLow sigmaThreeKernelTail
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e he
  rw [←mul_sub]
  congr 1
  let a := M/e/q
  have ha : 0<a := div_pos (div_pos hM (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors he)))
    (Nat.cast_pos.mpr (NeZero.pos q))
  let f (h : ℤ) := sigmaThreeFrequency W a q h
  have hf (p : ℤ → Prop) [DecidablePred p] : Summable (fun h => if p h then f h else 0) := by
    apply Summable.of_norm
    have hz := (schwartz_summable_scaled_lattice (𝓕 W) (inv_pos.mpr ha)).norm
    simp only [div_inv_eq_mul] at hz
    apply hz.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro m
    split_ifs
    · dsimp only [f,sigmaThreeFrequency]
      rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rcases jacobiSym.trichotomy m q with t|t|t <;> rw [t] <;> norm_num
    · simp
  apply sub_eq_iff_eq_add.mpr
  unfold sigmaThreeTail
  rw [←(hf (fun h => h≠0 ∧ K<(frequencyOddPart h.natAbs:ℝ))).tsum_add
    (hf (fun h => h≠0 ∧ (frequencyOddPart h.natAbs:ℝ)≤K))]
  apply tsum_congr
  intro h
  by_cases hz : h=0
  · simp [hz]
  · by_cases hb : (frequencyOddPart h.natAbs:ℝ)≤K
    · simp [hz,hb,not_lt.mpr hb,f,a,sigmaThreeFrequency,mul_div_assoc]
    · simp [hz,hb,lt_of_not_ge hb,f,a,sigmaThreeFrequency,mul_div_assoc]

end
end AbcLFunctions.HeathBrown
