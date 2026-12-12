import AbcLFunctions.ActualRankinSquareEuler
import AbcLFunctions.AdjointPositivity
import AbcLFunctions.AdjointRamifiedFactors

/-! Strict positivity at one for the incomplete adjoint branch from the double series. -/
namespace AbcLFunctions
open Complex Set Filter DirichletSide
open scoped Topology ComplexOrder
noncomputable section

/-- If the adjoint row at two is omitted, multiplication by two preserves
every coefficient of zeta times the adjoint. -/
theorem zetaSymmetricSquareCoefficient_double_of_empty (R : ℕ → List ℂ) (hR : R 2 = []) (n : ℕ) :
    zetaSymmetricSquareCoefficient R (2*n) = zetaSymmetricSquareCoefficient R n := by
  let a := zetaSymmetricSquareCoefficient R
  have hm := zetaSymmetricSquareCoefficient_multiplicative R
  have hpow (k : ℕ) : a (2^k) = 1 := by
    rw [show a _ = _ from zetaSymmetricSquareCoefficient_prime_pow R Nat.prime_two k,hR,
      zetaSymmetricSquareLocalSeries_empty_coeff,one_re]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  let k := n.factorization 2
  let m := n / 2^k
  have hkm : 2^k*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hc : Nat.Coprime 2 m := Nat.coprime_ordCompl Nat.prime_two hn
  change a (2*n) = a n
  rw [← hkm, ← mul_assoc, ← pow_succ', hm.2 (hc.pow_left _),hm.2 (hc.pow_left _),hpow,hpow]

/-- Removing the even indices deletes the zeta Euler factor at two. -/
theorem odd_LSeries_of_double_eq {a : ℕ → ℂ} (hzero : a 0 = 0)
    (ha : ∀ n, a (2*n) = a n) {s : ℂ} (hs : LSeriesSummable a s) :
    let b (n : ℕ) := if 2 ∣ n then 0 else a n
    LSeriesSummable b s ∧ LSeries b s = (1-(2:ℂ)^(-s))*LSeries a s := by
  let b (n : ℕ) := if 2 ∣ n then 0 else a n
  have hb₀ : b 0 = 0 := by simp [b]
  have hb : LSeriesSummable b s := by
    apply Summable.of_norm_bounded ((summable_norm_iff).mpr hs)
    intro n
    simp only [LSeries.term_def₀ hb₀,LSeries.term_def₀ hzero,b]
    split <;> simp
    positivity
  refine ⟨hb,?_⟩
  have hev : ∀ n : ℕ, LSeries.term a s (2*n) = (2:ℂ)^(-s)*LSeries.term a s n := by
    intro n
    simp only [LSeries.term_def₀ hzero, ha, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    push_cast
    ring
  have ie : Function.Injective (fun k : ℕ => 2*k) := by
    intro i j h
    change 2*i = 2*j at h
    omega
  have io : Function.Injective (fun k : ℕ => 2*k+1) := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have hd : (∑' n : ℕ, LSeries.term a s (2*n)) + (∑' n : ℕ, LSeries.term a s (2*n+1)) = LSeries a s :=
    tsum_even_add_odd (hs.comp_injective ie) (hs.comp_injective io)
  simp_rw [hev,tsum_mul_left] at hd
  have h₁ : (∑' n : ℕ, LSeries.term b s (2*n)) + (∑' n : ℕ, LSeries.term b s (2*n+1)) = LSeries b s :=
    tsum_even_add_odd (hb.comp_injective ie) (hb.comp_injective io)
  have he (n : ℕ) : LSeries.term b s (2*n)=0 := by simp [LSeries.term_def₀ hb₀,b]
  have ho (n : ℕ) : LSeries.term b s (2*n+1) = LSeries.term a s (2*n+1) := by
    simp [b,show ¬2 ∣ 2*n+1 by omega]
  simp_rw [he,ho] at h₁
  simp only [tsum_zero,zero_add] at h₁
  change LSeries b s = _
  rw [← h₁]
  change (2:ℂ)^(-s)*LSeries a s + _ = _ at hd
  linear_combination hd

theorem AdjointRamifiedFactors.local_coeff_im_zero {I : CurveInvariants} {E : RationalCurve}
    (Z : AdjointRamifiedFactors I E) (p : ℕ) (hp : p.Prime) (j : ℕ) :
    (PowerSeries.coeff j (zetaSymmetricSquareLocalSeries (actualAdjointRoots (I := I) E Z.root p))).im = 0 := by
  rcases Z.actual_cases p hp with he | ⟨c,hc,he⟩ | ⟨α,β,hab,hα,he⟩
  · rw [he,zetaSymmetricSquareLocalSeries_empty_coeff,one_im]
  · obtain ⟨x,_,hx⟩ := zetaSymmetricSquareLocalSeries_singleton_coeff c hc j
    rw [he,hx,ofReal_im]
  · rw [he,zetaSymmetricSquareLocalSeries_good_coeff α β hab hα,ofReal_im]

/-- A right-half-plane branch of the incomplete product has nonzero value at one. -/
theorem incompleteAdjoint_one_ne_zero {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (L : ℂ → ℂ) (ha : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re})
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
      symmetricSquareEulerFactor (actualAdjointRoots (I := I) E (fun _ => [])) p s) (L s)) :
    L 1 ≠ 0 := by
  intro hzero
  let R := actualAdjointRoots (I := I) E (fun _ => [])
  let Z : AdjointRamifiedFactors I E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
  have h2 : R 2 = [] := by simp [R,actualAdjointRoots,Nat.coprime_mul_iff_right]
  obtain ⟨G,hG,_,B,hB⟩ := exists_entire_cleared_incomplete_symmetricSquare D E hN
  let t := max B 2 + 1
  have ht : max B 2 < (t:ℂ).re := lt_add_one _
  have hnear : G =ᶠ[𝓝 (t:ℂ)] fun u => u*(u-1)*L u := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds ht] with u hu
    have h₁ : 1 < u.re := by linarith [(le_max_right B 2).trans_lt hu]
    have h : G u / (u*(u-1)) = L u := by
      rw [hB u ((le_max_left B 2).trans_lt hu), ← (hp u h₁).tprod_eq]
      apply tprod_congr
      intro p
      dsimp only [actualAdjointRoots,symmetricSquareEulerFactor]
      split <;> simp [symmetricSquareDenominator,mul_assoc,mul_comm]
    apply (div_eq_iff (mul_ne_zero (fun hz => by norm_num [hz] at h₁)
      (sub_ne_zero.mpr fun hz => by norm_num [hz] at h₁))).mp at h
    exact h.trans (mul_comm ..)
  have hpoly : Differentiable ℂ (fun u : ℂ => u*(u-1)) := by fun_prop
  have hEq : EqOn G (fun u => u*(u-1)*L u) {u : ℂ | 0 < u.re} :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hG.analyticAt z)
      (fun z hz => (hpoly.analyticAt z).mul (ha z hz)) (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
      (show 0 < (t:ℂ).re by linarith [(le_max_right B 2).trans_lt ht]) hnear
  have hg₁ : G 1 = 0 := by simpa using hEq (show (1:ℂ) ∈ {u : ℂ | 0 < u.re} by norm_num)
  let d (s : ℂ) := 1-(2:ℂ)^(-s)
  have hd : Differentiable ℂ d := (differentiable_const (1:ℂ)).sub (differentiable_neg.const_cpow (Or.inl (by norm_num : (2:ℂ) ≠ 0)))
  have hd₀ : d 0 = 0 := by simp [d]
  let K (s : ℂ) := dslope d 0 s * dslope G 1 s
  have hK : Differentiable ℂ K := fun z =>
    ((hd.analyticAt z).dslope 0).differentiableAt.mul ((hG.analyticAt z).dslope 1).differentiableAt
  have hknear : K =ᶠ[𝓝 (2:ℂ)] fun u => d u * L u := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) continuous_re).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with u hu
    have hu₀ : u ≠ 0 := fun hz => by norm_num [hz] at hu
    have hu₁ : u ≠ 1 := fun hz => by norm_num [hz] at hu
    dsimp only [K]
    rw [dslope_of_ne d hu₀, dslope_of_ne G hu₁,slope_def_field,slope_def_field,hd₀,hg₁,hEq (zero_lt_one.trans hu)]
    dsimp only
    field_simp [hu₀,sub_ne_zero.mpr hu₁]
    ring
  have heq : EqOn K (fun u => d u*L u) {u : ℂ | 0 < u.re} :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hK.analyticAt z)
      (fun z hz => (hd.analyticAt z).mul (ha z hz)) (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
      (show 0 < (2:ℂ).re by norm_num) hknear
  have hk₁ : K 1 = 0 := by simpa [hzero] using heq (show (1:ℂ) ∈ {u : ℂ | 0 < u.re} by norm_num)
  let H (s : ℂ) := dslope K 1 s * riemannZeta₁ s
  have hH : Differentiable ℂ H := fun z => ((hK.analyticAt z).dslope 1).differentiableAt.mul
    (differentiable_riemannZeta₁ z)
  have hHz (s : ℂ) (hs : s ≠ 1) : H s = riemannZeta s * K s := by
    dsimp only [H]
    rw [dslope_of_ne K hs,slope_def_field,hk₁,sub_zero,riemannZeta_eq_inv_sub_mul hs]
    ring
  let a (n : ℕ) : ℂ := (zetaSymmetricSquareCoefficient R n : ℝ)
  let b (n : ℕ) := if 2 ∣ n then 0 else a n
  have ha₀ : a 0 = 0 := by simp [a]
  have hb₁ : 0 < b 1 := by simp [b,a]
  have hb : 0 ≤ b := fun n => by
    dsimp only [b]
    split
    · rfl
    · exact Complex.zero_le_real.mpr (zetaSymmetricSquareCoefficient_nonneg R Z.actual_cases n)
  have hreal := Z.local_coeff_im_zero
  have hsum (s : ℂ) (hs : 5 ≤ s.re) : LSeriesSummable a s := by
    apply summable_norm_iff.mp
    apply (summable_zetaSymmetricSquareCoefficient R Z.degree_le Z.root_norm hs).congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_def₀ ha₀,a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),Complex.neg_re]
  have hbseries (s : ℂ) (hs : 5 ≤ s.re) := odd_LSeries_of_double_eq ha₀
    (fun n => congrArg Complex.ofReal (zetaSymmetricSquareCoefficient_double_of_empty R h2 n)) (hsum s hs)
  have habscissa : LSeries.abscissaOfAbsConv b ≤ (5:ℝ) := by
    simpa using ((hbseries 5 (by norm_num)).1 : LSeriesSummable b 5).abscissaOfAbsConv_le
  have hseries : {s : ℂ | (5:ℝ) < s.re}.EqOn H (LSeries b) := by
    intro s (hs : (5:ℝ) < s.re)
    have he := zeta_mul_symmetricSquare_eq_series R Z.degree_le Z.root_norm hreal hs.le (hp s (by linarith))
    have hv : riemannZeta s * L s = LSeries a s := by
      rw [he,LSeries,(hsum s hs.le).tsum_eq_zero_add,LSeries.term_zero,zero_add]
      simp only [LSeries.term_def₀ ha₀,a]
    rw [hHz s (fun h => by norm_num [h] at hs), heq (show 0 < s.re by linarith), (hbseries s hs.le).2]
    change riemannZeta s*(d s*L s)=d s*LSeries a s
    rw [← hv]
    ring
  have hpos := LSeries.positive_of_differentiable_of_eqOn hb hb₁ hH habscissa hseries (-2)
  have hζ : riemannZeta (-2:ℂ) = 0 := by simpa using riemannZeta_neg_two_mul_nat_add_one 0
  have hcontra : H ((-2:ℝ):ℂ) = 0 := by
    rw [hHz _ (by norm_num),show ((-2:ℝ):ℂ) = -2 by norm_num,hζ,zero_mul]
  exact (hcontra ▸ hpos).false

/-- The incomplete Euler product takes a nonnegative real value at one by continuity. -/
theorem incompleteAdjoint_one_nonneg {I : CurveInvariants} (E : RationalCurve)
    (L : ℂ → ℂ) (ha : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re})
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
      symmetricSquareEulerFactor (actualAdjointRoots (I := I) E (fun _ => [])) p s) (L s)) :
    0 ≤ L 1 := by
  let Z : AdjointRamifiedFactors I E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
  let f (x : ℝ) := L (x:ℂ)
  have hn (x : ℝ) (hx : 1 < x) : 0 ≤ f x :=
    (hp x hx).nonneg fun p => symmetricSquareEulerFactor_nonneg _ Z.root_norm Z.actual_cases Z.local_coeff_im_zero p hx
  have hc : ContinuousAt f 1 :=
    (ha ((1:ℝ):ℂ) (by norm_num)).continuousAt.comp (continuous_ofReal.continuousAt (x := (1:ℝ)))
  have hn₁ : 0 ≤ f 1 :=
    isClosed_Ici.mem_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 1)))
      (Filter.mem_of_superset self_mem_nhdsWithin fun x hx => hn x hx)
  exact hn₁

/-- Positivity at one uses the actual incomplete factors and the double-series continuation. -/
theorem incompleteAdjoint_one_pos {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (L : ℂ → ℂ) (ha : AnalyticOnNhd ℂ L {s : ℂ | 0 < s.re})
    (hp : ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
      symmetricSquareEulerFactor (actualAdjointRoots (I := I) E (fun _ => [])) p s) (L s)) :
    0 < (L 1).re := by
  have hn₁ := incompleteAdjoint_one_nonneg E L ha hp
  have hr := Complex.nonneg_iff.mp hn₁
  refine lt_of_le_of_ne hr.1 ?_
  intro h
  apply incompleteAdjoint_one_ne_zero D E hN L ha hp
  exact Complex.ext h.symm hr.2.symm
end
end AbcLFunctions
