import AbcLFunctions.IncompleteAdjointConvexity
import AbcLFunctions.IncompleteAdjointPositivity
import AbcLFunctions.AdjointSmallContour

/-! A uniform power lower bound for the actual residue using only the
double-series continuation and positive coefficients at odd squares. -/

namespace AbcLFunctions
open Complex Set
noncomputable section

private theorem odd_square_mass (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n)
    (hsq : ∀ j : ℕ, 1 ≤ a ((2*j+1)^2)) (m : ℕ) (hm : 0 < m)
    (hs : Summable fun n => a n * adjointSmallWeight ((4*(m:ℝ))^2) n) :
    (m:ℝ)*(Real.exp (-1)/4) ≤ ∑' n, a n * adjointSmallWeight ((4*(m:ℝ))^2) n := by
  let n (j : ℕ) := (2*(m+j)+1)^2
  let X := (4*(m:ℝ))^2
  have hX : 0 < X := by dsimp [X]; positivity
  have hinj : Function.Injective n := by
    intro i j h
    have he := Nat.pow_left_injective (by decide : (2:ℕ) ≠ 0) h
    omega
  have term (j : ℕ) (hj : j ∈ Finset.range m) :
      Real.exp (-1)/4 ≤ a (n j)*adjointSmallWeight X (n j) := by
    have hj' := Finset.mem_range.mp hj
    have hlo : 2*m ≤ 2*(m+j)+1 := by omega
    have hhi : 2*(m+j)+1 ≤ 4*m := by omega
    have hbounds : 1/4 ≤ (n j:ℝ)/X ∧ (n j:ℝ)/X ≤ 1 := by
      rw [le_div_iff₀ hX,div_le_one hX]
      dsimp only [n,X]
      push_cast
      have hl : (2*(m:ℝ))^2 ≤ (2*(m+j)+1:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hlo 2
      have hh : (2*(m+j)+1:ℝ)^2 ≤ (4*m:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left hhi 2
      exact ⟨by linarith,hh⟩
    have hw : Real.exp (-1)/4 ≤ adjointSmallWeight X (n j) := by
      apply le_trans (le_of_eq (by ring : Real.exp (-1)/4 = (1/4)*Real.exp (-1))) 
      exact mul_le_mul hbounds.1 (Real.exp_le_exp.mpr (neg_le_neg hbounds.2))
        (Real.exp_pos _).le (by linarith [hbounds.1])
    exact hw.trans (le_mul_of_one_le_left (by dsimp [adjointSmallWeight]; positivity) (hsq (m+j)))
  let f (k : ℕ) := a k*adjointSmallWeight X k
  calc
    _ = ∑ _j ∈ Finset.range m, Real.exp (-1)/4 := by simp
    _ ≤ ∑ j ∈ Finset.range m, f (n j) := Finset.sum_le_sum term
    _ = ∑ k ∈ (Finset.range m).image n, f k := (Finset.sum_image (fun _ _ _ _ h => hinj h)).symm
    _ ≤ _ := hs.sum_le_tsum _ (fun k _ => mul_nonneg (ha k) (by dsimp [adjointSmallWeight]; positivity))

namespace TateLevelFrickeForms

private abbrev oddRankinCoefficient (F : TateLevelFrickeForms) (E : RationalCurve) (n : ℕ) : ℝ :=
  if 2 ∣ n then 0 else
    zetaSymmetricSquareCoefficient (actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])) n

private theorem oddRankin_properties (F : TateLevelFrickeForms) (E : RationalCurve) :
    (∀ n : ℕ, 0 ≤ oddRankinCoefficient F E n) ∧
    ∀ j : ℕ, 1 ≤ oddRankinCoefficient F E ((2*j+1)^2) := by
  let A : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
  let R := actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])
  refine ⟨fun n => ?_,fun j => ?_⟩
  · unfold oddRankinCoefficient
    split
    · rfl
    · exact zetaSymmetricSquareCoefficient_nonneg R A.actual_cases n
  let m := 2*j+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  have hodd : ¬ 2 ∣ m^2 := fun h => (show ¬2 ∣ m by dsimp [m]; omega) (Nat.prime_two.dvd_of_dvd_pow h)
  change 1 ≤ (if 2 ∣ m^2 then 0 else zetaSymmetricSquareCoefficient R (m^2))
  rw [ite_eq_right hodd,zetaSymmetricSquareCoefficient,primePowerProduct_apply _ (pow_ne_zero 2 hm)]
  apply Finset.one_le_prod₀
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  let e := m.factorization p
  have he : (m^2).factorization p = 2*e := by simp [Nat.factorization_pow,e]
  by_cases hc : p.Coprime (2*F.bsdInvariants.conductor E)
  · let α := F.bsdInvariants.dirichletInputs.alpha E p
    let β := F.bsdInvariants.dirichletInputs.beta E p
    have hlocal : R p = [1,α^2,β^2] := actualAdjointRoots_at_unomitted E _ hc
    rw [he,hlocal,zetaSymmetricSquareLocalSeries_good_coeff α β
      (F.bsdInvariants.dirichletInputs.satake_product E p hprime hc)
      (F.bsdInvariants.dirichletInputs.satake_norm E p hprime hc).1,ofReal_re]
    let f (i : ℕ × ℕ) : ℝ := if 2 ∣ i.1 then (satakeCoefficient α β i.2).re^2 else 0
    have h := Finset.single_le_sum (s := Finset.HasAntidiagonal.antidiagonal (2*e)) (f := f)
      (fun i _ => by dsimp [f]; split <;> positivity) (a := (2*e,0)) (by simp)
    simpa only [show f (2*e,0) = 1 by simp [f,satakeCoefficient]] using h
  · simp [R,actualAdjointRoots,hc,zetaSymmetricSquareLocalSeries_empty_coeff]

set_option maxHeartbeats 750000 in
/-- The odd part of zeta times the adjoint has residue L^S(1)/2. Its smoothed
sum on a line σ differs from the residue term by O(N^18 X^σ), uniformly in the curve. -/
theorem oddRankin_smoothed_error_at (F : TateLevelFrickeForms) {σ : ℝ}
    (hlo : -(3/4) ≤ σ) (hhi : σ ≤ -(1/2)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : RationalCurve) (X : ℝ), 0 < X →
      (Summable fun n => oddRankinCoefficient F E n*adjointSmallWeight X n) ∧
      |(∑' n, oddRankinCoefficient F E n*adjointSmallWeight X n) -
        (F.incompleteAdjoint E 1).re/2*X| ≤ K*(curveAlgorithmicConductor E:ℝ)^18*X^σ := by
  obtain ⟨C,hC,k,hB⟩ := F.exists_mul_incompleteAdjoint_strip
  obtain ⟨Z,hZ,m,hζ⟩ := norm_riemannZeta₁_le_verticalStrip 5
  let D := 6*Z*6^m*C
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨A,hA,hl⟩ := adjoint_smoothed_error_linear_at (σ := σ) (by linarith) (by linarith) (m+k)
  refine ⟨A*D,mul_nonneg hA hD,fun E X hX => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  let V := F.incompleteAdjoint E
  let ram : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
  let R := actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])
  let a := zetaSymmetricSquareCoefficient R
  obtain ⟨B,hB,he,hbound⟩ := hB E
  let d (s : ℂ) := 1-(2:ℂ)^(-s)
  have hd : Differentiable ℂ d :=
    (differentiable_const (1:ℂ)).sub (differentiable_neg.const_cpow (Or.inl (by norm_num)))
  let G := dslope (fun s => d s*B s) 0
  have hG : Differentiable ℂ G := fun z => (((hd.mul hB).analyticAt z).dslope 0).differentiableAt
  have hGn (z : ℂ) (hz : z ≠ 0) : G z = d z * B z / z := by
    simp [G,dslope_of_ne _ hz,slope_def_field,d]
  have hGr (z : ℂ) (hz : 0 < z.re) : G z = d z*V z := by
    have hn : z ≠ 0 := fun e => by simp [e] at hz
    rw [hGn z hn,he z hz]
    change d z*(z*V z)/z = _
    field_simp
  let L (s : ℂ) := riemannZeta s*G s
  let J (s : ℂ) := riemannZeta₁ s*G s
  have hJ : Differentiable ℂ J := differentiable_riemannZeta₁.mul hG
  have hreg (s : ℂ) (hs : s ≠ 1) : J s = (s-1)*L s := by
    dsimp [J,L]
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp [sub_ne_zero.mpr hs]
  have hJ₁ : J 1 = (((V 1).re/2:ℝ):ℂ) := by
    have hr : V 1 = ((V 1).re:ℂ) := Complex.ext rfl (F.incompleteAdjoint_real_at_one E)
    rw [show J 1 = G 1 by simp [J],hGr 1 (by norm_num)]
    norm_num [d,Complex.cpow_neg]
    linear_combination (1/2:ℂ)*hr
  have hmajor (s : ℂ) (hs : s.re ∈ Icc σ 5) (ht : s.re = σ ∨ 1 ≤ |s.im|) :
      ‖L s‖ ≤ D*N^18*(1+|s.im|)^(m+k) := by
    have hdist : 1 ≤ ‖s-1‖ := by
      rcases ht with h | h
      · have e := abs_re_le_norm (s-1)
        rw [sub_re,one_re,h,abs_of_nonpos (by linarith)] at e
        linarith
      · exact h.trans (by simpa using abs_im_le_norm (s-1))
    have hden : 1/2 ≤ ‖s‖ := by
      rcases ht with h | h
      · have e := abs_re_le_norm s
        rw [h,abs_of_nonpos (by linarith)] at e
        linarith
      · exact (by norm_num : (1/2:ℝ) ≤ 1).trans (h.trans (abs_im_le_norm _))
    have hs₀ : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hden)
    have hs₁ : s ≠ 1 := fun e => by norm_num [e] at hdist
    have hab : |s.re| ≤ 5 := abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
    have hsize : 1+‖s‖ ≤ 6*(1+|s.im|) := by
      linarith [norm_le_abs_re_add_abs_im s,abs_nonneg s.im]
    have hd₂ : ‖d s‖ ≤ 3 := by
      have H := norm_sub_le (1:ℂ) ((2:ℂ)^(-s))
      rw [norm_one,show (2:ℂ)=((2:ℝ):ℂ) by norm_num,norm_cpow_eq_rpow_re_of_pos (by norm_num),neg_re] at H
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
        (by linarith [hs.1] : -s.re ≤ 1)
      rw [Real.rpow_one] at hp
      exact H.trans (by linarith)
    have hv : ‖G s‖ ≤ 6*(C*N^18*(1+|s.im|)^k) := by
      rw [hGn s hs₀,norm_div,norm_mul,div_le_iff₀ (norm_pos_iff.mpr hs₀)]
      have H := mul_le_mul hd₂ (hbound s ⟨by linarith [hs.1],hs.2⟩) (norm_nonneg _) (by norm_num)
      change ‖d s‖*‖B s‖ ≤ 3*(C*N^18*(1+|s.im|)^k) at H
      nlinarith only [H,mul_le_mul_of_nonneg_left hden
        (show 0 ≤ 6*(C*N^18*(1+|s.im|)^k) by positivity)]
    have hz : ‖riemannZeta s‖ ≤ Z*(6*(1+|s.im|))^m := by
      rw [riemannZeta_eq_inv_sub_mul hs₁,norm_mul,norm_inv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hdist)).trans
        ((hζ s hab).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsize _) hZ))
    change ‖riemannZeta s*G s‖ ≤ _
    rw [norm_mul]
    exact (mul_le_mul hz hv (norm_nonneg _) (by positivity)).trans_eq (by dsimp [D]; rw [pow_add,mul_pow]; ring)
  let aC (n : ℕ) : ℂ := (a n:ℝ)
  let bC (n : ℕ) : ℂ := if 2 ∣ n then 0 else aC n
  have ha₀ : aC 0 = 0 := by simp [aC,a]
  have hb₀ : bC 0 = 0 := by simp [bC]
  have h2 : R 2 = [] := by simp [R,actualAdjointRoots,Nat.coprime_mul_iff_right]
  have ha (s : ℂ) (hs : 5 ≤ s.re) : LSeriesSummable aC s := by
    apply summable_norm_iff.mp
    apply (summable_zetaSymmetricSquareCoefficient R ram.degree_le ram.root_norm hs).congr
    intro n
    by_cases hn : n=0
    · simp [hn]
    · simp only [LSeries.term_def₀ ha₀,aC,a,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),neg_re]
  have hbSeries (s : ℂ) (hs : 5 ≤ s.re) := odd_LSeries_of_double_eq ha₀
    (fun n => congrArg Complex.ofReal (zetaSymmetricSquareCoefficient_double_of_empty R h2 n)) (ha s hs)
  have hcast (n : ℕ) : bC n = (oddRankinCoefficient F E n:ℂ) := by
    dsimp [bC,oddRankinCoefficient,aC,a,R]; split <;> simp
  have hsum : Summable fun n : ℕ => |oddRankinCoefficient F E (n+1)| * ((n+1:ℕ):ℝ)^(-(5:ℝ)) := by
    apply (summable_nat_add_iff (f := fun n : ℕ => |oddRankinCoefficient F E n| * (n:ℝ)^(-(5:ℝ))) 1).mpr
    have hb : LSeriesSummable bC 5 := (hbSeries 5 (by norm_num)).1
    apply hb.norm.congr
    intro n
    by_cases hn : n=0
    · simp [hn,oddRankinCoefficient]
    · rw [LSeries.term_def₀ hb₀,norm_mul,hcast,norm_real,Real.norm_eq_abs,
        norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      norm_num
  have hseries (t : ℝ) :
      L ⟨5,t⟩ = ∑' n : ℕ, (oddRankinCoefficient F E (n+1):ℂ)*((n+1:ℕ):ℂ)^(-((⟨5,t⟩:ℂ))) := by
    let s : ℂ := ⟨5,t⟩
    have hs : 5 ≤ s.re := le_rfl
    have hz := zeta_mul_symmetricSquare_eq_series R ram.degree_le ram.root_norm ram.local_coeff_im_zero hs
      (F.incompleteAdjoint_hasProd E (s := s) (by norm_num [s]))
    have hv : riemannZeta s*V s = LSeries aC s := by
      rw [hz,LSeries,(ha s hs).tsum_eq_zero_add,LSeries.term_zero,zero_add]
      simp only [LSeries.term_def₀ ha₀,aC,a]
    have hb : LSeriesSummable bC s := (hbSeries s hs).1
    change L s = _
    rw [show L s = d s*(riemannZeta s*V s) by dsimp [L]; rw [hGr s (by norm_num [s])]; ring,
      hv,show d s*LSeries aC s = LSeries bC s from (hbSeries s hs).2.symm,
      LSeries,hb.tsum_eq_zero_add,LSeries.term_zero,zero_add]
    simp only [LSeries.term_def₀ hb₀,hcast,s]
  have hp : ∃ D₀ : ℝ, 0 ≤ D₀ ∧ ∃ j : ℕ, ∀ z : ℂ, z.re ∈ Icc σ 5 →
      1 ≤ |z.im| → ‖L z‖ ≤ D₀*|z.im|^j := by
    refine ⟨D*N^18*2^(m+k),by positivity,m+k,fun z hz ht => ?_⟩
    apply (hmajor z hz (Or.inr ht)).trans
    calc
      _ ≤ D*N^18*(2*|z.im|)^(m+k) := by gcongr; linarith
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨hs,he⟩ := hl (D*N^18) (by positivity) (oddRankinCoefficient F E) L J ((V 1).re/2)
    (fun z _ => hJ.analyticAt z) hJ₁ (fun z _ hn => hreg z hn) hsum hseries hp
    (fun t => hmajor ⟨σ,t⟩ ⟨le_rfl,by linarith⟩ (Or.inl rfl)) X hX
  exact ⟨hs,he.trans_eq (by dsimp [N]; ring)⟩

/-- The shift to the line of real part −1/2. -/
theorem oddRankin_smoothed_error (F : TateLevelFrickeForms) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : RationalCurve) (X : ℝ), 0 < X →
      (Summable fun n => oddRankinCoefficient F E n*adjointSmallWeight X n) ∧
      |(∑' n, oddRankinCoefficient F E n*adjointSmallWeight X n) -
        (F.incompleteAdjoint E 1).re/2*X| ≤ K*(curveAlgorithmicConductor E:ℝ)^18*X^(-1/2:ℝ) :=
  F.oddRankin_smoothed_error_at (σ := -1/2) (by norm_num) (by norm_num)

/-- On the line of real part −3/4, an interval of odd squares contributes
order √X against an error of order N^18 X^(-3/4). Balancing the two
gives a uniform lower bound with exponent 36/5. -/
theorem incompleteAdjoint_lower_power_36_5 (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c / (curveAlgorithmicConductor E : ℝ) ^ (36 / 5 : ℝ) ≤
        (F.incompleteAdjoint E 1).re := by
  obtain ⟨K, hK, herr⟩ := F.oddRankin_smoothed_error_at (σ := -(3 / 4)) le_rfl (by norm_num)
  let e := Real.exp (-1)
  let A := 1 + 8 * K / e
  have he : 0 < e := Real.exp_pos _
  have hA : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨e / (128 * A), by positivity, fun E => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  have hN : 1 ≤ N :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  let P := N ^ (36 / 5 : ℝ)
  have hP : 1 ≤ P := Real.one_le_rpow hN (by norm_num)
  have hP₀ : 0 < P := zero_lt_one.trans_le hP
  let m := ⌈A * P⌉₊
  let M : ℝ := m
  have hsize : A * P ≤ M := Nat.le_ceil _
  have hm₁ : 1 ≤ M := (one_le_mul_of_one_le_of_one_le hA hP).trans hsize
  have hM : 0 < M := zero_lt_one.trans_le hm₁
  have hm : 0 < m := Nat.cast_pos.mp hM
  have hupper : M ≤ 2 * (A * P) := by
    have h := Nat.ceil_lt_add_one (mul_nonneg hA₀.le hP₀.le)
    change (⌈A * P⌉₊ : ℝ) ≤ _
    linarith [one_le_mul_of_one_le_of_one_le hA hP]
  let X := (4 * M)^2
  have hX : 0 < X := by dsimp [X]; positivity
  obtain ⟨hs, hE⟩ := herr E X hX
  obtain ⟨hpos, hsq⟩ := oddRankin_properties F E
  have hmass := odd_square_mass _ hpos hsq m hm hs
  have hscale : X ^ (-(3 / 4) : ℝ) ≤ (M ^ (3 / 2 : ℝ))⁻¹ := by
    rw [show X ^ (-(3 / 4) : ℝ) = (4 * M) ^ (-(3 / 2) : ℝ) by
      dsimp only [X]
      rw [← Real.rpow_natCast_mul (by positivity)]
      norm_num]
    rw [← Real.rpow_neg hM.le]
    exact Real.rpow_le_rpow_of_nonpos hM (by linarith) (by norm_num)
  have hbalance : 8 * K / e * N^18 ≤ M ^ (5 / 2 : ℝ) := by
    have hpow : P ^ (5 / 2 : ℝ) = N^18 := by
      dsimp only [P]
      rw [← Real.rpow_mul (zero_le_one.trans hN)]
      norm_num
    have hK' : 8 * K / e ≤ A ^ (5 / 2 : ℝ) :=
      (le_add_of_nonneg_left zero_le_one).trans (Real.self_le_rpow_of_one_le hA (by norm_num))
    calc
      _ ≤ A ^ (5 / 2 : ℝ) * N^18 := mul_le_mul_of_nonneg_right hK' (by positivity)
      _ = (A * P) ^ (5 / 2 : ℝ) := by rw [Real.mul_rpow hA₀.le hP₀.le, hpow]
      _ ≤ _ := Real.rpow_le_rpow (mul_nonneg hA₀.le hP₀.le) hsize (by norm_num)
  have herr' : K * N^18 * X ^ (-(3 / 4) : ℝ) ≤ e * M / 8 := by
    apply (mul_le_mul_of_nonneg_left hscale (by positivity : 0 ≤ K * N^18)).trans
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hM _)]
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.rpow_add_one hM.ne'] at hbalance
    rw [div_mul_eq_mul_div, div_le_iff₀ he] at hbalance
    linarith only [hbalance]
  let v := (F.incompleteAdjoint E 1).re
  let S := ∑' n, oddRankinCoefficient F E n * adjointSmallWeight X n
  have hS : S - v / 2 * X ≤ e * M / 8 := (le_abs_self _).trans (hE.trans herr')
  change M * (e / 4) ≤ S at hmass
  change S - v / 2 * (4 * M)^2 ≤ e * M / 8 at hS
  have hv : e / (64 * M) ≤ v := by
    rw [div_le_iff₀ (by positivity : 0 < 64 * M)]
    by_contra! h
    nlinarith only [mul_lt_mul_of_pos_left h hM, hmass, hS]
  change e / (128 * A) / P ≤ v
  rw [div_div]
  apply le_trans _ hv
  exact div_le_div_of_nonneg_left he.le (by positivity) (by linarith only [hupper])

/-- The previously used exponent nine follows from the stronger bound. -/
theorem incompleteAdjoint_lower_power_nine (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c/(curveAlgorithmicConductor E:ℝ)^9 ≤ (F.incompleteAdjoint E 1).re := by
  obtain ⟨c, hc, H⟩ := F.incompleteAdjoint_lower_power_36_5
  refine ⟨c, hc, fun E => le_trans ?_ (H E)⟩
  have hN : (1 : ℝ) ≤ curveAlgorithmicConductor E :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  apply div_le_div_of_nonneg_left hc.le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hN) _)
  simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le hN (by norm_num : (36/5:ℝ) ≤ 9)

/-- Lemma 3.3 for every exponent δ>36/5, with a single constant across all
rational elliptic curves, including CM and the exceptional j-fibres. -/
theorem residue_lower_of_36_5_lt (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 36/5 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let ε := δ-36/5
  have hε : 0 < ε := sub_pos.mpr hδ
  obtain ⟨a,ha,hA⟩ := F.incompleteAdjoint_lower_power_36_5
  obtain ⟨d,hd,hdel⟩ := primeFactorProduct_lower (b := 2) hε (by norm_num)
  refine ⟨a*(d*(2:ℝ)^(-ε)),by positivity,fun E => ?_⟩
  let n := curveAlgorithmicConductor E
  have hn : 0 < n := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hN : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hD := hdel (2*n) (Nat.mul_pos (by decide) hn) (2*n).primeFactors (fun _ h => h)
    (fun p => 1-(p:ℝ)⁻¹) (fun p hp => by
      have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith [inv_anti₀ (by norm_num : (0:ℝ)<2) h₂])
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hN.le] at hD
  change _ ≤ (F.incompleteAdjoint E 1).re * ∏ p ∈ (2*n).primeFactors, (1-(p:ℝ)⁻¹)
  apply le_trans (le_of_eq _) (mul_le_mul (hA E) hD (by positivity) (F.incompleteAdjoint_nonneg_at_one E))
  change a*(d*(2:ℝ)^(-ε))*(n:ℝ)^(-δ) = a/(n:ℝ)^(36/5:ℝ)*(d*((2:ℝ)^(-ε)*(n:ℝ)^(-ε)))
  rw [show -δ = -(36/5:ℝ) + -ε by dsimp [ε]; ring,Real.rpow_add hN,Real.rpow_neg hN.le]
  ring

theorem residue_lower_of_nine_lt (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 9 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E :=
  F.residue_lower_of_36_5_lt ((by norm_num : (36/5:ℝ) < 9).trans hδ)

end TateLevelFrickeForms
end
end AbcLFunctions
