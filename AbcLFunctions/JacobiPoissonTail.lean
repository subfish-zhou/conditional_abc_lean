import AbcLFunctions.JacobiCoprimePoisson

namespace AbcLFunctions
open Finset
open scoped FourierTransform SchwartzMap

/-- The same constant controls every subseries lying beyond the frequency
threshold B, on every lattice of positive spacing a. -/
theorem schwartz_lattice_tail_bound (W : 𝓢(ℝ,ℂ)) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (a B : ℝ), 0 < a → 0 < B → ∀ (P : ℤ → Prop) [DecidablePred P],
      (∀ m, P m → B ≤ |(m:ℝ)|) →
      ‖∑' m : ℤ, if P m then W ((m:ℝ)*a) else 0‖ ≤ K/(a^(A+2)*B^A) := by
  let K := (SchwartzMap.seminorm ℝ (A+2) 0) W
  let g (m : ℤ) := ((m:ℝ)^2)⁻¹
  have hg : Summable g := by
    have h := Real.summable_abs_int_rpow one_lt_two
    convert h using 2 with m
    rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs]
  have gpos (m : ℤ) : 0 ≤ g m := by dsimp [g]; positivity
  have hK : 0 ≤ K := apply_nonneg _ _
  have hg0 : 0 ≤ ∑' m : ℤ,g m := tsum_nonneg gpos
  refine ⟨1+K*∑' m : ℤ,g m,by positivity,?_⟩
  intro a B ha hB P inst hp
  let den := a^(A+2)*B^A
  have hden : 0 < den := by dsimp only [den]; positivity
  let F (m : ℤ) := if P m then W ((m:ℝ)*a) else 0
  have hle (m : ℤ) : ‖F m‖ ≤ K/den*g m := by
    by_cases h : P m
    · have hn : 0 < |(m:ℝ)| := hB.trans_le (hp m h)
      have hs := SchwartzMap.norm_pow_mul_le_seminorm ℝ W (A+2) ((m:ℝ)*a)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos ha,mul_pow,pow_add] at hs
      have hB' := pow_le_pow_left₀ hB.le (hp m h) A
      have hm : ‖W ((m:ℝ)*a)‖*(den*|(m:ℝ)|^2) ≤ K := by
        apply le_trans _ hs
        dsimp only [den]
        calc
          _ ≤ ‖W ((m:ℝ)*a)‖*((a^(A+2)*|(m:ℝ)|^A)*|(m:ℝ)|^2) := by gcongr
          _ = _ := by ring
      dsimp only [F,g]
      rw [ite_eq_left h,←sq_abs (m:ℝ), ←div_eq_mul_inv, div_div]
      exact (le_div_iff₀ (mul_pos hden (pow_pos hn _))).mpr hm
    · simp only [F,ite_eq_right h,norm_zero]
      exact mul_nonneg (div_nonneg hK hden.le) (gpos _)
  have hb := hg.mul_left (K/den)
  have hF := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  calc
    _ ≤ ∑' m : ℤ, ‖F m‖ := norm_tsum_le_tsum_norm hF
    _ ≤ ∑' m : ℤ, K/den*g m := hF.tsum_le_tsum hle hb
    _ ≤ _ := by
      rw [tsum_mul_left]
      apply (le_div_iff₀ hden).mpr
      field_simp [hden.ne']
      nlinarith only [hden]

/-- Nonzero frequencies of absolute value at most L. -/
noncomputable def boundedSchwartzSum (W : 𝓢(ℝ,ℂ)) (a L : ℝ) : ℂ :=
  ∑' l : ℤ, if l≠0 ∧ |(l:ℝ)|≤L then W ((l:ℝ)*a) else 0

private theorem punctured_split (W : 𝓢(ℝ,ℂ)) {a L : ℝ} (ha : 0 < a) (hL : 0 < L) :
    puncturedSchwartzSum W a - boundedSchwartzSum W a L =
    ∑' l : ℤ, if L < |(l:ℝ)| then W ((l:ℝ)*a) else 0 := by
  have h := schwartz_summable_scaled_lattice W (inv_pos.mpr ha)
  simp only [div_inv_eq_mul] at h
  have hu (P : ℤ → Prop) [DecidablePred P] :
      Summable (fun l : ℤ => if P l then W ((l:ℝ)*a) else 0) := by
    apply Summable.of_norm
    apply h.norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro l
    split_ifs <;> simp
  apply sub_eq_iff_eq_add.mpr
  dsimp only [puncturedSchwartzSum,boundedSchwartzSum]
  rw [← (hu (fun l => L < |(l:ℝ)|)).tsum_add (hu (fun l => l≠0 ∧ |(l:ℝ)|≤L))]
  apply tsum_congr
  intro l
  by_cases hz : l = 0
  · simp [hz,hL.le.not_gt]
  · by_cases hlow : |(l:ℝ)| ≤ L <;> simp [hz,hlow,not_lt.mpr,lt_of_not_ge]

private theorem nonzero_one_le_abs (l : ℤ) (hl : l≠0) : 1 ≤ |(l:ℝ)| := by
  exact_mod_cast (show (0:ℤ) < |l| from abs_pos.mpr hl)

private theorem punctured_bound (W : 𝓢(ℝ,ℂ)) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ a : ℝ, 0 < a →
      ‖puncturedSchwartzSum W a‖ ≤ K/a^(A+2) ∧ ∀ L : ℝ, 0 < L →
      ‖puncturedSchwartzSum W a - boundedSchwartzSum W a L‖ ≤ K/(a^(A+2)*L^A) := by
  obtain ⟨K,hK,h⟩ := schwartz_lattice_tail_bound W A
  refine ⟨K,hK,fun a ha => ⟨?_,?_⟩⟩
  · simpa only [puncturedSchwartzSum,ite_not,one_pow,mul_one] using
      h a 1 ha zero_lt_one (fun l => l≠0) nonzero_one_le_abs
  · intro L hL
    rw [punctured_split W ha hL]
    exact h a L ha hL _ (fun _ hl => le_of_lt hl)

private theorem card_below (s : Finset ℕ) {Y : ℝ} (hY : 0 ≤ Y)
    (hs : ∀ d ∈ s, 0 < d ∧ (d:ℝ)≤Y) : (s.card:ℝ) ≤ Y := by
  have h := card_le_card (show s ⊆ Icc 1 ⌊Y⌋₊ from
    fun d hd => mem_Icc.mpr ⟨(hs d hd).1,Nat.le_floor (hs d hd).2⟩)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (by exact_mod_cast h : (s.card:ℝ) ≤ ⌊Y⌋₊).trans (Nat.floor_le hY)

private theorem inv_sq_above (s : Finset ℕ) {Y : ℝ} (hY : 0 < Y)
    (hs : ∀ d ∈ s, Y < (d:ℝ)) : (∑ d ∈ s, ((d:ℝ)^2)⁻¹) ≤ 2/Y := by
  let M := s.sup id + 1
  have hsub : s ⊆ Ioo ⌊Y⌋₊ M := by
    intro d hd
    exact mem_Ioo.mpr ⟨(Nat.floor_lt hY.le).mpr (hs d hd),
      Nat.lt_succ_of_le (le_sup (f:=id) hd)⟩
  calc
    _ ≤ ∑ d ∈ Ioo ⌊Y⌋₊ M, ((d:ℝ)^2)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 2/((⌊Y⌋₊:ℝ)+1) := sum_Ioo_inv_sq_le _ _
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hY (Nat.lt_floor_add_one Y).le


private theorem mobius_norm_le (d : ℕ) : ‖(ArithmeticFunction.moebius d:ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))

private theorem sum_card_bound (s : Finset ℕ) (f : ℕ → ℂ) {Y B : ℝ} (hY : 0 ≤ Y) (hB : 0 ≤ B)
    (hs : ∀ d ∈ s, 0 < d ∧ (d:ℝ)≤Y) (hf : ∀ d ∈ s, ‖f d‖ ≤ B) :
    ‖∑ d ∈ s,f d‖ ≤ Y*B := by
  calc
    _ ≤ ∑ d ∈ s,‖f d‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ s,B := sum_le_sum hf
    _ = (s.card:ℝ)*B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_below s hY hs) hB

private theorem bound_low_domains {A : ℕ} {K a J : ℝ} (hK : 0 ≤ K)
    (ha : 1 ≤ a) (hJ : 0 < J) (hJa : J ≤ a) :
    a*(K/a^(A+2+2)) ≤ K/J^A := by
  have hp := zero_lt_one.trans_le ha
  have hpow := pow_le_pow_left₀ hJ.le hJa A
  apply (le_div_iff₀ (pow_pos hJ A)).mpr
  rw [mul_div_assoc',div_mul_eq_mul_div,div_le_iff₀ (pow_pos hp _)]
  calc
    _ ≤ a*K*a^A := by gcongr
    _ = K*(a^A*a) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [←pow_succ]
      exact pow_le_pow_right₀ ha (by omega)

private theorem bound_high_domains {A : ℕ} {K X d J : ℝ} (hK : 0 ≤ K)
    (hX : 0 < X) (hd : 0 < d) (hJ : 0 < J) (ha : 1 ≤ d/X) (hJa : J ≤ d/X) :
    K/(d/X)^(A+2+2) ≤ K/J^A * X^2 * (d^2)⁻¹ := by
  have hp := div_pos hd hX
  have hh : J^A*(d/X)^2 ≤ (d/X)^(A+2+2) := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ.le hJa A) (sq_nonneg _)).trans
    rw [←pow_add]
    exact pow_le_pow_right₀ ha (by omega)
  calc
    _ ≤ K/(J^A*(d/X)^2) := div_le_div_of_nonneg_left hK (by positivity) hh
    _ = _ := by field_simp

private theorem bound_middle_domains {A : ℕ} {K a t J L : ℝ} (hK : 0 ≤ K)
    (ha : 0 < a) (ht : 1 ≤ t) (hJ : 0 < J) (hJt : J ≤ t)
    (hat : 1 ≤ a*t) (hL : t^2 ≤ L) :
    a*(K/(a^(A+2+2)*L^(A+2))) ≤ (K/J^A)/t := by
  have ht' := zero_lt_one.trans_le ht
  have hL' := (pow_pos ht' 2).trans_le hL
  have hb : J^A*t ≤ a^(A+3)*L^(A+2) := by
    calc
      _ ≤ t^A*t := by gcongr
      _ ≤ (a*t)^(A+3)*(t^A*t) :=
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hat)
      _ = a^(A+3)*(t^2)^(A+2) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr
  have h := div_le_div_of_nonneg_left hK (mul_pos (pow_pos hJ A) ht') hb
  calc
    _ = K/(a^(A+3)*L^(A+2)) := by
      rw [show A+2+2 = (A+3)+1 by omega,pow_succ]
      field_simp
    _ ≤ _ := h.trans_eq (div_div ..).symm

/-- In the Fourier convention of (15), the zero mode is the ordinary integral. -/
theorem schwartz_fourier_zero_integral (W : 𝓢(ℝ,ℂ)) : (𝓕 W) 0 = ∫ x : ℝ,W x := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simp

/-- Four explicit terms on the right of Heath--Brown (15), before the error. -/
noncomputable def coprimePoissonApproximation (k : ℕ) (W : 𝓢(ℝ,ℂ)) (X U Y L : ℝ) : ℂ :=
  let low := k.divisors.filter (fun d : ℕ => (d:ℝ)≤Y)
  let high := k.divisors.filter (fun d : ℕ => ¬(d:ℝ)≤Y)
  ((k.totient:ℂ)/k)*X*(𝓕 W) 0 - W 0*(∑ d ∈ low,(ArithmeticFunction.moebius d:ℂ)) -
    (∑ d ∈ high, (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)*(𝓕 W) 0) +
    ∑ d ∈ low.filter (fun d : ℕ => ¬(d:ℝ)≤U),
      (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)*boundedSchwartzSum (𝓕 W) (X/d) L

set_option maxHeartbeats 600000 in
/-- Heath--Brown (1995), Lemma 13, with uniform error K(W,A) X/J^A. -/
theorem heathBrown_coprime_poisson_error_nat (W : 𝓢(ℝ,ℂ)) (A : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (U X Y J L : ℝ),
      0 < U → U ≤ X → X ≤ Y → 0 < J → J ≤ X/U → J ≤ Y/X → (Y/X)^2 ≤ L →
      ‖(∑' n : ℤ,if k.Coprime n.natAbs then W ((n:ℝ)/X) else 0) -
        coprimePoissonApproximation k W X U Y L‖ ≤ K*X/J^A := by
  classical
  obtain ⟨B,hB,hb⟩ := punctured_bound (𝓕 W) (A+2)
  obtain ⟨C,hC,hc⟩ := punctured_bound W (A+2)
  refine ⟨2*(B+C),by positivity,?_⟩
  intro k hk U X Y J L hU hUX hXY hJ hJU hJY hL
  have hX := hU.trans_le hUX
  have hY := hX.trans_le hXY
  have ht := (one_le_div hX).mpr hXY
  have hL' := (pow_pos (div_pos hY hX) 2).trans_le hL
  let low := k.divisors.filter (fun d : ℕ => (d:ℝ)≤Y)
  let high := k.divisors.filter (fun d : ℕ => ¬(d:ℝ)≤Y)
  let small := low.filter (fun d : ℕ => (d:ℝ)≤U)
  let mid := low.filter (fun d : ℕ => ¬(d:ℝ)≤U)
  let u (d : ℕ) : ℂ := (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)
  let v (d : ℕ) := u d*puncturedSchwartzSum (𝓕 W) (X/d)
  let appr (d : ℕ) := u d*boundedSchwartzSum (𝓕 W) (X/d) L
  let err (d : ℕ) := (ArithmeticFunction.moebius d:ℂ)*puncturedSchwartzSum W (d/X)
  have ubd (d : ℕ) (hd : d ∈ low) : ‖u d‖ ≤ X/d := by
    simp only [u,norm_mul,Complex.norm_of_nonneg (div_nonneg hX.le (Nat.cast_nonneg _))]
    exact mul_le_of_le_one_left (by positivity) (mobius_norm_le d)
  have hs : ‖∑ d ∈ small,v d‖ ≤ X*(B/J^A) := by
    apply sum_card_bound _ _ hX.le (by positivity)
    · intro d hd
      obtain ⟨hy,hu⟩ := mem_filter.mp hd
      exact ⟨Nat.pos_of_mem_divisors (mem_filter.mp hy).1,hu.trans hUX⟩
    · intro d hd
      obtain ⟨hy,hu⟩ := mem_filter.mp hd
      have hd' := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors (mem_filter.mp hy).1) : 0 < (d:ℝ))
      dsimp only [v]
      rw [norm_mul]
      apply (mul_le_mul (ubd d hy) (hb _ (div_pos hX hd')).1 (norm_nonneg _) (by positivity)).trans
      exact bound_low_domains hB.le ((one_le_div hd').mpr (hu.trans hUX)) hJ
        (hJU.trans (div_le_div_of_nonneg_left hX.le hd' hu))
  have hm : ‖∑ d ∈ mid,(v d-appr d)‖ ≤ X*(B/J^A) := by
    have hh : ‖∑ d ∈ mid,(v d-appr d)‖ ≤ Y*((B/J^A)/(Y/X)) := by
      apply sum_card_bound _ _ hY.le (by positivity)
      · intro d hd
        have hl := mem_filter.mp (mem_filter.mp hd).1
        exact ⟨Nat.pos_of_mem_divisors hl.1,hl.2⟩
      · intro d hd
        have hy : d ∈ low := (mem_filter.mp hd).1
        have hdiv := mem_filter.mp hy
        have hd' := (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hdiv.1) : 0 < (d:ℝ))
        dsimp only [v,appr]
        rw [← mul_sub,norm_mul]
        apply (mul_le_mul (ubd d hy) ((hb _ (div_pos hX hd')).2 L hL')
          (norm_nonneg _) (by positivity)).trans
        apply bound_middle_domains hB.le (div_pos hX hd') ht hJ hJY _ hL
        rw [show X/d*(Y/X) = Y/d by field_simp]
        exact (one_le_div hd').mpr hdiv.2
    exact hh.trans_eq (by field_simp)
  have hh : ‖∑ d ∈ high,err d‖ ≤ 2*X*(C/J^A) := by
    have hlarge (d : ℕ) (hd : d ∈ high) : Y < (d:ℝ) := lt_of_not_ge (mem_filter.mp hd).2
    have hh' := inv_sq_above high hY hlarge
    calc
      _ ≤ ∑ d ∈ high, ‖err d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ high,(C/J^A*X^2)*((d:ℝ)^2)⁻¹ := by
        apply sum_le_sum
        intro d hd
        have hYd := hlarge d hd
        have hd' := hY.trans hYd
        let a := (d:ℝ)/X
        dsimp only [err]
        rw [norm_mul]
        apply (mul_le_of_le_one_left (norm_nonneg _) (mobius_norm_le d)).trans
        apply ((hc _ (div_pos hd' hX)).1).trans
        exact bound_high_domains hC.le hX hd' hJ ((one_le_div hX).mpr (hXY.trans hYd.le))
          (hJY.trans (div_le_div_of_nonneg_right hYd.le hX.le))
      _ ≤ (C/J^A*X^2)*(2/Y) := by rw [←mul_sum]; gcongr
      _ ≤ _ := by
        have hscale := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) hX hXY
        calc
          _ ≤ (C/J^A*X^2)*(2/X) := by gcongr
          _ = _ := by field_simp
  have he : (∑' n : ℤ,if k.Coprime n.natAbs then W ((n:ℝ)/X) else 0) -
      coprimePoissonApproximation k W X U Y L =
      (∑ d ∈ small,v d) + (∑ d ∈ mid,(v d-appr d)) + ∑ d ∈ high,err d := by
    rw [heathBrown_coprime_poisson_main_terms hk W hX Y]
    dsimp only [coprimePoissonApproximation]
    change _-_-_+(∑ d ∈ low,v d)+(∑ d ∈ high,err d)-(_-_-_+(∑ d ∈ mid,appr d)) = _
    rw [←sum_filter_add_sum_filter_not low (fun d : ℕ => (d:ℝ)≤U) v,sum_sub_distrib]
    change _-_-_+((∑ d ∈ small,v d)+(∑ d ∈ mid,v d))+(∑ d ∈ high,err d)-
      (_-_-_+(∑ d ∈ mid,appr d)) = _
    ring
  rw [he]
  calc
    _ ≤ (‖∑ d ∈ small,v d‖+‖∑ d ∈ mid,(v d-appr d)‖)+‖∑ d ∈ high,err d‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := (add_le_add (add_le_add hs hm) hh).trans_eq (by ring)

/-- The frequency truncation is a finite sum, also for nonintegral L. -/
theorem boundedSchwartzSum_eq_finite (W : 𝓢(ℝ,ℂ)) (a L : ℝ) :
    boundedSchwartzSum W a L = ∑ l ∈ (Icc (-⌈L⌉) ⌈L⌉).filter (fun l : ℤ => l≠0 ∧ |(l:ℝ)|≤L),
      W ((l:ℝ)*a) := by
  let s := (Icc (-⌈L⌉) ⌈L⌉).filter (fun l : ℤ => l≠0 ∧ |(l:ℝ)|≤L)
  have hin (l : ℤ) (h : l≠0 ∧ |(l:ℝ)| ≤ L) : l ∈ s := by
    have hh := abs_le.mp (h.2.trans (Int.le_ceil L))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact_mod_cast hh.1,by exact_mod_cast hh.2⟩,h⟩
  dsimp only [boundedSchwartzSum]
  rw [tsum_eq_sum (s:=s) (fun i hi => ite_eq_right (fun h => hi (hin i h)))]
  exact sum_congr rfl (fun _ hi => ite_eq_left (mem_filter.mp hi).2)

/-- The real-exponent form of Heath--Brown (15), uniform in k and in
both divisor cutoffs, the scale, and the frequency cutoff. -/
theorem heathBrown_coprime_poisson_error (W : 𝓢(ℝ,ℂ)) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (U X Y J L : ℝ),
      0 < U → U ≤ X → X ≤ Y → 0 < J → J ≤ X/U → J ≤ Y/X → (Y/X)^2 ≤ L →
      ‖(∑' n : ℤ,if k.Coprime n.natAbs then W ((n:ℝ)/X) else 0) -
        coprimePoissonApproximation k W X U Y L‖ ≤ K*X/J^A := by
  obtain ⟨K,hK,h⟩ := heathBrown_coprime_poisson_error_nat W ⌈A⌉₊
  refine ⟨K,hK,?_⟩
  intro k hk U X Y J L hU hUX hXY hJ hJU hJY hL
  have hX := hU.trans_le hUX
  let J' := max J 1
  have hJ' : 1 ≤ J' := le_max_right _ _
  have hJ'p := zero_lt_one.trans_le hJ'
  have hh := h k hk U X Y J' L hU hUX hXY hJ'p (max_le hJU ((one_le_div hU).mpr hUX))
    (max_le hJY ((one_le_div hX).mpr hXY)) hL
  apply hh.trans
  apply div_le_div_of_nonneg_left (mul_nonneg hK.le hX.le) (Real.rpow_pos_of_pos hJ _)
  rw [←Real.rpow_natCast]
  exact (Real.rpow_le_rpow hJ.le (le_max_left J 1) hA.le).trans
    (Real.rpow_le_rpow_of_exponent_le hJ' (Nat.le_ceil A))

end AbcLFunctions
