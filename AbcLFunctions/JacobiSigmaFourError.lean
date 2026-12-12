import AbcLFunctions.JacobiDyadicCorrection

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap
noncomputable section

/-- The zero-frequency kernel in Σ₄ for the common column divisor Δ. -/
def sigmaFourZero (W : 𝓢(ℝ,ℂ)) (M : ℝ) (Δ v q : ℕ) : ℂ :=
  (↑(q*Δ).totient:ℂ)/(2*(q*Δ))*Real.sqrt (M/v)*(∫ x in Set.Ioi (0:ℝ),W (x^2))

private theorem sigmaFourBox_add (rows cols : Finset ℕ) (a : ℕ → ℂ) (f g : ℕ → ℕ → ℂ) :
    sigmaFourBox rows cols a (fun v q => f v q+g v q) =
      sigmaFourBox rows cols a f+sigmaFourBox rows cols a g := by
  simp only [sigmaFourBox,mul_add,←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  split <;> simp_all

/-- After removing the zero-frequency term, each v-band is controlled by
the same bound in K, including its Poisson truncation and both divisor terms. -/
theorem sigmaFourBox_band_error (W : 𝓢(ℝ,ℂ)) (hw : W 0=0) {ξ : ℝ} (hξ : 1≤ξ)
    (adm : AdmissibleExponent ξ) {η : ℝ} (hη : 0<η) :
    ∃ C A : ℝ,0<C ∧ 0<A ∧ ∀ {M B : ℝ} {K H Δ : ℕ}, 0<H → Odd Δ → 1≤B →
      B≤(K:ℝ) → (K:ℝ)≤M → 2≤(M*H)^η →
      ∀ (rows cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ v∈rows,Odd v ∧ Squarefree v ∧ B≤(v:ℝ) ∧ (v:ℝ)≤2*B) →
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ n≤H ∧ (2*Δ).Coprime n) →
      ‖sigmaFourBox rows cols a (fun v q => sigmaFive W M Δ q v) -
        sigmaFourBox rows cols a (sigmaFourZero W M Δ)‖ ≤
        C*∑ n∈cols,‖a n‖^2 +
        A*((2*Δ).divisors.card:ℝ)*((Nat.log 2 H:ℝ)+1)^2*((2*M)*H)^η*((M*H)^η)^4 *
          Δ*((2:ℝ)^ξ*Real.sqrt M*(K:ℝ)^(ξ-1/2)+H)*∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
  obtain ⟨C,hC,hp⟩ := sigmaFourBox_poisson_power_saving W hw hη (R:=0) le_rfl
  obtain ⟨A,hA,ha⟩ := sigmaFourBox_correction_bound W hξ adm hη
  refine ⟨C,A,hC,hA,?_⟩
  intro M B K H Δ hH hΔ hB hBK hKM ht rows cols a hr hc
  let t := (M*H)^η
  let b := Real.sqrt (M/B)
  let X (v : ℕ) := Real.sqrt (M/v)
  let P := sigmaFourZero W M Δ
  let Q (v q : ℕ) := sigmaFiveCorrection W (2*q*Δ) (X v) (b/t) (b*t) (t^3)
  have hb' := zero_lt_one.trans_le hB
  have hBM := hBK.trans hKM
  have hM := hb'.trans_le hBM
  have ht' : 1≤t := (by norm_num : (1:ℝ)≤2).trans ht
  have hH' : (1:ℝ)≤H := by exact_mod_cast hH
  have hd : 0<Δ := Nat.pos_of_ne_zero (by intro z; simp [z] at hΔ)
  have hb : 0<b := Real.sqrt_pos.mpr (div_pos hM hb')
  have htY : b/t≤b*t := (div_le_self hb.le ht').trans (le_mul_of_one_le_right hb.le ht')
  have h := hp (N:=H) (Δ:=Δ) hB hBM hH' ht hΔ rows cols a (fun v hv => (hr v hv).2.2)
    (fun n hn => ⟨(hc n hn).1,(show (n:ℝ)≤H by exact_mod_cast (hc n hn).2.2.1).trans (by linarith)⟩)
  change ‖sigmaFourBox rows cols a (fun v q => sigmaFive W M Δ q v) -
    sigmaFourBox rows cols a (fun v q => P v q+Q v q)‖≤_ at h
  rw [sigmaFourBox_add,Real.rpow_zero,div_one] at h
  have hj := ha (T:=2*B) (t:=t) (Y:=b*t) (L:=t^3) hH hd (by linarith) hb ht' htY (one_le_pow₀ ht')
    rows cols a X (fun v hv => ⟨(hr v hv).1,(hr v hv).2.1,(hr v hv).2.2.2⟩) hc
    (fun v hv => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM.le hb' (hr v hv).2.2.1)⟩)
  have hsize : b*(2*B)^ξ ≤ (2:ℝ)^ξ*Real.sqrt M*(K:ℝ)^(ξ-1/2) := by
    rw [Real.mul_rpow (by norm_num) hb'.le]
    dsimp only [b]
    rw [Real.sqrt_div hM.le]
    calc
      _ = (2:ℝ)^ξ*Real.sqrt M*B^(ξ-1/2) := by rw [Real.rpow_sub hb',←Real.sqrt_eq_rpow];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb'.le hBK (by linarith)) (by positivity)
  have hQ : ‖sigmaFourBox rows cols a Q‖ ≤ _ := hj
  change ‖sigmaFourBox rows cols a (fun v q => sigmaFive W M Δ q v) - sigmaFourBox rows cols a P‖ ≤ _
  rw [(show ∀ u v w : ℂ,u-v=(u-(v+w))+w by intros;ring) _ _ (sigmaFourBox rows cols a Q)]
  apply (norm_add_le _ _).trans
  apply add_le_add h
  apply hQ.trans
  change A*_*_*((2*B)*H)^η*t^3*t*Δ*(b*(2*B)^ξ+H)*_ ≤ A*_*_*((2*M)*H)^η*t^4*Δ*_*_
  rw [mul_assoc _ (t^3) t,←pow_succ]
  have hbase : 2*B*(H:ℝ) ≤ 2*M*(H:ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hBM]) (Nat.cast_nonneg _)
  have hpow := Real.rpow_le_rpow (by positivity : 0≤2*B*(H:ℝ)) hbase hη.le
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
  apply mul_le_mul _ (add_le_add hsize (le_refl (H:ℝ))) (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

/-- The entire Σ₄ after the square-part substitution and subtraction of
the actual M₄ of the paper, including the common analytic factor.
All three logarithmic counts and the remaining divisor weights are explicit. -/
theorem sigmaFour_full_error (W : 𝓢(ℝ,ℂ)) (hw : W 0=0) {ξ : ℝ} (hξ : 1≤ξ)
    (adm : AdmissibleExponent ξ) {η : ℝ} (hη : 0<η) :
    ∃ C A : ℝ,0<C ∧ 0<A ∧ ∀ {M : ℝ} {K H Δ : ℕ}, 0<H → 0<K → Odd Δ →
      (K:ℝ)≤M → 2≤(M*H)^η →
      ∀ (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ n≤H ∧ (2*Δ).Coprime n) →
      let rows := (Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v)
      ‖sigmaFourBox rows cols a (fun v q => sigmaFive W M Δ q v) -
        (((Real.sqrt M:ℂ)*(∫ x in Set.Ioi (0:ℝ),W (x^2))/2)*leadingForm cols a (leadingFour Δ K))‖ ≤
        ((Nat.log 2 K:ℝ)+1)*(C*∑ n∈cols,‖a n‖^2 +
        A*((2*Δ).divisors.card:ℝ)*((Nat.log 2 H:ℝ)+1)^2*((2*M)*H)^η*((M*H)^η)^4 *
          Δ*((2:ℝ)^ξ*Real.sqrt M*(K:ℝ)^(ξ-1/2)+H)*∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2) := by
  obtain ⟨C,A,hC,hA,hb⟩ := sigmaFourBox_band_error W hw hξ adm hη
  refine ⟨C,A,hC,hA,?_⟩
  intro M K H Δ hH hK hΔ hKM ht cols a hc rows
  let R (k : ℕ) := rows.filter (fun v => Nat.log 2 v=k)
  let B (k : ℕ) : ℝ := 2^k
  have hM : 0<M := (Nat.cast_pos.mpr hK).trans_le hKM
  have hcop (n : ℕ) (hn : n∈cols) : Δ.Coprime n :=
    (hc n hn).2.2.2.coprime_dvd_left (dvd_mul_left ..)
  rw [←sigmaFourBox_leadingFour hM.le cols a hcop]
  let F := fun v q => sigmaFive W M Δ q v
  let G := sigmaFourZero W M Δ
  change ‖sigmaFourBox rows cols a F-sigmaFourBox rows cols a G‖ ≤ _
  have hpart (f : ℕ → ℕ → ℂ) : sigmaFourBox rows cols a f = ∑ k∈divisorBands K,sigmaFourBox (R k) cols a f := by
    unfold sigmaFourBox
    apply (sum_fiberwise_of_maps_to (g:=Nat.log 2) (t:=divisorBands K) (fun _ hv =>
      mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp (mem_filter.mp hv).1).2))) _).symm
  rw [hpart F,hpart G,←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  let V := C*∑ n∈cols,‖a n‖^2 +
        A*((2*Δ).divisors.card:ℝ)*((Nat.log 2 H:ℝ)+1)^2*((2*M)*H)^η*((M*H)^η)^4 *
          Δ*((2:ℝ)^ξ*Real.sqrt M*(K:ℝ)^(ξ-1/2)+H)*∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2
  calc
    _ ≤ ∑ _∈divisorBands K,V := by
      apply sum_le_sum
      intro k hk
      have hBk : B k≤K := by
        dsimp only [B]
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt_succ (mem_range.mp hk))).trans
          (Nat.pow_log_le_self 2 hK.ne')
      apply hb hH hΔ (show 1≤B k from one_le_pow₀ (by norm_num)) hBk hKM ht (R k) cols a _ hc
      intro v hv
      obtain ⟨hv,he⟩ := mem_filter.mp hv
      obtain ⟨hv,hs,_,ho⟩ := mem_filter.mp hv
      have h := divisorBand_bounds (mem_filter.mpr ⟨hv,he⟩ : v∈divisorBand K k)
      refine ⟨ho,hs,?_,?_⟩ <;> dsimp only [B]
      · exact_mod_cast h.1
      · exact_mod_cast h.2.le
    _ = _ := by simp only [V,sum_const,nsmul_eq_mul,divisorBands,card_range,Nat.cast_add,Nat.cast_one]

end
end AbcLFunctions.HeathBrown
