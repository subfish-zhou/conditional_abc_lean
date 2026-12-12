import AbcLFunctions.JacobiCorrectionScale

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap ComplexConjugate
noncomputable section

def divisorBands (H : ℕ) := range (Nat.log 2 H+1)
def divisorBand (H k : ℕ) := (Icc 1 H).filter (fun i => Nat.log 2 i=k)

private theorem sum_divisorBands (H : ℕ) (f : ℕ → ℂ) :
    ∑ i∈Icc 1 H,f i = ∑ k∈divisorBands H,∑ i∈divisorBand H k,f i :=
  (sum_fiberwise_of_maps_to (g:=Nat.log 2) (t:=divisorBands H) (fun _ hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (mem_Icc.mp hi).2))) f).symm

theorem divisorBand_bounds {H k i : ℕ} (hi : i∈divisorBand H k) :
    2^k ≤ i ∧ i < 2*2^k := by
  obtain ⟨hm,rfl⟩ := mem_filter.mp hi
  exact ⟨Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp (mem_Icc.mp hm).1),
    by simpa only [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<2) i⟩

private theorem divisorBand_card (H k : ℕ) : (divisorBand H k).card ≤ 2*2^k :=
  (card_le_card (show divisorBand H k ⊆ range (2*2^k) from fun _ hi => mem_range.mpr (divisorBand_bounds hi).2)).trans_eq (card_range _)

def correctionBlock (W : 𝓢(ℝ,ℂ)) (X : ℕ → ℝ) (U Y L : ℝ)
    (rows cols : Finset ℕ) (a : ℕ → ℂ) (H e k l : ℕ) : ℂ :=
  ∑ s∈Icc 1 H,∑ i∈divisorBand H k,∑ j∈divisorBand H l,∑ v∈rows,
    ((ArithmeticFunction.moebius s:ℂ)*correctionWeight W (X v) U Y L (e*(i*j)))*
      correctionColumn cols a v i s*conj (correctionColumn cols a v j s)

/-- An exact partition of both divisor variables, inclusive of the last partial band. -/
theorem sigmaFourBox_eq_correctionBlocks {Δ H : ℕ} (W : 𝓢(ℝ,ℂ))
    (rows cols : Finset ℕ) (a : ℕ → ℂ) (X : ℕ → ℝ) (U Y L : ℝ)
    (hc : ∀ n∈cols,0<n ∧ n≤H ∧ (2*Δ).Coprime n) :
    sigmaFourBox rows cols a (fun v q => sigmaFiveCorrection W (2*q*Δ) (X v) U Y L) =
      ∑ e∈(2*Δ).divisors,∑ k∈divisorBands H,∑ l∈divisorBands H,correctionBlock W X U Y L rows cols a H e k l := by
  rw [sigmaFourBox_correction_factorization W rows cols a X U Y L hc,sum_comm]
  apply sum_congr rfl
  intro e _
  let f (i j s v : ℕ) :=
    ((ArithmeticFunction.moebius s:ℂ)*correctionWeight W (X v) U Y L (e*(i*j)))*
      correctionColumn cols a v i s*conj (correctionColumn cols a v j s)
  have he (i j v : ℕ) : correctionWeight W (X v) U Y L (e*(i*j)) *
      (∑ s∈Icc 1 H,(ArithmeticFunction.moebius s:ℂ)*correctionColumn cols a v i s*conj (correctionColumn cols a v j s)) =
      ∑ s∈Icc 1 H,f i j s v := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s _
    dsimp [f]
    ring
  simp_rw [he]
  calc
    _ = ∑ i∈Icc 1 H,∑ j∈Icc 1 H,∑ s∈Icc 1 H,∑ v∈rows,f i j s v := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
    _ = _ := by
      rw [sum_divisorBands H]
      apply sum_congr rfl
      intro k _
      conv_lhs => arg 2; ext i; rw [sum_divisorBands H]
      rw [sum_comm]
      apply sum_congr rfl
      intro l _
      unfold correctionBlock
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]

/-- The complete two-divisor correction to Σ₄, without selecting a
representative divisor pair. t is the separation parameter b/U. -/
theorem sigmaFourBox_correction_bound (W : 𝓢(ℝ,ℂ)) {ξ : ℝ} (hξ : 1≤ξ)
    (adm : AdmissibleExponent ξ) {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ {H Δ : ℕ} {T b t Y L : ℝ}, 0<H → 0<Δ → 1≤T → 0<b →
      1≤t → b/t≤Y → 1≤L → ∀ (rows cols : Finset ℕ) (a : ℕ → ℂ) (X : ℕ → ℝ),
      (∀ v∈rows,Odd v ∧ Squarefree v ∧ (v:ℝ)≤T) →
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ n≤H ∧ (2*Δ).Coprime n) →
      (∀ v∈rows,0≤X v ∧ X v≤b) →
      ‖sigmaFourBox rows cols a (fun v q => sigmaFiveCorrection W (2*q*Δ) (X v) (b/t) Y L)‖ ≤
        C*((2*Δ).divisors.card:ℝ)*((Nat.log 2 H:ℝ)+1)^2*(T*H)^η*L*t*Δ*(b*T^ξ+H)*
          ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
  obtain ⟨C,hC,hbox⟩ := correction_box_of_admissible W hξ adm hη
  refine ⟨16*C,by positivity,?_⟩
  intro H Δ T b t Y L hH hΔ hT hb ht htY hL rows cols a X hr hc hx
  let m := ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2
  let Z := C*(T*H)^η*L
  let V := Z*(16*t*Δ*(b*T^ξ+H))*m
  have hT' := zero_lt_one.trans_le hT
  have ht' := zero_lt_one.trans_le ht
  have hm : 0≤m := sum_nonneg fun _ _ => by positivity
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have hV : 0≤V := by dsimp [V]; positivity
  let block := correctionBlock W X (b/t) Y L rows cols a H
  have hblock (e : ℕ) (he : e∈(2*Δ).divisors) (k : ℕ) (hk : k∈divisorBands H)
      (l : ℕ) (hl : l∈divisorBands H) : ‖block e k l‖≤V := by
    let D (n : ℕ) : ℝ := 2^n
    have hD (n : ℕ) : 1≤D n := one_le_pow₀ (by norm_num)
    have hDH (n : ℕ) (hn : n∈divisorBands H) : D n≤H := by
      dsimp only [D]
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_lt_succ (mem_range.mp hn))).trans (Nat.pow_log_le_self 2 hH.ne')
    have hlow (n i : ℕ) (hi : i∈divisorBand H n) : D n ≤ (i:ℝ) := by dsimp only [D]; exact_mod_cast (divisorBand_bounds hi).1
    have hhigh (n i : ℕ) (hi : i∈divisorBand H n) : (i:ℝ) ≤ 2*D n := by dsimp only [D]; exact_mod_cast (divisorBand_bounds hi).2.le
    have hcard (n : ℕ) : ((divisorBand H n).card:ℝ) ≤ 2*D n := by dsimp only [D]; exact_mod_cast divisorBand_card H n
    by_cases hactive : ∃ v∈rows,∃ i∈divisorBand H k,∃ j∈divisorBand H l,
        correctionWeight W (X v) (b/t) Y L (e*(i*j))≠0
    · obtain ⟨v,_,i,hi,j,hj,hw⟩ := hactive
      have hprod := correctionWeight_product_constraint W htY he (hhigh k i hi) (hhigh l j hj) hw
      have hDk := zero_lt_one.trans_le (hD k)
      have hDl := zero_lt_one.trans_le (hD l)
      have hF : 1≤8*t := by linarith
      have ha := recursive_error_four_bound (X:=T^ξ) (L:=b) hb (Nat.cast_pos.mpr hH) (by positivity)
        (show (1:ℝ)≤Δ by exact_mod_cast hΔ) hDk hDl hF
        (one_le_mul_of_one_le_of_one_le hF (hD k)) (one_le_mul_of_one_le_of_one_le hF (hD l))
        (by linarith only [(div_lt_iff₀ ht').mp hprod] : b≤8*t*Δ*(D k*D l))
      have he₀ := Nat.pos_of_mem_divisors he
      have he' : (1:ℝ)≤e := by exact_mod_cast he₀
      have h := hbox (e:=e) (U:=b/t) (Y:=Y) he₀ hT (hD k) (hDH k hk) (hD l) (hDH l hl)
        hb.le hL rows cols (divisorBand H k) (divisorBand H l) (Icc 1 H) a X hr
        (fun n hn => ⟨(hc n hn).1,(hc n hn).2.1,(hc n hn).2.2.1⟩) hx (hlow k) (hlow l) (hcard k) (hcard l)
      apply h.trans
      let R := Real.sqrt (T^ξ+(H:ℝ)/D k)*Real.sqrt (T^ξ+(H:ℝ)/D l)
      have hR : 0≤R := by dsimp [R];positivity
      change Z*b/(e*Real.sqrt (D k*D l))*(Real.sqrt ((H:ℝ)/D k+T^ξ)*Real.sqrt ((H:ℝ)/D l+T^ξ))*m ≤ _
      rw [add_comm ((H:ℝ)/D k),add_comm ((H:ℝ)/D l)]
      apply mul_le_mul_of_nonneg_right _ hm
      change Z*b/(e*Real.sqrt (D k*D l))*R ≤ _
      calc
        _ = (Z/e)*(b/Real.sqrt (D k*D l)*R) := by ring
        _ ≤ Z*(2*(8*t)*Δ*(b*T^ξ+H)) :=
          mul_le_mul (div_le_self hZ he') ha (by positivity) hZ
        _ = _ := by ring
    · have hz (i : ℕ) (hi : i∈divisorBand H k) (j : ℕ) (hj : j∈divisorBand H l) (v : ℕ) (hv : v∈rows) :
          correctionWeight W (X v) (b/t) Y L (e*(i*j))=0 :=
        not_ne_iff.mp fun h => hactive ⟨v,hv,i,hi,j,hj,h⟩
      have heq : block e k l=0 := by
        unfold block correctionBlock
        apply sum_eq_zero
        intro s _
        apply sum_eq_zero
        intro i hi
        apply sum_eq_zero
        intro j hj
        apply sum_eq_zero
        intro v hv
        simp [hz i hi j hj v hv]
      simpa only [heq,norm_zero] using hV
  rw [sigmaFourBox_eq_correctionBlocks W rows cols a X _ _ _
    (fun n hn => ⟨Nat.pos_of_ne_zero (hc n hn).2.1.ne_zero,(hc n hn).2.2⟩)]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _∈(2*Δ).divisors,∑ _∈divisorBands H,∑ _∈divisorBands H,V := by
      apply sum_le_sum
      intro e he
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro k hk
      exact (norm_sum_le _ _).trans (sum_le_sum (hblock e he k hk))
    _ = _ := by
      simp only [sum_const,nsmul_eq_mul,divisorBands,card_range,Nat.cast_add,Nat.cast_one,V,Z,m]
      ring

end
end AbcLFunctions.HeathBrown
