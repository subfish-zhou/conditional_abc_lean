import AbcLFunctions.JacobiCorrectionWeight
import AbcLFunctions.JacobiRecursiveErrors

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap ComplexConjugate
noncomputable section

/-- On an i-divisor interval, (14) gives the N/D side bound of (20)
uniformly in i, on the actual quotient columns. -/
theorem correction_quotient_energy {ξ : ℝ} (hξ : 1≤ξ) (adm : AdmissibleExponent ξ)
    {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ {H i : ℕ} {T D : ℝ}, 1≤T → 1≤D → D≤(i:ℝ) → D≤(H:ℝ) →
      ∀ (rows cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ v∈rows,Odd v ∧ Squarefree v ∧ (v:ℝ)≤T) →
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ n≤H) →
      energy rows (quotientColumns cols i) (fun _ => 1) a ≤
        C*(T*H)^η*((H:ℝ)/D+T^ξ)*∑ n∈quotientColumns cols i,‖a n‖^2 := by
  obtain ⟨C,hC,hb⟩ := admissible_energy_bound hξ adm hη
  refine ⟨C,hC,?_⟩
  intro H i T D hT hD hi hH rows cols a hr hc
  have hD' := zero_lt_one.trans_le hD
  have hDH : 1≤(H:ℝ)/D := (one_le_div hD').mpr hH
  have hsub (m : ℕ) (hm : m∈quotientColumns cols i) : Odd m ∧ Squarefree m ∧ (m:ℝ)≤(H:ℝ)/D := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have he := Nat.mul_div_cancel' hd
    have hdiv : n/i ∣ n := ⟨i,by rw [mul_comm,he]⟩
    refine ⟨(hc n hn).1.of_dvd_nat hdiv,(hc n hn).2.1.squarefree_of_dvd hdiv,?_⟩
    apply (le_div_iff₀ hD').mpr
    calc
      _ ≤ ((n/i:ℕ):ℝ)*i := mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      _ = (n:ℝ) := by exact_mod_cast ((mul_comm ..).trans he)
      _ ≤ _ := by exact_mod_cast (hc n hn).2.2
  apply (hb T (H/D) hT hDH rows _ a hr hsub).trans
  gcongr
  exact div_le_self (Nat.cast_nonneg H) hD

/-- The actual kernel vanishes for eij≤U when U≤Y. For the ranges
i≤2D₁, j≤2D₂, e|2Δ this supplies the product constraint (22), with
its absolute factor 8 made explicit. -/
theorem correctionWeight_product_constraint (W : 𝓢(ℝ,ℂ)) {e i j Δ : ℕ}
    {U Y L X D₁ D₂ : ℝ} (hUY : U≤Y) (he : e∈(2*Δ).divisors)
    (hi : (i:ℝ)≤2*D₁) (hj : (j:ℝ)≤2*D₂)
    (hw : correctionWeight W X U Y L (e*(i*j)) ≠ 0) :
    U < 8*(Δ:ℝ)*D₁*D₂ := by
  have hactive : U<((e*(i*j):ℕ):ℝ) := by
    by_contra! h
    apply hw
    push_cast at h
    simp [correctionWeight,not_lt.mpr (h.trans hUY),not_lt.mpr h]
  have he' : (e:ℝ)≤2*Δ := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.dvd_of_mem_divisors he)
  have hd₁ := (Nat.cast_nonneg i).trans hi
  have hmul := mul_le_mul hi hj (Nat.cast_nonneg _) hd₁
  push_cast at hactive
  exact hactive.trans_le ((mul_le_mul he' hmul (by positivity) (by positivity)).trans_eq (by ring))

/-- A dyadic correction block bounded directly from (14), with both
shortened side lengths, the common divisor and the frequency loss visible. -/
theorem correction_box_of_admissible (W : 𝓢(ℝ,ℂ)) {ξ : ℝ}
    (hξ : 1≤ξ) (adm : AdmissibleExponent ξ) {η : ℝ} (hη : 0<η) :
    ∃ C : ℝ,0<C ∧ ∀ {H e : ℕ} {T D₁ D₂ b U Y L : ℝ}, 0<e → 1≤T →
      1≤D₁ → D₁≤(H:ℝ) → 1≤D₂ → D₂≤(H:ℝ) → 0≤b → 1≤L →
      ∀ (rows cols I J S : Finset ℕ) (a : ℕ → ℂ) (X : ℕ → ℝ),
      (∀ v∈rows,Odd v ∧ Squarefree v ∧ (v:ℝ)≤T) →
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ n≤H) →
      (∀ v∈rows,0≤X v ∧ X v≤b) →
      (∀ i ∈ I, D₁ ≤ (i:ℝ)) → (∀ j ∈ J, D₂ ≤ (j:ℝ)) →
      (I.card:ℝ)≤2*D₁ → (J.card:ℝ)≤2*D₂ →
      ‖∑ s∈S,∑ i ∈ I,∑ j ∈ J,∑ v∈rows,
        ((ArithmeticFunction.moebius s:ℂ)*correctionWeight W (X v) U Y L (e*(i*j)))*
        correctionColumn cols a v i s*conj (correctionColumn cols a v j s)‖ ≤
        C*(T*H)^η*L*b/(e*Real.sqrt (D₁*D₂)) *
          (Real.sqrt ((H:ℝ)/D₁+T^ξ)*Real.sqrt ((H:ℝ)/D₂+T^ξ)) *
          ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
  obtain ⟨C,hC,hwt⟩ := correctionWeight_box W
  obtain ⟨A,hA,hq⟩ := correction_quotient_energy hξ adm hη
  refine ⟨C*A,mul_pos hC hA,?_⟩
  intro H e T D₁ D₂ b U Y L he hT hD₁ hH₁ hD₂ hH₂ hb hL rows cols I J S a X hr hc hx hi hj hi' hj'
  have hT' := zero_lt_one.trans_le hT
  have hd₁ := zero_lt_one.trans_le hD₁
  have hd₂ := zero_lt_one.trans_le hD₂
  let Z := A*(T*H)^η
  have hZ : 0≤Z := by dsimp [Z];positivity
  have hbox := hwt (H:=H) (U:=U) (Y:=Y) he hd₁ hd₂ hb hL
    (show 0≤Z*((H:ℝ)/D₁+T^ξ) by positivity) (show 0≤Z*((H:ℝ)/D₂+T^ξ) by positivity)
    rows cols I J S a X (fun n hn => ⟨Nat.pos_of_ne_zero (hc n hn).2.1.ne_zero,(hc n hn).2.2⟩)
    hx hi hj hi' hj' (fun i hi₀ z => hq hT hD₁ (hi i hi₀) hH₁ rows cols z hr hc)
    (fun j hj₀ z => hq hT hD₂ (hj j hj₀) hH₂ rows cols z hr hc)
  apply hbox.trans_eq
  rw [Real.sqrt_mul hZ,Real.sqrt_mul hZ]
  calc
    _ = Z*(C*L*b/(e*Real.sqrt (D₁*D₂)))*
        (Real.sqrt ((H:ℝ)/D₁+T^ξ)*Real.sqrt ((H:ℝ)/D₂+T^ξ))*
        ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
      conv_rhs => rw [←Real.sq_sqrt hZ]
      ring
    _ = _ := by dsimp [Z]; ring

end
end AbcLFunctions.HeathBrown
