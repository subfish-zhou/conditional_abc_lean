import AbcLFunctions.JacobiCorrectionBox

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap FourierTransform ComplexConjugate
noncomputable section

/-- Counting the nonzero frequencies in the middle divisor range, uniform
in the Fourier spacing. The factor 5 is valid also for nonintegral L≥1. -/
private theorem boundedSchwartzSum_uniform (V : 𝓢(ℝ,ℂ)) (a : ℝ) {L : ℝ} (hL : 1≤L) :
    ‖boundedSchwartzSum V a L‖ ≤ 5*L*(SchwartzMap.seminorm ℝ 0 0 V) := by
  rw [boundedSchwartzSum_eq_finite]
  let S := (Icc (-⌈L⌉) ⌈L⌉).filter (fun l : ℤ => l≠0 ∧ |(l:ℝ)|≤L)
  let k := SchwartzMap.seminorm ℝ 0 0 V
  have hk : 0≤k := apply_nonneg _ _
  have hl : 0≤⌈L⌉ := Int.ceil_nonneg (by linarith)
  have hcard : (S.card:ℝ)≤5*L := by
    have h := card_le_card (filter_subset (fun l : ℤ => l≠0 ∧ |(l:ℝ)|≤L) (Icc (-⌈L⌉) ⌈L⌉))
    rw [Int.card_Icc] at h
    have h' : (S.card:ℤ) ≤ ⌈L⌉+1-(-⌈L⌉) := by
      exact (Int.ofNat_le.mpr h).trans_eq (Int.toNat_of_nonneg (by omega))
    have h'' : (S.card:ℝ) ≤ (⌈L⌉:ℝ)+1-(-(⌈L⌉:ℝ)) := by exact_mod_cast h'
    linarith only [h'',Int.ceil_lt_add_one L,hL]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _∈S,k := sum_le_sum fun l _ => SchwartzMap.norm_le_seminorm ℝ V ((l:ℝ)*a)
    _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hk

/-- Both the large-divisor correction and the actual finite-frequency
correction retain the inverse divisor. No uniform Fourier estimate is assumed. -/
theorem correctionWeight_bound (W : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0<C ∧ ∀ (X U Y L : ℝ) (d : ℕ), 0≤X → 1≤L →
      ‖correctionWeight W X U Y L d‖ ≤ C*L*(X/d) := by
  let I := ∫ x in Set.Ioi (0:ℝ),W (x^2)
  let V := 𝓕 (parabolicRestriction W one_ne_zero)
  let k := SchwartzMap.seminorm ℝ 0 0 V
  have hk : 0≤k := apply_nonneg _ _
  refine ⟨1+‖I‖+5*k,by positivity,?_⟩
  intro X U Y L d hX hL
  have hL' : 0≤L := zero_le_one.trans hL
  let A := (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)
  have hx : 0≤X/d := div_nonneg hX (Nat.cast_nonneg _)
  have hA : ‖A‖≤X/d := by
    have hm : ‖(ArithmeticFunction.moebius d:ℂ)‖≤1 := by
      rw [Complex.norm_intCast]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=d))
    simp only [A,norm_mul,Complex.norm_real,Real.norm_of_nonneg hx]
    exact mul_le_of_le_one_left hx hm
  have hI : ‖if Y<(d:ℝ) then -(A*I) else 0‖ ≤ (X/d)*‖I‖ := by
    split_ifs
    · rw [norm_neg,norm_mul]; exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)
    · rw [norm_zero]; positivity
  have hmid : ‖if (d:ℝ)≤Y ∧ U<(d:ℝ) then A*boundedSchwartzSum V (X/d) L / 2 else 0‖ ≤
      (X/d)*(5*L*k) := by
    split_ifs
    · rw [norm_div,norm_mul,Complex.norm_ofNat]
      apply (div_le_self (by positivity) (by norm_num : (1:ℝ)≤2)).trans
      exact mul_le_mul hA (boundedSchwartzSum_uniform V _ hL) (norm_nonneg _) hx
    · rw [norm_zero]; positivity
  apply (norm_add_le _ _).trans
  apply (add_le_add hI hmid).trans
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (norm_nonneg I)) hx,
    mul_nonneg hL' hx]

/-- One genuine divisor block in the (18)/(21) estimate. D₁,D₂ are
lower bounds for the separate divisor intervals. The common divisor e|2Δ
is kept in the denominator. The factor L accounts for the frequency range. -/
theorem correctionWeight_box (W : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ,0<C ∧ ∀ {H e : ℕ} {D₁ D₂ b U Y L L₁ L₂ : ℝ},
      0<e → 0<D₁ → 0<D₂ → 0≤b → 1≤L → 0≤L₁ → 0≤L₂ →
      ∀ (rows cols I J S : Finset ℕ) (a : ℕ → ℂ) (X : ℕ → ℝ),
      (∀ n∈cols,0<n ∧ n≤H) → (∀ v∈rows,0≤X v ∧ X v≤b) →
      (∀ i ∈ I, D₁ ≤ (i : ℝ)) → (∀ j ∈ J, D₂ ≤ (j : ℝ)) → (I.card:ℝ)≤2*D₁ → (J.card:ℝ)≤2*D₂ →
      (∀ i ∈ I, ∀ z : ℕ → ℂ, energy rows (quotientColumns cols i) (fun _ => 1) z ≤
        L₁*∑ n∈quotientColumns cols i,‖z n‖^2) →
      (∀ j ∈ J, ∀ z : ℕ → ℂ, energy rows (quotientColumns cols j) (fun _ => 1) z ≤
        L₂*∑ n∈quotientColumns cols j,‖z n‖^2) →
      ‖∑ s∈S,∑ i ∈ I,∑ j ∈ J,∑ v∈rows,
        ((ArithmeticFunction.moebius s:ℂ)*correctionWeight W (X v) U Y L (e*(i*j)))*
        correctionColumn cols a v i s*conj (correctionColumn cols a v j s)‖ ≤
        C*L*b/(e*Real.sqrt (D₁*D₂))*Real.sqrt L₁*Real.sqrt L₂*
          ∑ n∈cols,(n.divisors.card:ℝ)^2*‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := correctionWeight_bound W
  refine ⟨2*C,by positivity,?_⟩
  intro H e D₁ D₂ b U Y L L₁ L₂ he hD₁ hD₂ hb hL hL₁ hL₂ rows cols I J S a X hc hx hi hj hi' hj' h₁ h₂
  let E := C*L*(b/((e:ℝ)*(D₁*D₂)))
  have he' : 0<(e:ℝ) := by exact_mod_cast he
  have hE : 0≤E := by dsimp [E];positivity
  let weight (s i j v : ℕ) := ((ArithmeticFunction.moebius s:ℂ)*correctionWeight W (X v) U Y L (e*(i*j)))
  have hwt (s : ℕ) (_ : s∈S) (i : ℕ) (hi₀ : i∈I) (j : ℕ) (hj₀ : j∈J) (v : ℕ) (hv : v∈rows) :
      ‖weight s i j v‖≤E := by
    dsimp only [weight]
    rw [norm_mul]
    have hm : ‖(ArithmeticFunction.moebius s:ℂ)‖≤1 := by
      rw [Complex.norm_intCast]; exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=s))
    apply (mul_le_of_le_one_left (norm_nonneg _) hm).trans
    apply (h _ U Y L _ (hx v hv).1 hL).trans
    dsimp only [E]
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact div_le_div₀ hb (hx v hv).2 (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul (hi i hi₀) (hj j hj₀) hD₂.le (Nat.cast_nonneg _)) he'.le)
  have hnorm := correction_divisor_box_bound rows cols I J S a hc weight hE hL₁ hL₂ hwt h₁ h₂
  apply hnorm.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => by positivity)
  have hs : Real.sqrt (I.card:ℝ)*Real.sqrt (J.card:ℝ) ≤ 2*Real.sqrt (D₁*D₂) := by
    rw [←Real.sqrt_mul (Nat.cast_nonneg _)]
    calc
      _ ≤ Real.sqrt ((2*D₁)*(2*D₂)) := Real.sqrt_le_sqrt (mul_le_mul hi' hj' (Nat.cast_nonneg _) (by positivity))
      _ = _ := by rw [show (2*D₁)*(2*D₂)=2^2*(D₁*D₂) by ring,Real.sqrt_mul (by norm_num)];norm_num
  calc
    _ = (E*Real.sqrt L₁*Real.sqrt L₂)*(Real.sqrt (I.card:ℝ)*Real.sqrt (J.card:ℝ)) := by ring
    _ ≤ (E*Real.sqrt L₁*Real.sqrt L₂)*(2*Real.sqrt (D₁*D₂)) := by gcongr
    _ = _ := by
      dsimp only [E]
      field_simp [he'.ne',(Real.sqrt_pos.mpr (mul_pos hD₁ hD₂)).ne']
      rw [Real.sq_sqrt (mul_nonneg hD₁.le hD₂.le)]
      ring

end
end AbcLFunctions.HeathBrown
