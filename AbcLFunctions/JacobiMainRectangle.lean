import AbcLFunctions.JacobiSieveIteration
import AbcLFunctions.JacobiMainBilinear

namespace AbcLFunctions.HeathBrown
open Finset
noncomputable section

/-- Hypothesis (14) controls the numerator-oriented Jacobi matrix used for
the main terms, in both aspect ratios. -/
theorem admissible_energy_bound {ξ : ℝ} (hξ : 1 ≤ ξ) (adm : AdmissibleExponent ξ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (T H : ℝ), 1≤T → 1≤H →
      ∀ (rows cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ r∈rows, Odd r ∧ Squarefree r ∧ (r:ℝ)≤T) →
      (∀ n∈cols, Odd n ∧ Squarefree n ∧ (n:ℝ)≤H) →
      energy rows cols (fun _ => 1) a ≤ C*(T*H)^ε*(H+T^ξ)*∑ n ∈ cols, ‖a n‖^2 := by
  obtain ⟨C,hC,hbound⟩ := adm ε hε
  refine ⟨4*C,by positivity,?_⟩
  intro T H hT hH rows cols a hr hc
  have hTp := zero_lt_one.trans_le hT
  have hHp := zero_lt_one.trans_le hH
  simp only [energy,one_mul]
  rcases le_total T H with hTH | hHT
  · have hd := energy_of_transpose_bound rows cols (fun r n => (jacobiSym r n:ℂ))
        (by positivity : 0≤C*(H*T)^ε*(H+T^ξ)) (fun b => hbound H T hT hTH cols rows b hc hr) a
    rw [mul_comm H T] at hd
    apply hd.trans
    gcongr
    linarith
  · let B := C*(T*H)^ε*(T+H^ξ)
    have hB : 0≤B := by dsimp [B]; positivity
    have hd (b : ℕ → ℂ) : ∑ n∈cols,‖∑ r∈rows,b r*(jacobiSym n r:ℂ)‖^2 ≤
        B*∑ r∈rows,‖b r‖^2 :=
      energy_of_transpose_bound cols rows (fun n r => (jacobiSym n r:ℂ)) hB
        (fun c => hbound T H hH hHT rows cols c hr hc) b
    have hswap (b : ℕ → ℂ) : ∑ n∈cols,‖∑ r∈rows,b r*(jacobiSym r n:ℂ)‖^2 ≤
        (2*B)*∑ r∈rows,‖b r‖^2 := by
      obtain ⟨c,he,h⟩ := exists_sum_norm_sq_jacobiSym_le_two_mul_swap
        (fun n hn => (hc n hn).1) (fun r hr' => (hr r hr').1) b
      have h' := hd c
      simp only [he] at h'
      exact h.trans ((mul_le_mul_of_nonneg_left h' (by norm_num)).trans_eq (mul_assoc ..).symm)
    have hd' := energy_of_transpose_bound rows cols (fun r n => (jacobiSym r n:ℂ))
      (by positivity : 0≤2*B) hswap a
    apply hd'.trans
    apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    have hHt := Real.rpow_le_rpow hHp.le hHT (zero_le_one.trans hξ)
    have hTt : T ≤ T^ξ := by simpa using Real.rpow_le_rpow_of_exponent_le hT hξ
    have hw : T+H^ξ ≤ 2*(H+T^ξ) := by linarith
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_left hw (show 0≤2*C*(T*H)^ε by positivity)]

/-- With (14) as input, the original Section 7 tail estimate no longer needs
a separate box-energy hypothesis. Its arithmetic losses are displayed. -/
theorem main_weighted_tail_of_admissible {ξ : ℝ} (hξ : 1≤ξ) (adm : AdmissibleExponent ξ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Δ K H : ℕ), Squarefree Δ → 0<K → 0<H →
      ∀ (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ m∈cols, Odd m ∧ Squarefree m ∧ m≤H) →
      let T := K*Δ^2
      (∑ w ∈ (Ioc K T).filter Odd,
        (|(sigmaThreeCoefficient Δ K w-sigmaFourCoefficient Δ K w : ℤ)|:ℝ) /
          Real.sqrt w * ‖mainWeightedRow cols a w‖) ≤
        C*((T:ℝ)*H)^(2*ε)*(Δ.divisors.card:ℝ)/Real.sqrt K *
          ((H:ℝ)+(T:ℝ)^ξ)*∑ n ∈ cols,‖a n‖^2 := by
  obtain ⟨C,hC,hmain⟩ := main_weighted_tail_bound hε
  obtain ⟨D,hD,hbox⟩ := admissible_energy_bound hξ adm hε
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro Δ K H hΔ hK hH cols a hc T
  have hΔ' : 0<Δ := Nat.pos_of_ne_zero hΔ.ne_zero
  have hT : 0<T := mul_pos hK (pow_pos hΔ' 2)
  have hT' : (1:ℝ)≤T := by exact_mod_cast hT
  have hH' : (1:ℝ)≤H := by exact_mod_cast hH
  let rows := (Icc 1 T).filter (fun r => Odd r ∧ Squarefree r)
  let L := D*((T:ℝ)*H)^ε*((H:ℝ)+(T:ℝ)^ξ)
  have hb (b : ℕ → ℂ) : energy rows cols (fun _ => 1) b ≤ L*∑ n∈cols,‖b n‖^2 := by
    apply hbox T H hT' hH' rows cols b
    · intro r hr
      have hh := mem_filter.mp hr
      exact ⟨hh.2.1,hh.2.2,by exact_mod_cast (mem_Icc.mp hh.1).2⟩
    · intro n hn
      exact ⟨(hc n hn).1,(hc n hn).2.1,by exact_mod_cast (hc n hn).2.2⟩
  apply (hmain Δ K H hΔ hK cols a (fun m hm => ⟨Nat.pos_of_ne_zero (hc m hm).2.1.ne_zero,
    (hc m hm).2.2⟩) L (by dsimp [L]; positivity) hb).trans_eq
  change C*(T:ℝ)^ε*(H:ℝ)^ε*_/_*L*_ = _
  dsimp only [L]
  rw [show 2*ε=ε+ε by ring,Real.rpow_add (by positivity : 0<(T:ℝ)*H),
    Real.mul_rpow (Nat.cast_nonneg T) (Nat.cast_nonneg H)]
  ring

/-- The two leading-term factors after extracting the common test-function
integral, the square root of M, and the density φ(q)/(2q). -/
def leadingThree (Δ K q : ℕ) : ℂ :=
  (∏ p ∈ Δ.primeFactors, (1-mainJacobiWeight q p)) *
    ∑ b ∈ (Icc 1 K).filter (fun b => Squarefree b ∧ Odd b),mainJacobiWeight q b

def leadingFour (Δ K q : ℕ) : ℂ :=
  ((Δ.totient:ℂ)/Δ) *
    ∑ v ∈ (Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v),mainJacobiWeight q v

/-- Main terms on the shortened columns n/Δ. The common analytic factor
√M times half the integral of W(x²) is outside this arithmetic expression. -/
def leadingForm (cols : Finset ℕ) (a : ℕ → ℂ) (F : ℕ → ℂ) : ℂ :=
  ∑ m ∈ cols,∑ n ∈ cols, if m.Coprime n then
    a m*star (a n)*(((m*n).totient:ℂ)/(m*n))*F (m*n) else 0

/-- Exact cancellation for the complex bilinear forms (including phases),
after taking out the common analytic normalization. -/
theorem leadingForm_sub {Δ K : ℕ} (hd : Squarefree Δ) (ho : Odd Δ)
    (cols : Finset ℕ) (hc : ∀ m∈cols,Δ.Coprime m) (a : ℕ → ℂ) :
    leadingForm cols a (leadingThree Δ K) - leadingForm cols a (leadingFour Δ K) =
      ∑ w ∈ (Ioc K (K*Δ^2)).filter Odd,
        (((sigmaThreeCoefficient Δ K w-sigmaFourCoefficient Δ K w:ℤ):ℂ)/(Real.sqrt w:ℂ)) *
          mainWeightedRow cols a w := by
  let S := (Ioc K (K*Δ^2)).filter Odd
  let γ (w : ℕ) : ℂ := ((sigmaThreeCoefficient Δ K w-sigmaFourCoefficient Δ K w:ℤ):ℂ)
  let A (m n : ℕ) : ℂ := a m*star (a n)*(((m*n).totient:ℂ)/(m*n))
  let f (m n w : ℕ) : ℂ := if m.Coprime n then
    A m n*(jacobiSym (w:ℤ) (m*n):ℂ) else 0
  unfold leadingForm
  rw [←sum_sub_distrib]
  calc
    _ = ∑ m∈cols,∑ n∈cols,∑ w∈S,γ w/(Real.sqrt w:ℂ)*f m n w := by
      apply sum_congr rfl
      intro m hm
      rw [←sum_sub_distrib]
      apply sum_congr rfl
      intro n hn
      by_cases h : m.Coprime n
      · simp only [f,ite_eq_left h]
        rw [←mul_sub,show leadingThree Δ K (m*n)-leadingFour Δ K (m*n) = _ from
          main_terms_difference (m*n) K hd ho ((Nat.coprime_mul_iff_right).mpr ⟨hc m hm,hc n hn⟩),mul_sum]
        apply sum_congr rfl
        intro w _
        dsimp only [A,γ,mainJacobiWeight]
        ring
      · simp [h,f]
    _ = ∑ w∈S,∑ m∈cols,∑ n∈cols,γ w/(Real.sqrt w:ℂ)*f m n w := by
      conv_lhs => arg 2; ext m; rw [sum_comm]
      rw [sum_comm]
    _ = _ := by
      apply sum_congr rfl
      intro w _
      simp only [mainWeightedRow,mul_sum,f,A,γ]
      rfl

/-- Absolute Section 7 comparison of the two arithmetic main terms in the
cumulative rectangular form of (14). -/
theorem leadingForm_comparison {ξ : ℝ} (hξ : 1≤ξ) (adm : AdmissibleExponent ξ)
    {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (Δ K H : ℕ), Squarefree Δ → Odd Δ → 0<K → 0<H →
      ∀ (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ m∈cols, Odd m ∧ Squarefree m ∧ m≤H ∧ Δ.Coprime m) →
      let T := K*Δ^2
      ‖leadingForm cols a (leadingThree Δ K) - leadingForm cols a (leadingFour Δ K)‖ ≤
        C*((T:ℝ)*H)^(2*ε)*(Δ.divisors.card:ℝ)/Real.sqrt K *
          ((H:ℝ)+(T:ℝ)^ξ)*∑ n ∈ cols,‖a n‖^2 := by
  obtain ⟨C,hC,hw⟩ := main_weighted_tail_of_admissible hξ adm hε
  refine ⟨C,hC,?_⟩
  intro Δ K H hd ho hK hH cols a hc T
  rw [leadingForm_sub hd ho cols (fun m hm => (hc m hm).2.2.2) a]
  apply (norm_sum_le _ _).trans
  have h := hw Δ K H hd hK hH cols a (fun m hm => ⟨(hc m hm).1,(hc m hm).2.1,(hc m hm).2.2.1⟩)
  simpa only [norm_mul,norm_div,Complex.norm_intCast,Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),Int.cast_abs] using h

end
end AbcLFunctions.HeathBrown
