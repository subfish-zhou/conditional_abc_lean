import AbcLFunctions.JacobiSigmaThreeTail
import Mathlib.Algebra.Order.Chebyshev

namespace AbcLFunctions.HeathBrown
open Finset
open scoped SchwartzMap
noncomputable section

/-- Sum over coprime shortened columns, with the original coefficient phases. -/
def sigmaThreeForm (cols : Finset ℕ) (a : ℕ → ℂ) (F : ℕ → ℂ) : ℂ :=
  ∑ m∈cols,∑ n∈cols,if m.Coprime n then a m*star (a n)*F (m*n) else 0

private theorem form_norm_sub (cols : Finset ℕ) (a F G : ℕ → ℂ) {E : ℝ} (hE : 0≤E)
    (h : ∀ m∈cols,∀ n∈cols,m.Coprime n → ‖F (m*n)-G (m*n)‖≤E) :
    ‖sigmaThreeForm cols a F-sigmaThreeForm cols a G‖ ≤ E*cols.card*∑ n∈cols,‖a n‖^2 := by
  unfold sigmaThreeForm
  rw [←sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ m∈cols,∑ n∈cols,‖a m‖*‖a n‖*E := by
      apply sum_le_sum
      intro m hm
      rw [←sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro n hn
      by_cases hc : m.Coprime n
      · simp only [ite_eq_left hc,←mul_sub,norm_mul,norm_star]
        exact mul_le_mul_of_nonneg_left (h m hm n hn hc) (by positivity)
      · simp [hc,show 0≤‖a m‖*‖a n‖*E by positivity]
    _ = (∑ n∈cols,‖a n‖)^2*E := by rw [sq,sum_mul];simp only [sum_mul,mul_sum]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s:=cols) (f:=fun n => ‖a n‖)) hE).trans_eq (by ring)

/-- The original Σ₃ on shortened columns. -/
def sigmaThreeOriginal (W : 𝓢(ℝ,ℂ)) (M : ℝ) (Δ : ℕ) (cols : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  sigmaThreeForm cols a fun q => ∑' m : ℕ,if Odd m then (jacobiSym m (Δ^2*q):ℂ)*W ((m:ℝ)/M) else 0

/-- The low-frequency part of Σ₃ on the same columns. -/
def sigmaThreeTruncated (W : 𝓢(ℝ,ℂ)) (M K : ℝ) (Δ : ℕ) (cols : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  sigmaThreeForm cols a fun q => if h : q=0 then 0 else
    letI : NeZero q := ⟨h⟩
    sigmaThreeKernelLow W M K Δ q

/-- The entire omitted b>K contribution from §5 of Heath–Brown, for actual
dyadic shortened columns and arbitrary complex coefficients. -/
theorem sigmaThree_truncation_power (W : 𝓢(ℝ,ℂ)) (hW : ∀ x : ℝ,x≤0 → W x=0)
    {ε R : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ {M N K : ℝ} {Δ : ℕ}, 1≤M → 1≤N → 0<Δ → (Δ:ℝ)<N →
      N^2/M*(M*N)^ε≤K → ∀ (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ n∈cols,Odd n ∧ Squarefree n ∧ N<(Δ:ℝ)*n ∧ (Δ:ℝ)*n≤2*N) →
      ‖sigmaThreeOriginal W M Δ cols a-sigmaThreeTruncated W M K Δ cols a‖ ≤
        C/(M*N)^R*∑ n∈cols,‖a n‖^2 := by
  obtain ⟨C,hC,h⟩ := sigmaThree_kernel_tail_power W (R:=R+1) hε
  refine ⟨2*C,by positivity,?_⟩
  intro M N K Δ hM hN hd hdN hK cols a hc
  have hMp := zero_lt_one.trans_le hM
  have hNp := zero_lt_one.trans_le hN
  have hP := mul_pos hMp hNp
  have hd1 : (1:ℝ)≤Δ := by exact_mod_cast hd
  have hgt (n : ℕ) (hn : n∈cols) : 1<n := by
    by_contra! he
    have hr : (n:ℝ)≤1 := by exact_mod_cast he
    exact (not_lt.mpr (mul_le_of_le_one_right (Nat.cast_nonneg _) hr)) (hdN.trans (hc n hn).2.2.1)
  have hcard : (cols.card:ℝ)≤2*N := by
    have hsub : cols ⊆ Icc 1 ⌊2*N⌋₊ := by
      intro n hn
      apply mem_Icc.mpr
      exact ⟨(hgt n hn).le,Nat.le_floor ((le_mul_of_one_le_left (Nat.cast_nonneg _) hd1).trans
        (hc n hn).2.2.2)⟩
    have hb : cols.card≤⌊2*N⌋₊ := by simpa using card_le_card hsub
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le (by positivity))
  unfold sigmaThreeOriginal sigmaThreeTruncated
  apply (form_norm_sub cols a _ _ (div_nonneg hC.le (Real.rpow_nonneg hP.le (R+1))) ?_).trans
  · apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.rpow_add_one hP.ne']
    apply (mul_le_mul_of_nonneg_left hcard (by positivity)).trans
    have hn : N≤M*N := le_mul_of_one_le_left hNp.le hM
    calc
      _ ≤ C/((M*N)^R*(M*N))*(2*(M*N)) := by gcongr
      _ = _ := by field_simp
  · intro m hm n hn hmn
    have h₁ := hgt m hm
    have h₂ := hgt n hn
    have hp : 1<m*n := Nat.one_lt_mul_iff.mpr ⟨by omega,by omega,Or.inl h₁⟩
    let _ : NeZero (m*n) := ⟨by omega⟩
    have hs := (Nat.squarefree_mul hmn).mpr ⟨(hc m hm).2.1,(hc n hn).2.1⟩
    have ho := (hc m hm).1.mul (hc n hn).1
    simp only [dite_eq_right (NeZero.ne (m*n))]
    rw [sigmaThree_kernel_split hs ho hp hd W hW hMp]
    apply h hM hN hd hdN.le hs ho _ hK
    push_cast
    have hv := mul_le_mul (hc m hm).2.2.2 (hc n hn).2.2.2 (by positivity) (by positivity)
    nlinarith only [hv]

end
end AbcLFunctions.HeathBrown
