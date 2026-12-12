import AbcLFunctions.JacobiSigmaFive
import AbcLFunctions.JacobiMainRectangle

namespace AbcLFunctions.HeathBrown
open Finset Set
open scoped SchwartzMap FourierTransform
noncomputable section

/-- A dyadic piece of Σ₄ after extracting the common divisor Δ from the
columns. The argument F is evaluated at v and the exact conductor product q. -/
def sigmaFourBox (rows cols : Finset ℕ) (a : ℕ → ℂ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ v∈rows,∑ m∈cols,∑ n∈cols,if m.Coprime n then
    a m*star (a n)*(jacobiSym v (m*n):ℂ)*F v (m*n) else 0

private theorem sigmaFourBox_norm (rows cols : Finset ℕ) (a : ℕ → ℂ) (F : ℕ → ℕ → ℂ)
    {E : ℝ} (hE : 0≤E)
    (h : ∀ v∈rows, ∀ m∈cols,∀ n∈cols, m.Coprime n → ‖F v (m*n)‖≤E) :
    ‖sigmaFourBox rows cols a F‖ ≤ E*rows.card*cols.card*∑ n∈cols,‖a n‖^2 := by
  have hr (v : ℕ) (hv : v∈rows) : ‖∑ m∈cols,∑ n∈cols,if m.Coprime n then
      a m*star (a n)*(jacobiSym v (m*n):ℂ)*F v (m*n) else 0‖ ≤
      E*cols.card*∑ n∈cols,‖a n‖^2 := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ m∈cols,∑ n∈cols,‖a m‖*‖a n‖*E := by
        apply sum_le_sum
        intro m hm
        apply (norm_sum_le _ _).trans
        apply sum_le_sum
        intro n hn
        by_cases hmn : m.Coprime n
        · have hJ : ‖(jacobiSym v (m*n):ℂ)‖≤1 := by
            rcases jacobiSym.trichotomy v (m*n) with h|h|h <;> rw [h] <;> norm_num
          simp only [ite_eq_left hmn,norm_mul,norm_star]
          exact mul_le_mul (mul_le_of_le_one_right (by positivity) hJ) (h v hv m hm n hn hmn)
            (norm_nonneg _) (by positivity)
        · simp [hmn,show 0≤‖a m‖*‖a n‖*E by positivity]
      _ = (∑ n∈cols,‖a n‖)^2*E := by rw [sq,sum_mul]; simp only [sum_mul,mul_sum]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq (s:=cols) (f:=fun n => ‖a n‖)) hE).trans_eq (by ring)
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hr).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

/-- Explicit error after summing Lemma 13 across all coefficients and all
squarefree v in a dyadic block. This is the negligible Poisson remainder in
Σ₄. The nonzero frequencies are retained in sigmaFiveCorrection. -/
theorem sigmaFourBox_poisson (W : 𝓢(ℝ,ℂ)) (hw : W 0=0) {A : ℝ} (hA : 0<A) :
    ∃ C : ℝ,0<C ∧ ∀ {M B t : ℝ} {Δ : ℕ}, 0<M → 0<B → 2≤t → Odd Δ →
      ∀ (rows cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ v∈rows,B≤(v:ℝ) ∧ (v:ℝ)≤2*B) → (∀ n∈cols,Odd n) →
      let b := Real.sqrt (M/B)
      let I := ∫ x in Ioi (0:ℝ),W (x^2)
      let P (v q : ℕ) := (↑(q*Δ).totient:ℂ)/(2*(q*Δ))*Real.sqrt (M/v)*I +
        sigmaFiveCorrection W (2*q*Δ) (Real.sqrt (M/v)) (b/t) (b*t) (t^3)
      ‖sigmaFourBox rows cols a (fun v q => sigmaFive W M Δ q v) -
        sigmaFourBox rows cols a P‖ ≤ C*b/(Real.sqrt t)^A *
          rows.card*cols.card*∑ n∈cols,‖a n‖^2 := by
  obtain ⟨C,hC,H⟩ := sigmaFive_poisson_dyadic W hw hA
  refine ⟨C,hC,?_⟩
  intro M B t Δ hM hB ht hΔ rows cols a hr hc b I P
  have hE : 0≤C*b/(Real.sqrt t)^A := by dsimp [b];positivity
  have hb := sigmaFourBox_norm rows cols a (fun v q => sigmaFive W M Δ q v-P v q) hE
    (fun v hv m hm n hn _ => (H hM hB ht (hr v hv).1 (hr v hv).2 (((hc m hm).mul (hc n hn)).mul hΔ)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
        (div_le_div_of_nonneg_left hM.le hB (hr v hv).1)) hC.le) (by positivity)))
  apply le_trans (le_of_eq ?_) hb
  congr 1
  simp only [sigmaFourBox,←sum_sub_distrib]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro n _
  split <;> simp_all [mul_sub]

private theorem card_positive_box (s : Finset ℕ) {Y : ℝ} (hY : 0≤Y)
    (hs : ∀ n∈s,0<n ∧ (n:ℝ)≤Y) : (s.card:ℝ)≤Y := by
  have h : s ⊆ Finset.Icc 1 ⌊Y⌋₊ := fun n hn => Finset.mem_Icc.mpr ⟨(hs n hn).1,Nat.le_floor (hs n hn).2⟩
  have h' : s.card≤⌊Y⌋₊ := by simpa using Finset.card_le_card h
  exact (Nat.cast_le.mpr h').trans (Nat.floor_le hY)

/-- Choosing the exponent in (15) removes all powers of the lengths from
the Poisson remainder for each dyadic Σ₄ block, uniformly in M,N,Δ,B.
R permits any specified further power saving in MN. -/
theorem sigmaFourBox_poisson_power_saving (W : 𝓢(ℝ,ℂ)) (hw : W 0=0)
    {η R : ℝ} (hη : 0<η) (hR : 0≤R) :
    ∃ C : ℝ,0<C ∧ ∀ {M N B : ℝ} {Δ : ℕ}, 1≤B → B≤M → 1≤N →
      2≤(M*N)^η → Odd Δ → ∀ (rows cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ v∈rows,B≤(v:ℝ) ∧ (v:ℝ)≤2*B) → (∀ n∈cols,Odd n ∧ (n:ℝ)≤2*N) →
      let t := (M*N)^η
      let b := Real.sqrt (M/B)
      let I := ∫ x in Ioi (0:ℝ),W (x^2)
      let P (v q : ℕ) := (↑(q*Δ).totient:ℂ)/(2*(q*Δ))*Real.sqrt (M/v)*I +
        sigmaFiveCorrection W (2*q*Δ) (Real.sqrt (M/v)) (b/t) (b*t) (t^3)
      ‖sigmaFourBox rows cols a (fun v q => sigmaFive W M Δ q v) -
        sigmaFourBox rows cols a P‖ ≤ C/(M*N)^R *∑ n∈cols,‖a n‖^2 := by
  let A := 2*(1+R)/η
  have hA : 0<A := by dsimp [A];positivity
  obtain ⟨C,hC,H⟩ := sigmaFourBox_poisson W hw hA
  refine ⟨4*C,by positivity,?_⟩
  intro M N B Δ hB hBM hN ht hΔ rows cols a hr hc t b I P
  have hb' := zero_lt_one.trans_le hB
  have hM := hb'.trans_le hBM
  have hN' := zero_lt_one.trans_le hN
  have hp := mul_pos hM hN'
  have h := H hM hb' ht hΔ rows cols a hr (fun n hn => (hc n hn).1)
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  have hcard := card_positive_box rows (by positivity : 0≤2*B) (fun v hv =>
    ⟨Nat.cast_pos.mp (hb'.trans_le (hr v hv).1),(hr v hv).2⟩)
  have hcard' := card_positive_box cols (by positivity : 0≤2*N) (fun n hn =>
    ⟨Nat.pos_of_ne_zero (by intro hz; have := (hc n hn).1; simp [hz] at this),(hc n hn).2⟩)
  have hscale : (Real.sqrt ((M*N)^η))^A = (M*N)*(M*N)^R := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hp.le,←Real.rpow_mul hp.le,
      show η*(1/2)*A=1+R by dsimp [A];field_simp,Real.rpow_add hp,Real.rpow_one]
  have hbM : b*B≤M := by
    have h := Real.sq_sqrt (div_nonneg hM.le hb'.le)
    change b^2=M/B at h
    have h2 := (eq_div_iff hb'.ne').mp h
    have h1 : 1≤b := by dsimp [b]; exact Real.one_le_sqrt.mpr ((one_le_div hb').mpr hBM)
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by linarith : 0≤b)) hb'.le,h2]
  change C*b/(Real.sqrt ((M*N)^η))^A*rows.card*cols.card ≤ _
  rw [hscale]
  calc
    _ ≤ C*b/(M*N*(M*N)^R)*(2*B)*(2*N) := by gcongr
    _ = (4*C*(b*B)*N)/(M*N*(M*N)^R) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (mul_pos hp (Real.rpow_pos_of_pos hp _))).mpr
      calc
        _ ≤ 4*C*M*N := by gcongr
        _ = _ := by field_simp

/-- Collecting the zero modes over the full v range gives exactly M₄
with the common analytic normalization restored. -/
theorem sigmaFourBox_leadingFour {M : ℝ} (hM : 0≤M) {Δ K : ℕ}
    (cols : Finset ℕ) (a : ℕ → ℂ) (hc : ∀ n∈cols,Δ.Coprime n) (I : ℂ) :
    let rows := (Finset.Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v)
    sigmaFourBox rows cols a (fun v q =>
      (↑(q*Δ).totient:ℂ)/(2*(q*Δ))*Real.sqrt (M/v)*I) =
      ((Real.sqrt M:ℂ)*I/2)*leadingForm cols a (leadingFour Δ K) := by
  intro rows
  unfold sigmaFourBox leadingForm
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro n hn
  by_cases h : m.Coprime n
  · simp only [ite_eq_left h,leadingFour,mul_sum]
    dsimp only [rows]
    apply sum_congr rfl
    intro v _
    have hq := (Nat.coprime_mul_iff_right.mpr ⟨hc m hm,hc n hn⟩).symm
    rw [Nat.totient_mul hq,Real.sqrt_div hM]
    simp only [mainJacobiWeight,Nat.cast_mul,Complex.ofReal_div]
    ring
  · simp [h]

end
end AbcLFunctions.HeathBrown
