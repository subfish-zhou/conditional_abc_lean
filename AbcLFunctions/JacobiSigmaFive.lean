import AbcLFunctions.JacobiParabolicPoisson

namespace AbcLFunctions.HeathBrown
open Finset Set
open scoped SchwartzMap FourierTransform
noncomputable section

/-- The sum Σ₅(v,q) from Section 6 of Heath-Brown (1995). -/
def sigmaFive (W : 𝓢(ℝ,ℂ)) (M : ℝ) (Δ q v : ℕ) : ℂ :=
  ∑' u : ℕ, if (2*q*Δ).Coprime u then W ((v:ℝ)*u^2/M) else 0

/-- The two surviving subsidiary divisor sums in the Poisson expansion of
Σ₅. The omitted term is W(0) times a Möbius sum and vanishes identically. -/
def sigmaFiveCorrection (W : 𝓢(ℝ,ℂ)) (k : ℕ) (X U Y L : ℝ) : ℂ :=
  let V := parabolicRestriction W one_ne_zero
  let I := ∫ x in Ioi (0:ℝ),W (x^2);
  -(∑ d ∈ k.divisors.filter (fun d : ℕ => Y<(d:ℝ)),
    (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)*I) +
  (∑ d ∈ k.divisors.filter (fun d : ℕ => (d:ℝ)≤Y ∧ U<(d:ℝ)),
    (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)*boundedSchwartzSum (𝓕 V) (X/d) L)/2

/-- Lemma 13 instantiated with the actual dyadic cutoffs chosen for Σ₄.
The divisor and frequency cutoffs are shared by the entire block B<v≤2B.
The fixed lower bound t≥2 ensures the three (15) separation conditions. -/
theorem sigmaFive_poisson_dyadic (W : 𝓢(ℝ,ℂ)) (hw : W 0=0) {A : ℝ} (hA : 0<A) :
    ∃ C : ℝ,0<C ∧ ∀ {M B t : ℝ} {Δ q v : ℕ}, 0<M → 0<B → 2≤t →
      B≤(v:ℝ) → (v:ℝ)≤2*B → Odd (q*Δ) →
      let X := Real.sqrt (M/v)
      let b := Real.sqrt (M/B)
      let k := 2*q*Δ
      let I := ∫ x in Ioi (0:ℝ),W (x^2)
      ‖sigmaFive W M Δ q v - ((↑(q*Δ).totient:ℂ)/(2*(q*Δ))*X*I +
        sigmaFiveCorrection W k X (b/t) (b*t) (t^3))‖ ≤ C*X/(Real.sqrt t)^A := by
  obtain ⟨C,hC,H⟩ := parabolic_coprime_poisson_error W (α:=1) one_ne_zero hA
  refine ⟨C,hC,?_⟩
  intro M B t Δ q v hM hB ht hv hv' hodd X b k I
  have ht' : 0<t := by linarith
  have hvp := hB.trans_le hv
  have hXp : 0<X := Real.sqrt_pos.mpr (div_pos hM hvp)
  have hbp : 0<b := Real.sqrt_pos.mpr (div_pos hM hB)
  have hx₂ : X^2=M/v := Real.sq_sqrt (div_nonneg hM.le hvp.le)
  have hb₂ : b^2=M/B := Real.sq_sqrt (div_nonneg hM.le hB.le)
  have hxle : X≤b := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM.le hB hv)
  have hb' : b^2 ≤ 2*X^2 := by
    rw [hb₂,hx₂]
    field_simp
    linarith only [hv']
  have hbt : b≤X*Real.sqrt t := by
    have h := mul_le_mul_of_nonneg_left ht (sq_nonneg X)
    have he : (X*Real.sqrt t)^2=X^2*t := by rw [mul_pow,Real.sq_sqrt ht'.le]
    nlinarith only [h,he,hb',hbp,hXp,mul_nonneg hXp.le (Real.sqrt_nonneg t)]
  have hspos := Real.sqrt_pos.mpr ht'
  have hs := Real.sq_sqrt ht'.le
  have hsle : Real.sqrt t ≤ t := by nlinarith only [hs,ht,hspos,sq_nonneg (Real.sqrt t-1)]
  have hsep : Real.sqrt t ≤ X/(b/t) := by
    apply (le_div_iff₀ (div_pos hbp ht')).mpr
    rw [mul_div_assoc',div_le_iff₀ ht']
    nlinarith only [mul_le_mul_of_nonneg_left hbt hspos.le,
      show X*(Real.sqrt t)^2=X*t by rw [hs]]
  have hlo : b/t≤X := by
    apply (div_le_iff₀ ht').mpr
    exact hbt.trans (mul_le_mul_of_nonneg_left hsle hXp.le)
  have hh : X≤b*t := hxle.trans (le_mul_of_one_le_right hbp.le (by linarith))
  have hsep' : Real.sqrt t ≤ b*t/X := (le_div_iff₀ hXp).mpr (mul_le_mul hsle hxle hXp.le ht'.le |>.trans_eq (mul_comm ..))
  have hfreq : (b*t/X)^2 ≤ t^3 := by
    rw [div_pow,mul_pow]
    apply (div_le_iff₀ (pow_pos hXp 2)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hb' (sq_nonneg t),
      mul_le_mul_of_nonneg_right ht (mul_nonneg (sq_nonneg X) (sq_nonneg t))]
  have hqΔ : 0<q*Δ := Nat.pos_of_ne_zero (by intro z; simp [z] at hodd)
  have hk : 2≤k := by dsimp [k]; rw [mul_assoc]; omega
  have hp := H k hk (b/t) X (b*t) (Real.sqrt t) (t^3) (div_pos hbp ht') hlo hh hspos hsep hsep' hfreq
  have hxarg (n : ℕ) : 1*((n:ℝ)/X)^2 = (v:ℝ)*n^2/M := by
    rw [one_mul,div_pow,hx₂]
    field_simp
  simp_rw [hxarg] at hp
  have hkφ : k.totient = (q*Δ).totient := by
    have he : Nat.Coprime 2 (q*Δ) := Nat.coprime_two_left.mpr hodd
    dsimp only [k]
    rw [mul_assoc,Nat.totient_mul he]
    simp
  rw [parabolic_original_zero_mode] at hp
  change ‖sigmaFive W M Δ q v - _‖ ≤ _ at hp
  apply le_trans (le_of_eq ?_) hp
  congr 2
  dsimp only [sigmaFiveCorrection,parabolicPoissonCorrection]
  simp only [parabolicRestriction_apply,mul_zero,zero_pow (by decide : 2≠0),hw,neg_zero,zero_mul,zero_sub,
    not_le,filter_filter,hkφ]
  simp_rw [show ∀ (c i : ℂ),c*(2*i)=2*(c*i) by intros;ring,←mul_sum]
  dsimp only [k,I]
  push_cast
  ring

end
end AbcLFunctions.HeathBrown
