import AbcLFunctions.JacobiParabolicFourier
import AbcLFunctions.JacobiPoissonTail

namespace AbcLFunctions.HeathBrown
open Filter MeasureTheory Set Finset
open scoped SchwartzMap FourierTransform
noncomputable section

/-- The parabolic restriction used for both Σ₃ and Σ₄ defines a Schwartz function. -/
def parabolicRestriction (W : 𝓢(ℝ,ℂ)) {α : ℝ} (hα : α ≠ 0) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLM ℝ (g := fun x : ℝ => α*x^2) (by fun_prop) (by
    refine ⟨1,max 1 |α|⁻¹,fun x => ?_⟩
    rw [pow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]
    have h₁ : 0 < |α| := abs_pos.mpr hα
    have hc : 1 ≤ max 1 |α|⁻¹ := le_max_left .. 
    have h₂ : 1 ≤ max 1 |α|⁻¹ * |α| := by
      simpa only [inv_mul_cancel₀ h₁.ne'] using (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) |α|⁻¹) h₁.le)
    have h₃ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)
    nlinarith [sq_nonneg (|x|-1),sq_abs x]) W

@[simp] theorem parabolicRestriction_apply (W : 𝓢(ℝ,ℂ)) {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    parabolicRestriction W hα x = W (α*x^2) := rfl

/-- At the zero dual frequency the Σ₃ test function gives the complex
phase times the same half-line integral that occurs in Σ₄. -/
theorem parabolic_fourier_zero_mode (W : 𝓢(ℝ,ℂ)) {α a : ℝ} (hα : α ≠ 0) (ha : 0<a)
    (hW : ∀ t, t<a → W t=0) :
    (𝓕 (parabolicRestriction (𝓕 W) hα)) 0 =
      ((1-(Real.sign α:ℂ)*Complex.I)/(Real.sqrt |α|:ℂ))*∫ x in Ioi (0:ℝ),W (x^2) := by
  rw [schwartz_fourier_zero_integral]
  simp only [parabolicRestriction_apply]
  exact heathBrown_lemma_fourteen W hα ha hW

/-- The Σ₄ zero mode has the factor two from the full-line Fourier transform. -/
theorem parabolic_original_zero_mode (W : 𝓢(ℝ,ℂ)) :
    (𝓕 (parabolicRestriction W one_ne_zero)) 0 = 2*∫ x in Ioi (0:ℝ),W (x^2) := by
  rw [schwartz_fourier_zero_integral]
  let f (x : ℝ) := W (x^2)
  have h : Integrable f := by simpa [f] using integrable_schwartz_parabola W (α:=1) one_ne_zero
  have he : (∫ x in Iic 0,f x) = ∫ x in Ioi 0,f x := by
    simpa [f] using (integral_comp_neg_Ioi 0 f).symm
  change (∫ x : ℝ,W (1*x^2)) = _
  simp only [one_mul]
  change (∫ x : ℝ,f x) = 2*_
  rw [←integral_add_compl measurableSet_Ioi h,compl_Ioi,he,two_mul]

/-- For modulus at least two there is no zero integer term in the coprime
sum. The two signs give identical values on a parabolic test function. -/
theorem parabolic_coprime_sum_double (W : 𝓢(ℝ,ℂ)) {α X : ℝ} (hα : α≠0) (hX : 0<X)
    {k : ℕ} (hk : 2≤k) :
    (∑' n : ℤ,if k.Coprime n.natAbs then W (α*((n:ℝ)/X)^2) else 0) =
      2*∑' n : ℕ,if k.Coprime n then W (α*((n:ℝ)/X)^2) else 0 := by
  let f (n : ℤ) := if k.Coprime n.natAbs then W (α*((n:ℝ)/X)^2) else 0
  have hf : Summable f := by
    apply Summable.of_norm
    apply (schwartz_summable_scaled_lattice (parabolicRestriction W hα) hX).norm.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    dsimp only [f]
    split_ifs
    · exact le_rfl
    · simp
  have hnat := hf.comp_injective (show Function.Injective (fun n : ℕ => (n:ℤ)) from Int.ofNat_injective)
  have hsign (n : ℕ) : f (-(n+1)) = f ((n+1:ℕ):ℤ) := by
    change f (-((n+1:ℕ):ℤ)) = f ((n+1:ℕ):ℤ)
    simp only [f,Int.natAbs_neg,Int.cast_neg,neg_div,neg_sq]
  have hz : f 0 = 0 := by simp [f,show k ≠ 1 by omega]
  have hshift : (∑' n : ℕ,f ((n+1:ℕ):ℤ)) = ∑' n : ℕ,f (n:ℤ) := by
    have hh := hnat.tsum_eq_zero_add
    simpa [Function.comp_def,hz] using hh.symm
  rw [←tsum_nat_add_neg_add_one hf]
  simp_rw [hsign]
  have hnat' : Summable (fun n : ℕ => f (n:ℤ)) := hnat
  have hm : Summable (fun n : ℕ => f ((n+1:ℕ):ℤ)) := hnat.comp_injective Nat.succ_injective
  rw [hnat'.tsum_add hm,hshift,two_mul]
  simp [f]

/-- The subsidiary terms in (15), with an explicit zero-mode value z. -/
def parabolicPoissonCorrection (k : ℕ) (V : 𝓢(ℝ,ℂ)) (z : ℂ) (X U Y L : ℝ) : ℂ :=
  let low := k.divisors.filter (fun d : ℕ => (d:ℝ)≤Y)
  let high := k.divisors.filter (fun d : ℕ => ¬(d:ℝ)≤Y)
  (-(V 0))*(∑ d ∈ low,(ArithmeticFunction.moebius d:ℂ)) -
    (∑ d ∈ high,(ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)*z) +
      ∑ d ∈ low.filter (fun d : ℕ => ¬(d:ℝ)≤U),
        (ArithmeticFunction.moebius d:ℂ)*((X/d:ℝ):ℂ)*boundedSchwartzSum (𝓕 V) (X/d) L

/-- Lemma 13 for the positive parabolic sum with its precise factor 1/2.
Subsequent estimates can instantiate z by either zero-mode theorem above. -/
theorem parabolic_coprime_poisson_error (W : 𝓢(ℝ,ℂ)) {α A : ℝ} (hα : α≠0) (hA : 0<A) :
    let V := parabolicRestriction W hα
    let z := (𝓕 V) 0
    ∃ K : ℝ, 0<K ∧ ∀ (k : ℕ), 2≤k → ∀ (U X Y J L : ℝ),
      0<U → U≤X → X≤Y → 0<J → J≤X/U → J≤Y/X → (Y/X)^2≤L →
      ‖(∑' n : ℕ,if k.Coprime n then W (α*((n:ℝ)/X)^2) else 0) -
        (((k.totient:ℂ)/k)*X*z + parabolicPoissonCorrection k V z X U Y L)/2‖ ≤ K*X/J^A := by
  let V := parabolicRestriction W hα
  let z := (𝓕 V) 0
  obtain ⟨K,hK,H⟩ := heathBrown_coprime_poisson_error V hA
  refine ⟨K/2,by positivity,?_⟩
  intro k hk U X Y J L hu hx hy hj hju hjy hl
  have h := H k hk U X Y J L hu hx hy hj hju hjy hl
  have hsum := parabolic_coprime_sum_double W hα (hu.trans_le hx) hk
  change (∑' n : ℤ,if k.Coprime n.natAbs then V ((n:ℝ)/X) else 0) = _ at hsum
  rw [hsum] at h
  have happ : coprimePoissonApproximation k V X U Y L =
      ((k.totient:ℂ)/k)*X*z + parabolicPoissonCorrection k V z X U Y L := by
    dsimp only [coprimePoissonApproximation,parabolicPoissonCorrection,z]
    ring
  rw [happ] at h
  change ‖_ - (((k.totient:ℂ)/k)*X*z + parabolicPoissonCorrection k V z X U Y L)/2‖ ≤ _
  rw [show ∀ u v : ℂ, u-v/2=(2*u-v)/2 by intros; ring,norm_div]
  norm_num only [Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end
end AbcLFunctions.HeathBrown



