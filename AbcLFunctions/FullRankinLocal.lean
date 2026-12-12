import AbcLFunctions.ModularCoefficientMatching
import AbcLFunctions.RankinSquareMean

/-! The local factors of the Dirichlet series of all squared elliptic
coefficients, including the good prime 2 when the conductor is odd. -/

namespace AbcLFunctions
open Complex PowerSeries
noncomputable section

private theorem elliptic_prime_power_rec (E : RationalCurve) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    E.val.LFunction (p^(j+2)) = E.val.LFunction p * E.val.LFunction (p^(j+1)) -
      (if p ∣ curveAlgorithmicConductor E then 0 else (p:ℤ)) * E.val.LFunction (p^j) := by
  obtain ⟨v,rfl⟩ := rationalPlacePrime_cover p hp
  let P := primeExpansion (rationalPlacePrime_prime v) E.val.LFunction
  have h₀ : (rationalPlacePolynomial E v : PowerSeries ℤ).constantCoeff = 1 :=
    (Polynomial.constantCoeff_coe _).trans (rationalPlacePolynomial_coeff_zero E v)
  have h : (rationalPlacePolynomial E v : PowerSeries ℤ) * P = 1 := by
    rw [show P = _ from primeExpansion_rationalLFunction E v, mul_invOfUnit _ _ h₀]
  rw [rationalPlacePolynomial_at_level] at h
  push_cast at h
  rw [add_mul,sub_mul,one_mul,mul_assoc (C _),mul_assoc (C _)] at h
  have hc := congrArg (coeff (j+2)) h
  have h₁ : coeff (j+2) (X*P) = coeff (j+1) P := by
    simp
  have h₂ : coeff (j+2) (X^2*P) = coeff j P := by
    simp
  simp only [map_add,map_sub,coeff_C_mul,h₁,h₂,coeff_one,P,primeExpansion_coeff] at hc
  simp at hc
  split_ifs at hc ⊢ <;> linear_combination hc

/-- The coefficient at a prime of bad reduction is zero or a sign. -/
theorem bad_prime_trace_cases (E : RationalCurve) {p : ℕ} (hp : p.Prime)
    (hbad : p ∣ curveAlgorithmicConductor E) :
    E.val.LFunction p = 0 ∨ E.val.LFunction p = 1 ∨ E.val.LFunction p = -1 := by
  obtain ⟨v,rfl⟩ := rationalPlacePrime_cover p hp
  have hg : ¬ rationalPlaceGoodAt E v :=
    fun h => (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mp h hbad
  rw [rationalLFunction_prime]
  unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
  unfold rationalPlaceGoodAt at hg
  rw [ite_eq_right hg]
  split_ifs <;> norm_num [Polynomial.coeff_one]

private theorem sum_squares_recurrence (u : ℕ → ℂ) (a b t : ℂ)
    (h₀ : u 0 = 1) (h₁ : u 1 = a)
    (hrec : ∀ j, u (j+2) = a*u (j+1) - b*u j)
    (hs : Summable fun j => (u j)^2*t^j) :
    ((1-b*t)*((1+b*t)^2-a^2*t)) * (∑' j, (u j)^2*t^j) = 1+b*t := by
  let f (j : ℕ) := (u j)^2*t^j
  have hshift (j : ℕ) : Summable fun k => f (k+j) := (summable_nat_add_iff j).mpr hs
  have hsum (j : ℕ) : f j + (∑' k, f (k+(j+1))) = ∑' k, f (k+j) := by
    simpa only [zero_add,Nat.add_right_comm,Nat.add_assoc,Nat.add_comm 1 j]
      using (hshift j).tsum_eq_zero_add.symm
  have hr (j : ℕ) : f (j+3) = ((a^2-b)*t)*f (j+2) -
      ((b*(a^2-b))*t^2)*f (j+1) + (b^3*t^3)*f j := by
    dsimp only [f]
    rw [hrec (j+1),hrec j]
    simp only [pow_add,pow_one]
    ring
  let S (j : ℕ) := ∑' k, f (k+j)
  have H : S 3 = ((a^2-b)*t)*S 2 - ((b*(a^2-b))*t^2)*S 1 + (b^3*t^3)*S 0 := by
    unfold S
    simp only [Nat.add_zero]
    rw [show (fun j => f (j+3)) = _ from funext hr,
      (((hshift 2).mul_left _).sub ((hshift 1).mul_left _)).tsum_add (hs.mul_left _),
      ((hshift 2).mul_left _).tsum_sub ((hshift 1).mul_left _)]
    simp only [tsum_mul_left,f]
  have hA : f 0 + S 1 = S 0 := hsum 0
  have hB : f 1 + S 2 = S 1 := hsum 1
  have hC : f 2 + S 3 = S 2 := hsum 2
  simp only [f,h₀,h₁,hrec 0,one_pow,pow_zero,mul_one,pow_one,zero_add] at hA hB hC
  change _ * S 0 = _
  linear_combination H - hC + ((a^2-b)*t-1)*hB +
    ((a^2-b)*t-1-b*(a^2-b)*t^2)*hA

/-- Write the local series in the variable t = p^(-(s+1)); in classical
normalization the second coefficient of the Euler polynomial is p or zero. -/
def rankinLocalFactor (E : RationalCurve) (p : ℕ) (t : ℂ) : ℂ :=
  let b : ℂ := if p ∣ curveAlgorithmicConductor E then 0 else p
  (1+b*t) / ((1-b*t)*((1+b*t)^2-(E.val.LFunction p:ℂ)^2*t))

private theorem sum_sq_prime_mul_den (E : RationalCurve) {p : ℕ} (hp : p.Prime) (t : ℂ)
    (hs : Summable fun j : ℕ => (E.val.LFunction (p^j):ℂ)^2*t^j) :
    let b : ℂ := if p ∣ curveAlgorithmicConductor E then 0 else p
    (1-b*t)*((1+b*t)^2-(E.val.LFunction p:ℂ)^2*t) *
      (∑' j, (E.val.LFunction (p^j):ℂ)^2*t^j) = 1+b*t := by
  apply sum_squares_recurrence (fun j => (E.val.LFunction (p^j):ℂ)) _ _ _ (by simp [rationalLFunction_coeff_one])
    (by simp) _ hs
  intro j
  exact_mod_cast elliptic_prime_power_rec E hp j

/-- Sum the local series on the open disc where the numerator cannot vanish. -/
theorem tsum_sq_prime_eq_rankinLocalFactor (E : RationalCurve) {p : ℕ} (hp : p.Prime) {t : ℂ}
    (ht : ‖(p:ℂ)*t‖ < 1)
    (hs : Summable fun j : ℕ => (E.val.LFunction (p^j):ℂ)^2*t^j) :
    (∑' j, (E.val.LFunction (p^j):ℂ)^2*t^j) = rankinLocalFactor E p t := by
  let b : ℂ := if p ∣ curveAlgorithmicConductor E then 0 else p
  have hbt : ‖b*t‖ < 1 := by unfold b; split <;> simp_all
  have hn : 1+b*t ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h,norm_neg,norm_one] at hbt
    exact lt_irrefl _ hbt
  have he := sum_sq_prime_mul_den E hp t hs
  change _ * _ = 1+b*t at he
  apply (eq_div_iff (left_ne_zero_of_mul (he ▸ hn))).mpr
  simpa only [mul_comm] using he

theorem rankinLocalFactor_bad (E : RationalCurve) {p : ℕ} (hd : p ∣ curveAlgorithmicConductor E)
    (t : ℂ) : rankinLocalFactor E p t = (1-(E.val.LFunction p:ℂ)^2*t)⁻¹ := by
  simp [rankinLocalFactor,hd]

/-- Exact dyadic factor at s = 1 for a curve of odd conductor. -/
theorem rankinLocalFactor_two_good (E : RationalCurve) (hodd : ¬ 2 ∣ curveAlgorithmicConductor E) :
    rankinLocalFactor E 2 (1/4) = 12/(9-(E.val.LFunction 2:ℂ)^2) := by
  simp only [rankinLocalFactor,ite_eq_right hodd,Nat.cast_ofNat]
  rw [show ((1-2*(1/4:ℂ))*((1+2*(1/4:ℂ))^2-(E.val.LFunction 2:ℂ)^2*(1/4))) =
    (9-(E.val.LFunction 2:ℂ)^2)/8 by ring,div_div_eq_mul_div]
  congr 1
  ring

/-- The central local factor in real, classical normalization. -/
def rankinCentralFactor (E : RationalCurve) (p : ℕ) : ℝ :=
  let a : ℝ := E.val.LFunction p
  let q : ℝ := p
  if p ∣ curveAlgorithmicConductor E then (1-a^2/q^2)⁻¹
  else q^2*(q+1)/((q-1)*((q+1)^2-a^2))

private theorem elliptic_rankin_central_den (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    let b : ℝ := if p ∣ curveAlgorithmicConductor E then 0 else p
    let t := ((p:ℝ)^2)⁻¹
    0 < (1-b*t)*((1+b*t)^2-(E.val.LFunction p:ℝ)^2*t) := by
  have hq : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp₀ : 0 < (p:ℝ) := by linarith
  by_cases hd : p ∣ curveAlgorithmicConductor E
  · have ha : (E.val.LFunction p:ℝ)^2 ≤ 1 := by
      rcases bad_prime_trace_cases E hp hd with h|h|h <;> norm_num [h]
    simp only [ite_eq_left hd,zero_mul,sub_zero,add_zero,one_pow,one_mul]
    rw [← div_eq_mul_inv,sub_pos,div_lt_one (sq_pos_of_pos hp₀)]
    nlinarith
  · have ha := rationalLFunction_prime_sq_le E hp
    have h₁ : 0 < (p:ℝ)-1 := sub_pos.mpr hq
    have h₂ : 0 < ((p:ℝ)+1)^2-(E.val.LFunction p:ℝ)^2 := by nlinarith [sq_pos_of_pos h₁]
    simp only [ite_eq_right hd]
    convert div_pos (mul_pos h₁ h₂) (pow_pos hp₀ 3) using 1
    field_simp

theorem rankinLocalFactor_at_center (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    rankinLocalFactor E p (((p:ℂ)^2)⁻¹) = (rankinCentralFactor E p : ℂ) := by
  unfold rankinCentralFactor rankinLocalFactor
  have hq : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  by_cases hd : p ∣ curveAlgorithmicConductor E
  · simp [hd,div_eq_mul_inv]
  · simp only [ite_eq_right hd,ofReal_div,ofReal_mul,ofReal_pow,ofReal_add,ofReal_sub,
      ofReal_intCast,ofReal_natCast,ofReal_one]
    rw [show 1+(p:ℂ)*((p:ℂ)^2)⁻¹ = (p+1)/p by field_simp,
      show 1-(p:ℂ)*((p:ℂ)^2)⁻¹ = (p-1)/p by field_simp,
      show (((p:ℂ)+1)/p)^2-(E.val.LFunction p:ℂ)^2*((p:ℂ)^2)⁻¹ =
        (((p:ℂ)+1)^2-(E.val.LFunction p:ℂ)^2)/(p:ℂ)^2 by field_simp]
    rw [div_mul_div_comm,div_div_div_comm]
    field_simp

theorem rankinLocalFactor_continuousAt_one (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    ContinuousAt (fun z : ℂ => rankinLocalFactor E p ((p:ℂ)^(-(z+1)))) 1 := by
  let b : ℝ := if p ∣ curveAlgorithmicConductor E then 0 else p
  let t (z : ℂ) := (p:ℂ)^(-(z+1))
  have hp₀ : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have ht : ContinuousAt t 1 := by dsimp [t]; fun_prop
  have ht₁ : t 1 = ((p:ℂ)^2)⁻¹ := by norm_num [t,Complex.cpow_neg]
  have hb : (b:ℂ) = (if p ∣ curveAlgorithmicConductor E then 0 else p : ℂ) := by
    simp [b,apply_ite Complex.ofReal]
  have hnR := (elliptic_rankin_central_den E hp).ne'
  change (1-b*((p:ℝ)^2)⁻¹)*((1+b*((p:ℝ)^2)⁻¹)^2-(E.val.LFunction p:ℝ)^2*((p:ℝ)^2)⁻¹) ≠ 0 at hnR
  have hn : (1-(b:ℂ)*t 1)*((1+(b:ℂ)*t 1)^2-(E.val.LFunction p:ℂ)^2*t 1) ≠ 0 := by
    rw [ht₁]
    simpa only [ofReal_mul,ofReal_sub,ofReal_add,ofReal_inv,ofReal_pow,ofReal_one,
      ofReal_natCast,ofReal_intCast] using Complex.ofReal_ne_zero.mpr hnR
  unfold rankinLocalFactor
  simp only [← hb]
  exact (continuousAt_const.add (continuousAt_const.mul ht)).div
    ((continuousAt_const.sub (continuousAt_const.mul ht)).mul
      (((continuousAt_const.add (continuousAt_const.mul ht)).pow 2).sub (continuousAt_const.mul ht))) hn

private theorem two_trace_sq_le_four (E : RationalCurve) : (E.val.LFunction 2:ℝ)^2 ≤ 4 := by
  have h : E.val.LFunction 2 ^ 2 ≤ 8 := by exact_mod_cast rationalLFunction_prime_sq_le E Nat.prime_two
  have h₁ : -2 ≤ E.val.LFunction 2 := by
    by_contra! h'
    have : E.val.LFunction 2 ≤ -3 := by omega
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show E.val.LFunction 2+3 ≤ 0 by omega)
      (show E.val.LFunction 2-3 ≤ 0 by omega)]
  have h₂ : E.val.LFunction 2 ≤ 2 := by
    by_contra! h'
    have : 3 ≤ E.val.LFunction 2 := by omega
    nlinarith [mul_nonneg (show 0 ≤ E.val.LFunction 2-3 by omega) (show 0 ≤ E.val.LFunction 2+3 by omega)]
  exact_mod_cast (show E.val.LFunction 2^2 ≤ 4 by
    nlinarith [mul_nonneg (show 0 ≤ E.val.LFunction 2+2 by omega) (show 0 ≤ 2-E.val.LFunction 2 by omega)])

theorem rankinCentralFactor_two_good_bounds (E : RationalCurve) (hd : ¬ 2 ∣ curveAlgorithmicConductor E) :
    1 ≤ rankinCentralFactor E 2 ∧ rankinCentralFactor E 2 ≤ 12/5 := by
  have ha := two_trace_sq_le_four E
  have hd₀ : 0 < 9-(E.val.LFunction 2:ℝ)^2 := by linarith
  norm_num [rankinCentralFactor,hd]
  constructor
  · rw [le_div_iff₀ hd₀]; nlinarith [sq_nonneg (E.val.LFunction 2:ℝ)]
  · rw [div_le_div_iff₀ hd₀ (by norm_num : (0:ℝ) < 5)]; linarith

end
end AbcLFunctions
