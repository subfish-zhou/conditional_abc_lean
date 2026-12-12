import AbcLFunctions.QuadraticSieveSmoothing
import AbcLFunctions.DivisorMajorant

namespace AbcLFunctions
open Finset
noncomputable section

/-- Sum the weighted dyadic first moments in §4.2. The zero index contributes
zero with the division convention in Lean. -/
theorem summable_of_dyadic_first_moment (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n)
    {K ν ρ : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν) (hρ : ν < ρ)
    (hb : ∀ j : ℕ, ∑ n ∈ Ico (2^j) (2^(j+1)), v n ≤ K*((2:ℝ)^j)^(1+ν)) :
    Summable (fun n : ℕ => v n / (n:ℝ)^(1+ρ)) ∧
      ∑' n : ℕ, v n / (n:ℝ)^(1+ρ) ≤ K / (1-(2:ℝ)^(ν-ρ)) := by
  let f (n : ℕ) := v n / (n:ℝ)^(1+ρ)
  let r := (2:ℝ)^(ν-ρ)
  have hp : 0 < 1+ρ := by linarith
  have hf (n : ℕ) : 0 ≤ f n := div_nonneg (hv n) (by positivity)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hρ)
  have geom := (hasSum_geometric_of_lt_one hr hr₁).mul_left K
  have hblock (j : ℕ) : ∑ n ∈ Ico (2^j) (2^(j+1)), f n ≤ K*r^j := by
    have hpow : 0 < (2:ℝ)^j := by positivity
    calc
      _ ≤ ∑ n ∈ Ico (2^j) (2^(j+1)), v n / ((2:ℝ)^j)^(1+ρ) := by
        apply sum_le_sum
        intro n hn
        apply div_le_div_of_nonneg_left (hv n) (by positivity)
        apply Real.rpow_le_rpow hpow.le _ hp.le
        exact_mod_cast (mem_Ico.mp hn).1
      _ = (∑ n ∈ Ico (2^j) (2^(j+1)), v n) / ((2:ℝ)^j)^(1+ρ) := sum_div .. |>.symm
      _ ≤ _ := div_le_div_of_nonneg_right (hb j) (by positivity)
      _ = K*r^j := by
        rw [mul_div_assoc, ← Real.rpow_sub hpow, show 1+ν-(1+ρ) = ν-ρ by ring]
        dsimp [r]
        rw [← Real.rpow_natCast 2 j, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_mul_natCast (by norm_num)]
        rw [mul_comm (j:ℝ) (ν-ρ)]
  have hpartial (j : ℕ) : ∑ n ∈ range (2^j), f n ≤ ∑ k ∈ range j, K*r^k := by
    induction j with
    | zero => simp [f,Real.zero_rpow hp.ne']
    | succ j ih =>
      rw [← sum_range_add_sum_Ico f (show (2:ℕ)^j ≤ 2^(j+1) by rw [pow_succ]; omega),
        sum_range_succ (f := fun k => K*r^k)]
      exact add_le_add ih (hblock j)
  have hbound (n : ℕ) : ∑ d ∈ range n, f d ≤ K/(1-r) := by
    calc
      _ ≤ ∑ d ∈ range (2^n), f d := sum_le_sum_of_subset_of_nonneg
        (range_mono n.lt_two_pow_self.le) (fun d _ _ => hf d)
      _ ≤ _ := hpartial n
      _ ≤ ∑' j, K*r^j := geom.summable.sum_le_tsum _ (fun _ _ => mul_nonneg hK (pow_nonneg hr _))
      _ = _ := by rw [geom.tsum_eq, div_eq_mul_inv]
  exact ⟨summable_of_sum_range_le hf hbound, Real.tsum_le_of_sum_range_le hf hbound⟩

/-- The smoothed Jacobi value restricted to the chosen odd squarefree rows.
The extra predicate can select congruence classes or impose coprimality. -/
noncomputable def jacobiCentralWeight (E : RationalCurve) (Q : ℝ) (rows : Set ℕ) (d : ℕ) : ℝ := by
  classical
  exact if d ∈ rows then ‖∑' n : ℕ,
    (Real.exp (-(2*Real.pi/((d:ℝ)*Real.sqrt Q))*n) : ℂ) * sieveTerm E n d‖ else 0

/-- Absolute summability on the right boundary for the Jacobi expansion after
including the correction-factor majorant, with a uniform conductor power. -/
theorem elliptic_jacobi_right_majorant (HB : HeathBrownQuadraticLargeSieve)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : ν < ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (Q : ℝ) (rows : Set ℕ), 1 ≤ Q →
      (∀ d ∈ rows, Odd d ∧ Squarefree d) →
      let majorant (i : ℕ × ℕ) := (jacobiCentralWeight E Q rows i.1 / (i.1:ℝ)^(1+ρ)) *
        ((i.2.divisors.card:ℝ)^5/(i.2:ℝ)^2)
      Summable majorant ∧ ∑' i, majorant i ≤ C*Q^(1/4+ν) := by
  classical
  obtain ⟨K,hK,hsieve⟩ := elliptic_jacobi_smoothed_dyadic HB hν
  let c (m : ℕ) := (m.divisors.card:ℝ)^5/(m:ℝ)^2
  have hc : Summable c := summable_divisorCard_pow_five_div_sq
  have hc₀ (m : ℕ) : 0 ≤ c m := by dsimp [c]; positivity
  have htot : 0 ≤ ∑' m, c m := tsum_nonneg hc₀
  have hden : 0 < 1-(2:ℝ)^(ν-ρ) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by norm_num) (sub_neg.mpr hρ))
  refine ⟨K/(1-(2:ℝ)^(ν-ρ))*(1+∑' m, c m),by positivity,?_⟩
  intro E Q rows hQ hr
  let v := jacobiCentralWeight E Q rows
  have hv (d : ℕ) : 0 ≤ v d := by dsimp [v,jacobiCentralWeight]; split <;> positivity
  have hb (j : ℕ) : ∑ n ∈ Ico (2^j) (2^(j+1)), v n ≤ K*Q^(1/4+ν)*((2:ℝ)^j)^(1+ν) := by
    let S := (Ico (2^j) (2^(j+1))).filter (· ∈ rows)
    have hj : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
    have hs := hsieve E (2^j) Q S hj hQ (by
      intro d hd
      obtain ⟨hi, hrow⟩ := mem_filter.mp hd
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      refine ⟨(hr d hrow).1,(hr d hrow).2,by exact_mod_cast hl,?_⟩
      rw [pow_succ,mul_comm] at hu
      exact_mod_cast hu)
    simpa only [S,v,jacobiCentralWeight,sum_filter] using hs
  let b (n : ℕ) := v n / (n:ℝ)^(1+ρ)
  have hb₀ (n : ℕ) : 0 ≤ b n := div_nonneg (hv n) (by positivity)
  obtain ⟨hs,ht⟩ := summable_of_dyadic_first_moment v hv
    (mul_nonneg hK.le (Real.rpow_nonneg (zero_le_one.trans hQ) _)) hν.le hρ hb
  have hprod := Summable.mul_of_nonneg (f := b) (g := c) hs hc hb₀ hc₀
  refine ⟨hprod,?_⟩
  change ∑' i : ℕ × ℕ, b i.1 * c i.2 ≤ _
  rw [hprod.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  calc
    _ ≤ (K*Q^(1/4+ν)/(1-(2:ℝ)^(ν-ρ)))*(∑' m, c m) := mul_le_mul_of_nonneg_right ht htot
    _ ≤ (K*Q^(1/4+ν)/(1-(2:ℝ)^(ν-ρ)))*(1+∑' m, c m) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by ring

end
end AbcLFunctions
