import AbcLFunctions.FreyRightOuterBound
import AbcLFunctions.DyadicCentralSeries

namespace AbcLFunctions
open Finset
noncomputable section

/-- Dyadic mean bounds imply absolute convergence and a quantitative majorant
for the actual central scalar series, including its correction factors. -/
theorem central_terms_of_dyadic_moment {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n)
    (htwist : ∀ d, TwistAdmissible (I.conductor E) d → ‖P.incompleteL E d (1/2)‖ ≤ v d.natAbs)
    {K ν : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν)
    (hb : ∀ j : ℕ, ∑ n ∈ Ico (2^j) (2^(j+1)), v n ≤ K*((2:ℝ)^j)^(1+ν))
    (w : ℂ) (hw : 1+ν < w.re) :
    Summable (fun i => ‖P.term E (1/2) w i‖) ∧
      ∑' i, ‖P.term E (1/2) w i‖ ≤ (2*K/(1-(2:ℝ)^(1+ν-w.re))) *
        ∑' m : ℕ, (m.divisors.card:ℝ)^5/(m:ℝ)^2 := by
  let b (n : ℕ) := v n / (n:ℝ)^w.re
  let u (d : ℤ) := b d.natAbs
  let c (m : ℕ) := (m.divisors.card:ℝ)^5/(m:ℝ)^2
  have hw₁ : 1 ≤ w.re := by linarith
  have hwpos : 0 < w.re := by linarith
  have ha := summable_of_dyadic_first_moment v hv hK hν (ρ := w.re-1) (by linarith) hb
  rw [show 1+(w.re-1) = w.re by ring,show ν-(w.re-1) = 1+ν-w.re by ring] at ha
  have hbₛ : Summable b := ha.1
  have hu : Summable u := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    simp only [u,Int.natAbs_neg,Int.natAbs_natCast,and_self]
    exact hbₛ
  have hu₀ (d : ℤ) : 0 ≤ u d := div_nonneg (hv _) (by positivity)
  have hc : Summable c := summable_divisorCard_pow_five_div_sq
  have hc₀ (m : ℕ) : 0 ≤ c m := by dsimp [c]; positivity
  have hprod := hu.mul_of_nonneg hc hu₀ hc₀
  have hm (i : ℤ × ℕ) : ‖P.term E (1/2) w i‖ ≤ u i.1*c i.2 := by
    have h := norm_central_term_le P E (ρ := 0) (hv i.1.natAbs) w hw₁ i
      (fun hd => by simpa only [Real.rpow_zero,mul_one] using htwist i.1 hd)
    simpa only [u,b,c,zero_sub,Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv] using h
  have hs := hprod.of_nonneg_of_le (fun _ => norm_nonneg _) hm
  refine ⟨hs,(hs.tsum_le_tsum hm hprod).trans ?_⟩
  have ht := tsum_nat_add_neg hu
  simp only [u,Int.natAbs_neg,Int.natAbs_natCast,Int.natAbs_zero,
    show b 0 = 0 by simp [b,Real.zero_rpow hwpos.ne'],add_zero,hbₛ.tsum_add hbₛ] at ht
  rw [hprod.tsum_prod]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  apply mul_le_mul_of_nonneg_right _ (tsum_nonneg hc₀)
  change ∑' z : ℤ, b z.natAbs ≤ _
  rw [← ht]
  have h := ha.2
  change ∑' n, b n ≤ _ at h
  exact (add_le_add h h).trans_eq (by ring)

/-- The meromorphic continuation agrees with the absolutely convergent
expansion on the right of the dyadic moment exponent. -/
theorem scalar_right_of_dyadic_moment {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (v : ℕ → ℝ) (hv : ∀ n, 0 ≤ v n)
    (htwist : ∀ d, TwistAdmissible (I.conductor E) d → ‖D.inputs.incompleteL E d (1/2)‖ ≤ v d.natAbs)
    {K ν : ℝ} (hK : 0 ≤ K) (hν : 0 ≤ ν)
    (hb : ∀ j : ℕ, ∑ n ∈ Ico (2^j) (2^(j+1)), v n ≤ K*((2:ℝ)^j)^(1+ν))
    (hfar : ∃ B : ℝ, ∀ w : ℂ, B < w.re →
      D.Z E (1/2) w = (∑' i, D.inputs.term E (1/2) w i)/2)
    (w : ℂ) (hw : 1+ν < w.re) :
    D.Z E (1/2) w = (∑' i, D.inputs.term E (1/2) w i)/2 ∧
      ‖D.Z E (1/2) w‖ ≤ (K/(1-(2:ℝ)^(1+ν-w.re))) *
        ∑' m : ℕ, (m.divisors.card:ℝ)^5/(m:ℝ)^2 := by
  have h r hr := central_terms_of_dyadic_moment D.inputs E v hv htwist hK hν hb r hr
  have he := centralSeries_eq_of_summable D E (ρ := ν)
    (fun r _ hr => (h (r:ℂ) (by change 1+ν < r; linarith)).1) hfar w (by linarith) (by linarith)
  refine ⟨he,?_⟩
  rw [he,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num]
  apply (div_le_div_of_nonneg_right ((norm_tsum_le_tsum_norm (h w hw).1).trans (h w hw).2)
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end
end AbcLFunctions
