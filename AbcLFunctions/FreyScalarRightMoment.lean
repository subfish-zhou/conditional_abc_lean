import AbcLFunctions.FreyDyadicMoment
import AbcLFunctions.DyadicScalarRight
import AbcLFunctions.PaperMain

namespace AbcLFunctions
open Finset
noncomputable section

private theorem norm_incomplete_central_le_full (F : TateLevelFrickeForms)
    (P : DirichletInputs F.bsdInvariants) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (d : ℤ),
      TwistAdmissible (curveAlgorithmicConductor E) d →
      ‖P.incompleteL E d (1/2)‖ ≤ C*(curveAlgorithmicConductor E:ℝ)^δ *
        ‖F.bsdInvariants.lFunction (twistAt E d) 1‖ := by
  obtain ⟨K,hK,hk⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower hδ
  refine ⟨K⁻¹,inv_pos.mpr hK,?_⟩
  intro E d hd
  let N := curveAlgorithmicConductor E
  let T := twistAt E d
  let V := rationalCanonicalOmittedEulerProduct T (2*N)
  have hp := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hp
  have hV : K*(N:ℝ)^(-δ) ≤ V := hk T N hp
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hprod := congrArg norm (rationalOmittedPolynomial_one_mul T (2*N))
  rw [norm_mul,norm_one,Complex.norm_of_nonneg hVpos.le] at hprod
  have hO : ‖rationalOmittedPolynomialProduct T (2*N) 1‖ ≤ K⁻¹*(N:ℝ)^δ := by
    change ‖_‖ * V = 1 at hprod
    have hh := inv_anti₀ (by positivity : 0 < K*(N:ℝ)^(-δ)) hV
    rw [Real.rpow_neg hN.le,mul_inv_rev,inv_inv,mul_comm] at hh
    apply le_trans _ hh
    rw [← one_div,le_div_iff₀ hVpos,hprod]
  rw [P.incompleteL_eq_rational _ hd,rationalIncompleteL,show (1/2:ℂ)+1/2 = 1 by norm_num,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hO (norm_nonneg _)

/-- The scalar Frey continuation on the right boundary of §4.2, obtained from
the quadratic large sieve and modular attachment. -/
theorem TateLevelFrickeForms.frey_scalar_right_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) (D : DoubleDirichlet F.bsdInvariants)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple) (w : ℂ), 1+ρ ≤ w.re →
      Summable (fun i => ‖D.inputs.term (freyCurve t) (1/2) w i‖) ∧
      D.Z (freyCurve t) (1/2) w = (∑' i, D.inputs.term (freyCurve t) (1/2) w i)/2 ∧
      ‖D.Z (freyCurve t) (1/2) w‖ ≤ B*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/4+ε) := by
  classical
  let ν := min (ρ/2) (ε/2)
  have hν : 0 < ν := lt_min (half_pos hρ) (half_pos hε)
  have hνρ : ν < ρ := (min_le_left ..).trans_lt (half_lt_self hρ)
  let e := 1/4+ν
  have he : 0 ≤ e := by dsimp [e]; linarith
  obtain ⟨A,hA,havg⟩ := frey_auxiliary_dyadic_moment F HB hν
  obtain ⟨C,hC,hinc⟩ := norm_incomplete_central_le_full F D.inputs hν
  let L := 2*C*A*((2:ℝ)^12)^e
  let H := 1-(2:ℝ)^(ν-ρ)
  have hH : 0 < H := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hνρ))
  let Z := ∑' m : ℕ, (m.divisors.card:ℝ)^5/(m:ℝ)^2
  have hZ : 0 ≤ Z := tsum_nonneg (fun m => by positivity)
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L/H*(1+Z),by positivity,?_⟩
  intro t w hw
  let E := freyCurve t
  let N := curveAlgorithmicConductor E
  have hN₁ : 1 ≤ (N:ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E) : 1 ≤ N)
  have hN := zero_lt_one.trans_le hN₁
  let ok (n : ℕ) := Squarefree n ∧ n.Coprime (2*N)
  let U (s : ℤ) (n : ℕ) := ‖F.bsdInvariants.lFunction (twistAt E (s*n)) 1‖
  let v (n : ℕ) := if ok n then C*(N:ℝ)^ν*(U 1 n+U (-1) n) else 0
  have hpos (s : ℤ) (n : ℕ) : 0 ≤ U s n := norm_nonneg _
  have hv (n : ℕ) : 0 ≤ v n := by dsimp only [v]; split <;> positivity
  have htw d (hd : TwistAdmissible (F.bsdInvariants.conductor E) d) :
      ‖D.inputs.incompleteL E d (1/2)‖ ≤ v d.natAbs := by
    rw [show v d.natAbs = C*(N:ℝ)^ν*(U 1 d.natAbs+U (-1) d.natAbs) from ite_eq_left hd.2]
    apply (hinc E d hd).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [U,one_mul,neg_one_mul]
    rcases Int.natAbs_eq d with h|h
    · nth_rw 1 [h]
      exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [← h]
      exact le_add_of_nonneg_left (norm_nonneg _)
  have hK : 0 ≤ L*(N:ℝ)^(e+ν) := by positivity
  have hb (j : ℕ) : ∑ n ∈ Ico (2^j) (2^(j+1)), v n ≤ L*(N:ℝ)^(e+ν)*((2:ℝ)^j)^(1+ν) := by
    let I := Ico (2^j) (2^(j+1))
    let R := I.filter ok
    have hs (s : ℤ) (ha : s.natAbs = 1) :
        ∑ n ∈ R, U s n ≤ A*(((2:ℝ)^12)^e*(N:ℝ)^e)*((2:ℝ)^j)^(1+ν) := by
      have hκ : SquarefreeTwist s := ⟨Int.natAbs_ne_zero.mp (by simp [ha]),by simp [ha]⟩
      have h := havg t s hκ (by simp [ha]) ((2:ℝ)^j) R (one_le_pow₀ (by norm_num)) (fun n hn => by
        obtain ⟨hi,hon⟩ := mem_filter.mp hn
        obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
        refine ⟨hon.1,hon.2,by exact_mod_cast h₁,?_⟩
        rw [pow_succ] at h₂
        rw [mul_comm]
        exact_mod_cast h₂)
      have hc : curveAlgorithmicConductor (twistAt E s) ≤ 2^12*N :=
        Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)))
          (frey_signTwist_conductor_dvd t ha)
      have hp : (curveAlgorithmicConductor (twistAt E s):ℝ)^e ≤ ((2:ℝ)^12*(N:ℝ))^e :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hc) he
      rw [Real.mul_rpow (by positivity) hN.le] at hp
      calc
        _ = _ := sum_congr rfl (fun n hn => congrArg (fun V => ‖F.bsdInvariants.lFunction V 1‖)
          (twistAt_twistAt_eq_product E hκ.1 (Int.natCast_ne_zero.mpr
            (mem_filter.mp hn).2.1.ne_zero)).symm)
        _ ≤ _ := h
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hA.le) (by positivity)
    have h1 := hs 1 (by decide)
    have h2 := hs (-1) (by decide)
    change ∑ n ∈ I, (if ok n then C*(N:ℝ)^ν*(U 1 n+U (-1) n) else 0) ≤ _
    rw [← sum_filter,← mul_sum,sum_add_distrib]
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (show 0 ≤ C*(N:ℝ)^ν by positivity)
      _ = _ := by dsimp only [L]; rw [Real.rpow_add hN e ν]; ring
  have hfar := central_far_right_of_uniform_twist_bounds D E
    (F.bsdFrickeForms.incomplete_compact_growth curveAlgorithmicConductor_dvd_leastIntegralDiscriminant D.inputs E)
  obtain ⟨heq,hbound⟩ := scalar_right_of_dyadic_moment D E v hv htw hK hν.le hb hfar w (by linarith)
  refine ⟨(central_terms_of_dyadic_moment D.inputs E v hv htw hK hν.le hb w (by linarith)).1,
    heq,hbound.trans ?_⟩
  have hwH : H ≤ 1-(2:ℝ)^(1+ν-w.re) :=
    sub_le_sub_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) _
  have hp : (N:ℝ)^(e+ν) ≤ (N:ℝ)^(1/4+ε) := Real.rpow_le_rpow_of_exponent_le hN₁ (by
    dsimp [e]; linarith [show ν ≤ ε/2 from min_le_right ..])
  calc
    _ ≤ (L*(N:ℝ)^(1/4+ε)/H)*(1+Z) := mul_le_mul
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hp hL.le) hH hwH) (by linarith) hZ (by positivity)
    _ = _ := by ring

/-- Specialization to the meromorphic continuation constructed for the paper. -/
theorem TateLevelFrickeForms.paper_scalar_right_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    let D := F.paperDoubleDirichlet
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple) (w : ℂ), 1+ρ ≤ w.re →
      Summable (fun i => ‖D.inputs.term (freyCurve t) (1/2) w i‖) ∧
      D.Z (freyCurve t) (1/2) w = (∑' i, D.inputs.term (freyCurve t) (1/2) w i)/2 ∧
      ‖D.Z (freyCurve t) (1/2) w‖ ≤ B*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/4+ε) :=
  F.frey_scalar_right_of_large_sieve HB F.paperDoubleDirichlet hρ hε

end
end AbcLFunctions
