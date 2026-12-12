import AbcLFunctions.FreyDyadicMoment
import AbcLFunctions.DyadicCentralSeries
import AbcLFunctions.ControlledEulerBounds
import AbcLFunctions.CharacterEllipticTube

namespace AbcLFunctions
open Finset DirichletSide
noncomputable section

/-- The central incomplete L-value uses the original omitted set, even if
the twisting parameter is ramified there. -/
theorem norm_rationalIncompleteL_central_le (F : TateLevelFrickeForms)
    {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (d : ℤ),
      ‖rationalIncompleteL F.bsdInvariants E d (1/2)‖ ≤ C*(curveAlgorithmicConductor E:ℝ)^δ *
        ‖F.bsdInvariants.lFunction (twistAt E d) 1‖ := by
  obtain ⟨K,hK,hk⟩ := rationalCanonicalOmittedEulerProduct_uniform_lower hδ
  refine ⟨K⁻¹,inv_pos.mpr hK,?_⟩
  intro E d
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
  rw [rationalIncompleteL,show (1/2:ℂ)+1/2 = 1 by norm_num,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hO (norm_nonneg _)

/-- Dyadic first moments after deletion of all factors above `2N`, uniformly
over the auxiliary character with the conductor expressed in the original level. -/
theorem frey_character_incomplete_dyadic_moment (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
      (D : ℝ) (rows : Finset ℕ), 1 ≤ D →
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) ∧
        D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖rationalIncompleteL F.bsdInvariants (freyCurve t)
        (characterTwistParameter ξ * (d:ℤ)) (1/2)‖ ≤
        B*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/2+ε)*D^(1+ν) := by
  let η := min ν (ε/3)
  have hη : 0 < η := lt_min hν (by positivity)
  obtain ⟨A,hA,havg⟩ := frey_character_dyadic_moment F HB hη
  obtain ⟨C,hC,hinc⟩ := norm_rationalIncompleteL_central_le F hη
  let e := 1/4+η
  have he : 0 ≤ e := by dsimp [e]; linarith
  let B := C*A*((2:ℝ)^13)^e
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro t ξ D rows hD hr
  let E := freyCurve t
  let N := curveAlgorithmicConductor E
  let κ := characterTwistParameter ξ
  let W := twistAt E κ
  have hκ : κ ≠ 0 := Int.natAbs_ne_zero.mp (by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
    exact (squarefree_squarefreePart _).ne_zero)
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hN := zero_lt_one.trans_le hN₁
  have hQ : (curveAlgorithmicConductor W:ℝ)^e ≤ ((2:ℝ)^13*(N:ℝ)^2)^e :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast frey_characterTwist_conductor_bound F t ξ) he
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul hN.le] at hQ
  have hL (d : ℕ) (hd : d ∈ rows) : ‖rationalIncompleteL F.bsdInvariants E (κ*(d:ℤ)) (1/2)‖ ≤
      C*(N:ℝ)^η*‖F.bsdInvariants.lFunction (twistAt W (d:ℤ)) 1‖ := by
    rw [show twistAt W (d:ℤ) = twistAt E (κ*(d:ℤ)) from
      twistAt_twistAt_eq_product E hκ (Int.natCast_ne_zero.mpr (hr d hd).1.ne_zero)]
    exact hinc E _
  have hb := havg t ξ D rows hD hr
  have hNpow : (N:ℝ)^(η+2*e) ≤ (N:ℝ)^(1/2+ε) :=
    Real.rpow_le_rpow_of_exponent_le hN₁ (by dsimp [e]; linarith [show η ≤ ε/3 from min_le_right ..])
  calc
    _ ≤ _ := sum_le_sum hL
    _ = _ := (mul_sum ..).symm
    _ ≤ C*(N:ℝ)^η*(A*((2:ℝ)^13)^e*((N:ℝ)^(2*e))*D^(1+ν)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hb.trans
      have hp := mul_le_mul (mul_le_mul_of_nonneg_left hQ hA.le)
        (Real.rpow_le_rpow_of_exponent_le hD (show 1+η ≤ 1+ν by linarith [show η ≤ ν from min_le_left ..]))
        (by positivity) (by positivity)
      convert hp using 1
      push_cast
      ring
    _ = B*(N:ℝ)^(η+2*e)*D^(1+ν) := by dsimp [B]; rw [Real.rpow_add hN]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNpow (by dsimp [B]; positivity)) (by positivity)

private theorem summable_divisorCard_eight :
    Summable (fun m : ℕ => (m.divisors.card:ℝ)^8/(m:ℝ)^2) := by
  obtain ⟨C,_,hC⟩ := cardDivisors_le_rpow (δ := 1/16) (by norm_num)
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-3/2:ℝ) < -1)).mul_left (C^8)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hs
  by_cases hm : m = 0
  · simp [hm,Real.zero_rpow (by norm_num : (-3/2:ℝ) ≠ 0)]
  have hmpos : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  calc
    _ ≤ (C*(m:ℝ)^(1/16:ℝ))^8/(m:ℝ)^2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hC m) _) (by positivity)
    _ = C^8*((m:ℝ)^(1/2:ℝ)/(m:ℝ)^(2:ℝ)) := by
      rw [mul_pow,mul_div_assoc,← Real.rpow_mul_natCast hmpos.le,Real.rpow_two]
      norm_num
    _ = _ := by rw [← Real.rpow_sub hmpos]; norm_num

/-- Uniform dyadic first moments give absolute bounds for every character series. -/
theorem character_right_series_of_dyadic {ι : Type*} (F : TateLevelFrickeForms) (family : ι → RationalCurve)
    {ρ ν e A : ℝ} (hρ : 0 < ρ) (hν : 0 ≤ ν) (hνρ : ν < ρ) (hA : 0 < A)
    (hmoment : ∀ (t : ι)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (family t)))
      (j : ℕ) (rows : Finset ℕ),
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (family t)) ∧
        2^j ≤ d ∧ d < 2^(j+1)) →
      ∑ d ∈ rows, ‖rationalIncompleteL F.bsdInvariants (family t)
        (characterTwistParameter ξ * (d:ℤ)) (1/2)‖ ≤
        A*(curveAlgorithmicConductor (family t):ℝ)^e*((2:ℝ)^j)^(1+ν)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : ι)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (family t)))
      (weight : ℕ → ℂ), (∀ n, ‖weight n‖ ≤ 1) → ∀ w : ℂ, 1+ρ ≤ w.re →
      let a r := characterEllipticTerm F.bsdInvariants.dirichletInputs (family t)
        (characterTwistParameter ξ) weight r (1/2,w)
      Summable (fun r => ‖a r‖) ∧ ∑' r, ‖a r‖ ≤ B*(curveAlgorithmicConductor (family t):ℝ)^e := by
  classical
  let c (m : ℕ) := (m.divisors.card:ℝ)^8/(m:ℝ)^2
  have hc : Summable c := summable_divisorCard_eight
  have hc₀ (m : ℕ) : 0 ≤ c m := by dsimp [c]; positivity
  let H := 1-(2:ℝ)^(ν-ρ)
  have hH : 0 < H := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hνρ))
  have hc' : 0 ≤ ∑' m, c m := tsum_nonneg hc₀
  refine ⟨A/H*(1+∑' m, c m),by positivity,?_⟩
  intro t ξ weight hweight w hw
  let E := family t
  let N := curveAlgorithmicConductor E
  let κ := characterTwistParameter ξ
  let P := F.bsdInvariants.dirichletInputs
  let v (d : ℕ) := if Squarefree d ∧ d.Coprime (2*N) then
    ‖rationalIncompleteL F.bsdInvariants E (κ*(d:ℤ)) (1/2)‖ else 0
  let b (d : ℕ) := v d/(d:ℝ)^(1+ρ)
  have hv (d : ℕ) : 0 ≤ v d := by dsimp [v]; split <;> positivity
  have hb₀ (d : ℕ) : 0 ≤ b d := div_nonneg (hv d) (by positivity)
  let K := A*(N:ℝ)^e
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb := summable_of_dyadic_first_moment v hv hK hν hνρ (fun j => by
    dsimp only [v]
    rw [← sum_filter]
    apply hmoment t ξ j
    intro d hd
    obtain ⟨hi,hs,hc⟩ := mem_filter.mp hd
    exact ⟨hs,hc,mem_Ico.mp hi⟩)
  let g (i : ℕ × ℕ) := b i.1*c i.2
  have hg : Summable g := hb.1.mul_of_nonneg hc hb₀ hc₀
  have hg₀ (i : ℕ × ℕ) : 0 ≤ g i := mul_nonneg (hb₀ _) (hc₀ _)
  let index (r : ℕ) : ℕ × ℕ := if r = 0 then (0,0) else (squarefreePart r,squarePart r)
  have hi : Function.Injective index := by
    have inv (r : ℕ) : (index r).1*(index r).2^2 = r := by
      by_cases hr : r = 0
      · simp [hr,index]
      · simpa [index,hr] using squarefreePart_mul_squarePart r hr
    intro r s he
    rw [← inv r,← inv s,he]
  let a (r : ℕ) := characterEllipticTerm P E κ weight r (1/2,w)
  have hdom (r : ℕ) : ‖a r‖ ≤ g (index r) := by
    unfold a characterEllipticTerm
    split_ifs with hr
    · let d := squarefreePart r
      let m := squarePart r
      have hd := squarefree_squarefreePart r
      have hdm : d*m^2 = r := squarefreePart_mul_squarePart r hr.1
      have hcop : d.Coprime (2*N) ∧ m.Coprime (2*N) := by
        have h : (d*m^2).Coprime (2*N) := hdm ▸ hr.2
        simpa only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0 < (2:ℕ))] using h
      have hm : 0 < m := Nat.pos_of_ne_zero (squarePart_ne_zero _)
      have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast hm
      have hr₁ : 1 ≤ (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr.1
      have hrR := zero_lt_one.trans_le hr₁
      have hv' : v d = _ := ite_eq_left (And.intro hd hcop.1)
      have hcorr := arbitraryTwistCorrection_norm_divisorCard P E (κ*(d:ℤ)) hm hcop.2
        (z := 1/2) (by norm_num)
      have hden : (d:ℝ)^(1+ρ)*(m:ℝ)^2 ≤ (r:ℝ)^w.re := by
        apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hr₁ hw)
        have he : (d:ℝ)*(m:ℝ)^2 = r := by exact_mod_cast hdm
        rw [← he,Real.mul_rpow (by positivity) (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nth_rw 1 [← Real.rpow_one ((m:ℝ)^2)]
        exact Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ((m:ℝ)-1)]) (by linarith)
      rw [norm_div,Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hr.1),norm_mul,norm_mul]
      simp only [index,ite_eq_right hr.1,g]
      change _ ≤ b d*c m
      dsimp only [b,c]
      rw [hv',div_mul_div_comm]
      have hdR : 0 < (d:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd.ne_zero)
      have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
      apply div_le_div₀ (by positivity) _ (by positivity) hden
      calc
        _ ≤ 1*(‖rationalIncompleteL F.bsdInvariants E (κ*(d:ℤ)) (1/2)‖*(m.divisors.card:ℝ)^8) :=
          mul_le_mul (hweight _) (mul_le_mul_of_nonneg_left hcorr (norm_nonneg _)) (by positivity) (by norm_num)
        _ = _ := one_mul _
    · exact (norm_zero (E := ℂ)).le.trans (hg₀ _)
  have hs := (hg.comp_injective hi).of_nonneg_of_le (fun r => norm_nonneg (a r)) hdom
  refine ⟨hs,(hs.tsum_le_tsum hdom (hg.comp_injective hi)).trans ((tsum_comp_le_tsum_of_inj hg hg₀ hi).trans ?_)⟩
  rw [hg.tsum_prod]
  dsimp only [g]
  simp_rw [tsum_mul_left]
  rw [tsum_mul_right]
  calc
    _ ≤ (K/H)*(1+∑' m, c m) := mul_le_mul hb.2 (by linarith) hc' (by positivity)
    _ = _ := by dsimp [K]; ring

/-- Specialization of the dyadic estimate to the Frey curves. -/
theorem frey_character_right_series_of_dyadic (F : TateLevelFrickeForms)
    {ρ ν e A : ℝ} (hρ : 0 < ρ) (hν : 0 ≤ ν) (hνρ : ν < ρ) (hA : 0 < A)
    (hmoment : ∀ (t : AbcTriple)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
      (j : ℕ) (rows : Finset ℕ),
      (∀ d ∈ rows, Squarefree d ∧ d.Coprime (2*curveAlgorithmicConductor (freyCurve t)) ∧
        2^j ≤ d ∧ d < 2^(j+1)) →
      ∑ d ∈ rows, ‖rationalIncompleteL F.bsdInvariants (freyCurve t)
        (characterTwistParameter ξ * (d:ℤ)) (1/2)‖ ≤
        A*(curveAlgorithmicConductor (freyCurve t):ℝ)^e*((2:ℝ)^j)^(1+ν)) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
      (weight : ℕ → ℂ), (∀ n, ‖weight n‖ ≤ 1) → ∀ w : ℂ, 1+ρ ≤ w.re →
      let a r := characterEllipticTerm F.bsdInvariants.dirichletInputs (freyCurve t)
        (characterTwistParameter ξ) weight r (1/2,w)
      Summable (fun r => ‖a r‖) ∧ ∑' r, ‖a r‖ ≤ B*(curveAlgorithmicConductor (freyCurve t):ℝ)^e :=
  character_right_series_of_dyadic F freyCurve hρ hν hνρ hA hmoment

/-- The absolutely convergent elliptic expansion in §4.2 for each pair of
characters. The weight in the positive twisting index can be any contraction. -/
theorem frey_character_right_series (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
      (weight : ℕ → ℂ), (∀ n, ‖weight n‖ ≤ 1) → ∀ w : ℂ, 1+ρ ≤ w.re →
      let a r := characterEllipticTerm F.bsdInvariants.dirichletInputs (freyCurve t)
        (characterTwistParameter ξ) weight r (1/2,w)
      Summable (fun r => ‖a r‖) ∧ ∑' r, ‖a r‖ ≤ B*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/2+ε) := by
  obtain ⟨A,hA,hm⟩ := frey_character_incomplete_dyadic_moment F HB (half_pos hρ) hε
  apply frey_character_right_series_of_dyadic F hρ (half_pos hρ).le (half_lt_self hρ) hA
  intro t ξ j rows hr
  apply hm t ξ ((2:ℝ)^j) rows (one_le_pow₀ (by norm_num))
  intro d hd
  obtain ⟨hs,hc,h₁,h₂⟩ := hr d hd
  refine ⟨hs,hc,by exact_mod_cast h₁,?_⟩
  rw [pow_succ,mul_comm] at h₂
  exact_mod_cast h₂

end
end AbcLFunctions
