import AbcLFunctions.FreyChandeeConductor
import AbcLFunctions.UniformCentralConvexity

namespace AbcLFunctions
open Finset DirichletSide
noncomputable section

/-- The conductor estimate needed for the absolute character expansion on the wide
right boundary of Proposition 3.5. The constant is uniform in the given family. -/
def TateLevelFrickeForms.AuxiliaryTwistConductorBound {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) (power : ℕ := 2) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (i : ι)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (family i)))
    (d : ℕ), Squarefree d → d.Coprime (2 * curveAlgorithmicConductor (family i)) →
    (curveAlgorithmicConductor (twistAt (family i) (characterTwistParameter ξ * (d : ℤ))) : ℝ) ≤
      K * (curveAlgorithmicConductor (family i) : ℝ)^power * (d : ℝ)^2

/-- Convexity at the central point gives absolute convergence for Re w > 13/8.
The majorant on each smaller closed half-plane is uniform in both characters. -/
theorem TateLevelFrickeForms.character_series_of_conductor_bound_pow {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) (power : ℕ) (levels : F.AuxiliaryTwistConductorBound family power)
    {ρ : ℝ} (hρ : 5/8 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : ι)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (family i)))
      (weight : ℕ → ℂ), (∀ n, ‖weight n‖ ≤ 1) → ∀ w : ℂ, 1+ρ ≤ w.re →
      let a r := characterEllipticTerm F.bsdInvariants.dirichletInputs (family i)
        (characterTwistParameter ξ) weight r (1/2,w)
      Summable (fun r => ‖a r‖) ∧ ∑' r, ‖a r‖ ≤ B*(curveAlgorithmicConductor (family i):ℝ)^(1/8 + (power:ℝ)*(5/16)) := by
  obtain ⟨K,hK,hlevels⟩ := levels
  obtain ⟨L,hL,hfull⟩ := F.bsdFrickeForms.uniform_central_convexity (δ := 1/16) (by norm_num)
  obtain ⟨U,hU,hinc⟩ := norm_rationalIncompleteL_central_le F (δ := 1/8) (by norm_num)
  let A := U*L*(4*K)^(5/16:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  apply character_right_series_of_dyadic F family (by linarith) (by norm_num : (0:ℝ) ≤ 5/8) hρ hA
  intro i ξ j rows hr
  let E := family i
  let N : ℝ := curveAlgorithmicConductor E
  let D : ℝ := (2:ℝ)^j
  let T (d : ℕ) := twistAt E (characterTwistParameter ξ * (d:ℤ))
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))
  have hD : 0 < D := by dsimp [D]; positivity
  have bound (d : ℕ) (hd : d ∈ rows) :
      ‖rationalIncompleteL F.bsdInvariants E (characterTwistParameter ξ*(d:ℤ)) (1/2)‖ ≤
        A*N^(1/8 + (power:ℝ)*(5/16))*D^(5/8:ℝ) := by
    obtain ⟨hs,hc,_,hu⟩ := hr d hd
    have hd' : (d:ℝ) ≤ 2*D := by
      rw [pow_succ,mul_comm] at hu
      dsimp only [D]
      exact_mod_cast hu.le
    have hq : (curveAlgorithmicConductor (T d):ℝ) ≤ (4*K*N^power)*D^2 := by
      calc
        _ ≤ K*N^power*(d:ℝ)^2 := hlevels i ξ d hs hc
        _ ≤ K*N^power*(2*D)^2 := by gcongr
        _ = _ := by ring
    have hv : ‖F.bsdInvariants.lFunction (T d) 1‖ ≤ L*(curveAlgorithmicConductor (T d):ℝ)^(5/16:ℝ) := by
      have hcN : F.bsdInvariants.conductor (T d) = curveAlgorithmicConductor (T d) := rfl
      simpa only [hcN, show (1/4+1/16:ℝ) = 5/16 by norm_num] using hfull (T d)
    calc
      _ ≤ U*N^(1/8:ℝ)*‖F.bsdInvariants.lFunction (T d) 1‖ := hinc E _
      _ ≤ U*N^(1/8:ℝ)*(L*((4*K*N^power)*D^2)^(5/16:ℝ)) :=
        mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hq (by norm_num)) hL.le)) (by positivity)
      _ = _ := by
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast_mul hN.le, ← Real.rpow_natCast_mul hD.le]
        norm_num
        dsimp only [A]
        rw [Real.rpow_add hN]
        ring
  have hsub : rows ⊆ Ico (2^j) (2^(j+1)) := fun d hd => mem_Ico.mpr (hr d hd).2.2
  have hcardNat : rows.card ≤ 2^j := by
    have hc := card_le_card hsub
    rw [Nat.card_Ico,pow_succ] at hc
    omega
  have hcard : (rows.card : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast hcardNat
  calc
    _ ≤ ∑ _d ∈ rows, A*N^(1/8 + (power:ℝ)*(5/16))*D^(5/8:ℝ) := sum_le_sum bound
    _ = (rows.card : ℝ)*(A*N^(1/8 + (power:ℝ)*(5/16))*D^(5/8:ℝ)) := by simp
    _ ≤ D*(A*N^(1/8 + (power:ℝ)*(5/16))*D^(5/8:ℝ)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by change _ = A*N^(1/8 + (power:ℝ)*(5/16))*D^(1+5/8:ℝ); rw [Real.rpow_add hD,Real.rpow_one]; ring

/-- Convexity at the central point gives absolute convergence for Re w > 13/8.
The majorant on each smaller closed half-plane is uniform in both characters. -/
theorem TateLevelFrickeForms.character_series_of_conductor_bound {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) (levels : F.AuxiliaryTwistConductorBound family)
    {ρ : ℝ} (hρ : 5/8 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : ι)
      (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (family i)))
      (weight : ℕ → ℂ), (∀ n, ‖weight n‖ ≤ 1) → ∀ w : ℂ, 1+ρ ≤ w.re →
      let a r := characterEllipticTerm F.bsdInvariants.dirichletInputs (family i)
        (characterTwistParameter ξ) weight r (1/2,w)
      Summable (fun r => ‖a r‖) ∧ ∑' r, ‖a r‖ ≤ B*(curveAlgorithmicConductor (family i):ℝ)^(3/4:ℝ) := by
  simpa only [show (1/8 + ((2:ℕ):ℝ)*(5/16)) = 3/4 by norm_num] using
    F.character_series_of_conductor_bound_pow family 2 levels hρ

local instance outerRightCharacterFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

set_option maxHeartbeats 1200000 in
/-- The wide right boundary for the actual continued vector, using only convexity
and the auxiliary conductor estimate from the proof of Proposition 3.5. -/
theorem TateLevelFrickeForms.character_outer_right_pow {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) (power : ℕ) (levels : F.AuxiliaryTwistConductorBound family power) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : ι)
      (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (family i))) (w : ℂ),
      7/4 ≤ w.re →
      ‖F.paperCharacterRegularization (family i) (1/2,w) ψ ξ / LocalFactors.polarFactor (1/2,w)‖ ≤
        B*(curveAlgorithmicConductor (family i):ℝ)^(1/8 + (power:ℝ)*(5/16)) := by
  obtain ⟨B,hB,h⟩ := F.character_series_of_conductor_bound_pow family power levels (ρ := 3/4) (by norm_num)
  refine ⟨B,hB,fun i ψ ξ w hw => ?_⟩
  let E := family i
  let H := F.paperCharacterRegularization E
  let weight (n : ℕ) := squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants E))
  have hweight (n : ℕ) : ‖weight n‖ ≤ 1 := (squareClassDirichletCharacter ψ).norm_le_one _
  have hH := (exists_curveCharacterContinuation_of_classData F.bsdFrickeForms finiteFieldHasseBound
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E (F.conductor_dvd_twice E)
    ((LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist).ellipticClassData
      (F := F) E)).choose_spec
  have hHdiff : Differentiable ℂ (fun z => H z ψ ξ) := differentiable_pi.mp (differentiable_pi.mp hH.1 ψ) ξ
  have hHright (s u : ℂ) (hs : 17 < s.re) (hu : 17 < u.re) :
      H (s,u) ψ ξ = LocalFactors.polarFactor (s,u)*curveCharacterRows E s u ψ ξ :=
    congrArg (fun v : CurveCharacterVector F.bsdInvariants E => v ψ ξ) (hH.2.2 s u hs hu)
  have he := character_right_continuation_eq_of_summable F E (σ := 13/8) ψ ξ (fun z => H z ψ ξ)
    hHdiff hHright
    (fun y hy => by
      obtain ⟨C,hC,h'⟩ := F.character_series_of_conductor_bound_pow family power levels (ρ := y-1) (by linarith only [hy])
      exact (h' i (squareClassDirichletCharacter ξ) weight hweight y (by change 1+(y-1) ≤ y; linarith)).1.of_norm)
    (w := w) ((by norm_num : (13/8:ℝ) < 7/4).trans_le hw)
  have hn : w ≠ 0 := by intro he; norm_num [he] at hw
  have ho : 1-w ≠ 0 := sub_ne_zero.mpr (fun he => by norm_num [← he] at hw)
  have hp : LocalFactors.polarFactor (1/2,w) ≠ 0 := by
    have hpoly : LocalFactors.polarFactor (1/2,w) = (w*(1-w))^2 := by
      unfold LocalFactors.polarFactor LocalFactors.polarCoordinate; dsimp; ring
    rw [hpoly]
    exact pow_ne_zero _ (mul_ne_zero hn ho)
  change ‖H (1/2,w) ψ ξ / _‖ ≤ _
  rw [he,mul_div_cancel_left₀ _ hp]
  obtain ⟨ha,hb⟩ := h i (squareClassDirichletCharacter ξ) weight hweight w (by linarith only [hw])
  exact (norm_tsum_le_tsum_norm ha).trans hb

set_option maxHeartbeats 1200000 in
/-- The wide right boundary for the actual continued vector, using only convexity
and the auxiliary conductor estimate from the proof of Proposition 3.5. -/
theorem TateLevelFrickeForms.character_outer_right {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) (levels : F.AuxiliaryTwistConductorBound family) :
    ∃ B : ℝ, 0 < B ∧ ∀ (i : ι)
      (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (family i))) (w : ℂ),
      7/4 ≤ w.re →
      ‖F.paperCharacterRegularization (family i) (1/2,w) ψ ξ / LocalFactors.polarFactor (1/2,w)‖ ≤
        B*(curveAlgorithmicConductor (family i):ℝ)^(3/4:ℝ) := by
  simpa only [show (1/8 + ((2:ℕ):ℝ)*(5/16)) = 3/4 by norm_num] using
    F.character_outer_right_pow family 2 levels

/-- On every Frey curve the level estimate follows from the actual algorithmic
conductors of the auxiliary twist and its coprime odd twist. -/
theorem TateLevelFrickeForms.frey_auxiliary_twist_conductor_bound (F : TateLevelFrickeForms) :
    F.AuxiliaryTwistConductorBound freyCurve := by
  refine ⟨(2:ℝ)^25, by positivity, fun t ξ d hd hc => ?_⟩
  let E := freyCurve t
  let κ := characterTwistParameter ξ
  let W := twistAt E κ
  have hκ : SquarefreeTwist κ := by
    have hs : Squarefree κ.natAbs := by
      rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
      exact squarefree_squarefreePart _
    exact ⟨Int.natAbs_ne_zero.mp hs.ne_zero, hs⟩
  have hdiv := (frey_chandee_conductor_comparison t hκ (characterTwistParameter_abs_dvd_two_conductor E ξ) hd hc).1
  have hq := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < (2:ℕ)^12)
    (Nat.mul_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero W)) (pow_pos (Nat.pos_of_ne_zero hd.ne_zero) 2))) hdiv
  have hQ : (curveAlgorithmicConductor W:ℝ) ≤ (2:ℝ)^13*(curveAlgorithmicConductor E:ℝ)^2 := by
    exact_mod_cast frey_characterTwist_conductor_bound F t ξ
  have ht : twistAt W (d:ℤ) = twistAt E (κ*(d:ℤ)) :=
    twistAt_twistAt_eq_product E hκ.1 (Int.natCast_ne_zero.mpr hd.ne_zero)
  rw [← ht]
  calc
    _ ≤ (2:ℝ)^12*((curveAlgorithmicConductor W:ℝ)*(d:ℝ)^2) := by exact_mod_cast hq
    _ ≤ (2:ℝ)^12*(((2:ℝ)^13*(curveAlgorithmicConductor E:ℝ)^2)*(d:ℝ)^2) := by gcongr
    _ = _ := by ring

end
end AbcLFunctions
