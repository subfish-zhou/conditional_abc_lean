import AbcLFunctions.FrickeConductorBound
import AbcLFunctions.CharacterOuterRight
import AbcLFunctions.CharacterOuterEntries
import AbcLFunctions.FreyCentralBAB
import AbcLFunctions.GeneralReflectionConductor
import AbcLFunctions.FreySectorScalarRows
import AbcLFunctions.ReflectionClassCount
import AbcLFunctions.RankinSectorStrip

namespace AbcLFunctions
open DirichletSide RankinSelberg
noncomputable section

/-- At Frey curves and their squarefree auxiliary twists, Tate's algorithm
supplies all the local conductor bounds used in the wide-strip argument. -/
theorem frey_auxiliary_ogg_bounds (t : AbcTriple) : AuxiliaryTwistOggBounds (freyCurve t) := by
  intro κ hκ _ p hp _
  by_cases h₂ : p = 2
  · subst p
    rw [ite_eq_left rfl, curveAlgorithmicConductor_factorization _ Nat.prime_two]
    exact freyTwist_ogg_at_two_le_eight t hκ.1 hκ.2
  rw [ite_eq_right h₂,freyTwist_algorithmicConductor_factorization_odd_general t hκ.1 hκ.2 hp h₂]
  have hv := (Nat.squarefree_iff_factorization_le_one (Int.natAbs_ne_zero.mpr hκ.1)).mp hκ.2 p
  by_cases hpd : p ∣ κ.natAbs
  · simp only [hpd,not_true_eq_false,and_false,ite_false,zero_add]
    split_ifs <;> omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    split_ifs <;> omega

local instance wideStripCharacterFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

/-- The two wide outer boundaries in the proof of Proposition 3.5. Convexity
controls the right boundary, with three applications of the actual reflection
matrices giving the left one. -/
theorem TateLevelFrickeForms.scalar_wide_outer_seven {ι : Type*}
    (F : TateLevelFrickeForms) (family : ι → RationalCurve) :
    ∃ C : ℝ, 0 < C ∧ ∀ i (w : ℂ), w.re = -(3/4) ∨ w.re = 7/4 →
      ‖F.paperDoubleDirichlet.Z (family i) (1/2) w‖ ≤
        C * (curveAlgorithmicConductor (family i):ℝ)^10 * (1+|w.im|)^7 := by
  let δ : ℝ := 1/8
  have hδ : 0 < δ := by norm_num [δ]
  have levels : F.AuxiliaryTwistConductorBound family 2 := by
    refine ⟨64,by norm_num,fun i ξ d hd hc => ?_⟩
    exact_mod_cast general_character_twist_conductor_le_quadratic F (family i) ξ d hd hc
  obtain ⟨R,hR,hr⟩ := F.character_outer_right_pow family 2 levels
  obtain ⟨J,hJ,hj⟩ := curveResidueClasses_card_subpower hδ
  let a : ℕ := 2
  obtain ⟨A,hA,ha⟩ := paper_jacobi_outer_entry_uniform_height F δ hδ
  let a₀ : ℕ := 2
  obtain ⟨A₀,hA₀,ha₀⟩ := paper_principal_jacobi_outer_entry_uniform_height F δ hδ
  let L : ℝ := 64
  let b : ℕ := 3
  obtain ⟨B,hB,hb⟩ := paper_elliptic_outer_entry_uniform_pow_height F 2 L (by dsimp [L]; positivity) δ hδ
  let C := J^3*A₀*A*B*R
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨max C R,hC.trans_le (le_max_left ..),fun i w hw => ?_⟩
  let E := family i
  let N := (curveAlgorithmicConductor E:ℝ)
  let T := 1+|w.im|
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hN := zero_lt_one.trans_le hN₁
  have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have hten (e : ℝ) (he : e ≤ 10) : N^e ≤ N^(10:ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by exact_mod_cast he)
  have hp : LocalFactors.polarFactor (1/2,w) ≠ 0 := by
    rw [central_polarFactor]
    have h₀ : w ≠ 0 := fun e => by norm_num [e] at hw
    have h₁ : w ≠ 1 := fun e => by norm_num [e] at hw
    exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
  apply F.paper_Z_norm_le_of_sign_rows E _ _ hp
  intro sign
  let ξ := ellipticSignCharacter (I := F.bsdInvariants) E sign
  rcases hw with hw | hw
  · let G := CurveResidueClasses F.bsdInvariants E
    let V : CurveCharacterVector F.bsdInvariants E := fun ψ η =>
      F.paperCharacterRegularization E (1/2,1-w) ψ η / LocalFactors.polarFactor (1/2,1-w)
    let D : ProjectionChar G → G → ℂ := fun ψ c =>
      jacobiReflectionEntry (2*F.bsdInvariants.conductor E).primeFactors ψ c w
    let M := (F.paperReflectionClasses E).entry w
    have hV (ψ η) : ‖V ψ η‖ ≤ R*N^(1/8 + (2:ℝ)*(5/16)) := hr i ψ η (1-w) (by rw [Complex.sub_re,hw]; norm_num)
    have hD (ψ c) : ‖D ψ c‖ ≤ A*T^a*N^(2+δ) := ha E ψ c w hw
    have hD₀ (c) : ‖D 0 c‖ ≤ A₀*T^a₀*N^(3/4+δ) := ha₀ E c w hw
    have hM (ψ c) : ‖M ψ c‖ ≤ B*T^b*N^((2:ℝ)*(5/4)+(3/2+δ)) := by
      apply hb E ψ c w _ hw
      dsimp only [L]
      exact_mod_cast general_reflection_level_le_quadratic F E ψ c
    have hG : (Fintype.card G:ℝ) ≤ J*N^δ := hj F.bsdInvariants E
    have he := congrArg (fun v : CurveCharacterVector F.bsdInvariants E => v 0 ξ)
      (F.paper_normalized_central_bab E w (by linarith))
    apply (congrArg norm he).le.trans
    have hm := wReflectionMatrix_row_bound D _ 0 ξ hD₀
      (sReflectionMatrix_entry_bound M _ hM (wReflectionMatrix_entry_bound D V hD hV) 0)
    apply hm.trans
    calc
      _ ≤ ((J*N^δ)*(A₀*T^a₀*N^(3/4+δ)))*(((J*N^δ)*(B*T^b*N^((2:ℝ)*(5/4)+(3/2+δ))))*
          (((J*N^δ)*(A*T^a*N^(2+δ)))*(R*N^(1/8+(2:ℝ)*(5/16))))) := by gcongr
      _ = C*N^((δ+(3/4+δ))+(δ+((2:ℝ)*(5/4)+(3/2+δ)))+(δ+(2+δ))+(1/8+2*(5/16)))*T^(a₀+b+a) := by
        simp only [Real.rpow_add hN, pow_add,C]
        ring
      _ ≤ max C R*N^10*T^(a₀+b+a) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (le_max_left ..) (hten _ (by norm_num [δ])) (by positivity)
          (hC.trans_le (le_max_left ..)).le
  · have hv := hr i 0 ξ w hw.ge
    exact hv.trans ((mul_le_mul (le_max_right ..) (hten _ (by norm_num)) (by positivity)
      (hR.trans_le (le_max_right ..)).le).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ hT)))

theorem TateLevelFrickeForms.scalar_wide_outer {ι : Type*}
    (F : TateLevelFrickeForms) (family : ι → RationalCurve) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ i (w : ℂ), w.re = -(3/4) ∨ w.re = 7/4 →
      ‖F.paperDoubleDirichlet.Z (family i) (1/2) w‖ ≤
        C * (curveAlgorithmicConductor (family i):ℝ)^10 * (1+|w.im|)^k := by
  obtain ⟨C,hC,h⟩ := F.scalar_wide_outer_seven family
  exact ⟨C,hC,7,h⟩

/-- The two wide outer boundaries in the proof of Proposition 3.5. Convexity
controls the right boundary, with three applications of the actual reflection
matrices giving the left one. -/
theorem TateLevelFrickeForms.scalar_wide_outer_of_local_bounds {ι : Type*}
    (F : TateLevelFrickeForms) (family : ι → RationalCurve) (_localBounds : ∀ i, AuxiliaryTwistOggBounds (family i)) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ i (w : ℂ), w.re = -(3/4) ∨ w.re = 7/4 →
      ‖F.paperDoubleDirichlet.Z (family i) (1/2) w‖ ≤
        C * (curveAlgorithmicConductor (family i):ℝ)^10 * (1+|w.im|)^k := F.scalar_wide_outer family

/-- Proposition 3.5 for any family of rational elliptic curves, with the two
continued functions constructed from the conductor-level modular attachment. -/
theorem TateLevelFrickeForms.rankin_equivalence_with_loss {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) {θ : ℝ} (hθ : 0 ≤ θ) :
    let D := F.paperDoubleDirichlet
    let N := fun i => (curveAlgorithmicConductor (family i):ℝ)
    LineBound N (fun i z => D.Z (family i) (1/2) (1/2+z)) θ ↔
      LineBound N (fun i z => actualRankinContinuation D (family i) (1/2+z)) θ :=
  sector_rankin_equivalence_with_loss F.paperSectors F.conductor_dvd_twice family hθ
    (F.scalar_wide_outer family)

/-- Proposition 3.5 at exponent zero. -/
theorem TateLevelFrickeForms.proposition3_5 {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) :
    let D := F.paperDoubleDirichlet
    let N := fun i => (curveAlgorithmicConductor (family i):ℝ)
    LineBound N (fun i z => D.Z (family i) (1/2) (1/2+z)) 0 ↔
      LineBound N (fun i z => actualRankinContinuation D (family i) (1/2+z)) 0 :=
  F.rankin_equivalence_with_loss family le_rfl

/-- The two hypotheses in the paper, with their exact quantifiers over curves and height. -/
theorem TateLevelFrickeForms.hypothesis12_iff_hypothesis34 (F : TateLevelFrickeForms) :
    Hypothesis12 F.paperDoubleDirichlet ↔ Hypothesis34 F.paperDoubleDirichlet :=
  (lineBound_double_iff _).symm.trans ((F.proposition3_5 id).trans (lineBound_rankin_iff _))

/-- The equivalence in every family satisfying the local conductor bounds at
the omitted places. All the uniform analytic estimates follow from convexity. -/
theorem TateLevelFrickeForms.proposition3_5_of_local_bounds {ι : Type*} (F : TateLevelFrickeForms)
    (family : ι → RationalCurve) (h : ∀ i, AuxiliaryTwistOggBounds (family i)) :
    let D := F.paperDoubleDirichlet
    let N := fun i => (curveAlgorithmicConductor (family i):ℝ)
    LineBound N (fun i z => D.Z (family i) (1/2) (1/2+z)) 0 ↔
      LineBound N (fun i z => actualRankinContinuation D (family i) (1/2+z)) 0 :=
  sector_proposition3_5_of_polynomial_outer_bound F.paperSectors F.conductor_dvd_twice family
    (F.scalar_wide_outer_of_local_bounds family h)

/-- In the Frey family all local conductor bounds are supplied by Tate's algorithm. -/
theorem TateLevelFrickeForms.frey_proposition3_5 {ι : Type*} (F : TateLevelFrickeForms) (family : ι → AbcTriple) :
    let E := fun i => freyCurve (family i)
    let D := F.paperDoubleDirichlet
    let N := fun i => (curveAlgorithmicConductor (E i):ℝ)
    LineBound N (fun i z => D.Z (E i) (1/2) (1/2+z)) 0 ↔
      LineBound N (fun i z => actualRankinContinuation D (E i) (1/2+z)) 0 :=
  F.proposition3_5_of_local_bounds _ (fun i => frey_auxiliary_ogg_bounds (family i))

end
end AbcLFunctions
