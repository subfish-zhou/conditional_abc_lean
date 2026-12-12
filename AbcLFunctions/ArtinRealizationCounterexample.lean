import AbcLFunctions.SmallAdjointTwistSupport
import AbcLFunctions.BadEulerReflectionBound

/-! The abstract local exponent identities do not specify the Tate-module action. -/

namespace AbcLFunctions
open Matrix
noncomputable section

private def signAction : ℤˣ →* Matrix (Fin 2) (Fin 2) ℚ :=
  (Int.castRingHom _).toMonoidHom.comp (Units.coeHom ℤ)

private theorem signAction_neg_one : signAction (-1) = -1 := by simp [signAction]

private theorem signAction_defect : inertiaDefect (binaryRepresentation signAction) ⊤ = 2 := by
  let V := Representation.invariants ((binaryRepresentation signAction).comp (⊤ : Subgroup ℤˣ).subtype)
  have hV : V = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    have h := (Representation.mem_invariants _ x).mp hx ⟨-1,Subgroup.mem_top _⟩
    change signAction (-1) *ᵥ x = x at h
    rw [signAction_neg_one,neg_mulVec,one_mulVec] at h
    apply (Submodule.mem_bot ℚ).mpr
    funext i
    have h' := congrFun h i
    change -(x i) = x i at h'
    change x i = 0
    linarith
  change Module.finrank ℚ (Fin 2 → ℚ) - Module.finrank ℚ V = 2
  rw [hV, finrank_bot, Nat.sub_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

private theorem signAction_adjoint_defect :
    inertiaDefect (binarySymmetricSquareRepresentation signAction) ⊤ = 0 := by
  let V := Representation.invariants ((binarySymmetricSquareRepresentation signAction).comp (⊤ : Subgroup ℤˣ).subtype)
  have hV : V = ⊤ := by
    apply top_unique
    intro x _
    apply (Representation.mem_invariants _ x).mpr
    intro g
    change binarySymmetricSquare (signAction (g:ℤˣ)) *ᵥ x = x
    have hsign : signAction (g:ℤˣ) = 1 ∨ signAction (g:ℤˣ) = -1 := by
      rcases Int.units_eq_one_or (g:ℤˣ) with h | h
      · exact Or.inl (h ▸ map_one _)
      · exact Or.inr (h ▸ signAction_neg_one)
    rw [(binarySymmetricSquare_eq_one_iff _).mpr hsign,one_mulVec]
  change Module.finrank ℚ (Fin 3 → ℚ) - Module.finrank ℚ V = 0
  rw [hV,finrank_top,Nat.sub_self]

private def signLayer (n : ℕ) : AdjointLocalArtinAction where
  coefficients := ℚ
  coefficientField := inferInstance
  group := ℤˣ
  groupInstance := inferInstance
  index := Unit
  action := signAction
  layers := {()}
  ramification := fun _ => ⊤
  weight := fun _ => (n:ℝ)/2
  weight_nonneg := fun _ _ => by positivity

private theorem signLayer_elliptic (n : ℕ) : (signLayer n).ellipticExponent = n := by
  simp only [AdjointLocalArtinAction.ellipticExponent, weightedArtinDefect, signLayer, Finset.sum_singleton]
  change (n:ℝ)/2 * (inertiaDefect (binaryRepresentation signAction) ⊤ : ℝ) = _
  rw [signAction_defect]
  norm_num

private theorem signLayer_adjoint (n : ℕ) : (signLayer n).adjointExponent = 0 := by
  simp only [AdjointLocalArtinAction.adjointExponent, weightedArtinDefect, signLayer, Finset.sum_singleton]
  change (n:ℝ)/2 * (inertiaDefect (binarySymmetricSquareRepresentation signAction) ⊤ : ℝ) = _
  rw [signAction_adjoint_defect, Nat.cast_zero, mul_zero]

/-- Every curve admits data with abstract adjoint Artin conductor one.
They use the scalar sign action with an exponent-dependent layer weight. -/
theorem exists_artin_data_conductor_one (E : RationalCurve) :
    ∃ A : CurveArtinConductors E, A.conductor = 1 := by
  let A : CurveArtinConductors E := {
    localAction := fun p => signLayer ((curveAlgorithmicConductor E).factorization p)
    elliptic_eq := fun p => (signLayer_elliptic _).symm
    adjoint_integral := fun p => ⟨0, by simpa only [Nat.cast_zero] using (signLayer_adjoint _).symm⟩ }
  refine ⟨A,?_⟩
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  have h := hp.factorization_pos_of_dvd A.conductor_ne_zero hd
  rw [A.conductor_factorization] at h
  change 0 < A.exponent p at h
  have he := A.exponent_eq ⟨p,hp⟩
  change ((A.exponent p):ℝ) = (signLayer _).adjointExponent at he
  rw [signLayer_adjoint] at he
  exact (Nat.ne_of_gt h) (by exact_mod_cast he)

/-- For the Frey triple 1+148=149, the abstract adjoint exponent can
vanish at 149 while the actual twist by 149 still has bad reduction. -/
theorem exists_bad_prime_twist_with_abstract_adjoint_zero :
    ∃ (E : RationalCurve) (A : CurveArtinConductors E) (v : RationalEulerPlace),
      rationalPlacePrime v = 149 ∧ A.conductor = 1 ∧
      rationalPlacePrime v ∣ curveAlgorithmicConductor E ∧
      (A.localAction ⟨rationalPlacePrime v, rationalPlacePrime_prime v⟩).adjointExponent = 0 ∧
      ¬ rationalPlaceGoodAt (twistAt E 149) v := by
  let t : AbcTriple := ⟨1,148,149,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hp : Nat.Prime 149 := by decide
  obtain ⟨A,hA⟩ := exists_artin_data_conductor_one (freyCurve t)
  obtain ⟨v,hv⟩ := rationalPlacePrime_cover 149 hp
  have hb : 149 ∣ curveAlgorithmicConductor (freyCurve t) := by
    apply (hp.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero _)).mpr
    rw [freyCurve_algorithmicConductor_factorization_odd t hp (by decide)]
    decide
  refine ⟨freyCurve t,A,v,hv,hA,hv ▸ hb,?_,?_⟩
  · exact A.adjointExponent_zero_above_cutoff (by rw [hA]; decide) _ (by change 142 < rationalPlacePrime v; omega)
  · apply frey_bad_place_of_squarefree_twist t (d := 149) ⟨by decide, hp.squarefree⟩ v (by omega) (hv ▸ hb)

end
end AbcLFunctions
