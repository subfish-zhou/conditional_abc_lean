import AbcLFunctions.FreyCharacterRamification
import AbcLFunctions.AuxiliaryRootNumber
import AbcLFunctions.ReflectionClassLocalSquares

namespace AbcLFunctions

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum DirichletSide

/-- An additive place, detected by its Ogg exponent, has trivial Euler polynomial. -/
theorem rationalPlacePolynomial_eq_one_of_two_le_ogg (E : RationalCurve) (v : RationalEulerPlace)
    (h : 2 ≤ curveOggExponent E (rationalPlacePrime v) (rationalPlacePrime_prime v)) :
    rationalPlacePolynomial E v = 1 := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let _ : Algebra ℚ K := instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
  let _ : E.val.IsElliptic := E.property
  let _ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero ((rationalPlace_residue_card v).symm ▸
      (rationalPlacePrime_prime v).ne_zero)
  let W := E.val.baseChange K
  have ho : 2 ≤ W.algorithmicOggExponent R := (rationalPlace_algorithmicOggExponent_eq E v).symm ▸ h
  have ha := (two_le_algorithmicOggExponent_iff (R := R) W).mp ho
  have hg : ¬ (W.minimal R).HasGoodReduction R := fun g => ha.badReduction.ne g.goodReduction
  have hm : ¬ (W.minimal R).HasMultiplicativeReduction R :=
    fun m => ha.additiveReduction.ne m.multiplicativeReduction
  have hsm : ¬ (W.minimal R).HasSplitMultiplicativeReduction R :=
    fun m => hm m.toHasMultiplicativeReduction
  change W.localPolynomial R = 1
  unfold localPolynomial
  rw [ite_eq_right hg, ite_eq_right hsm, ite_eq_right hm]

/-- The omitted Euler factor at an odd prime ramified in the auxiliary character remains
trivial after every admissible twist, independently of the class of the twisting unit. -/
theorem frey_character_ramified_euler_eq_one {I : CurveInvariants} (t : AbcTriple)
    (ξ : DirichletCharacter ℂ (residueClassModulus I (freyCurve t))) {d : ℤ}
    (hd : TwistAdmissible (I.conductor (freyCurve t)) d)
    (v : RationalEulerPlace) (ho : rationalPlacePrime v ≠ 2) (hr : rationalPlacePrime v ∣ ξ.conductor) :
    rationalPlacePolynomial (twistAt (twistAt (freyCurve t) (characterTwistParameter ξ)) d) v = 1 := by
  let κ := characterTwistParameter ξ
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
    exact squarefree_squarefreePart _
  have hκ := Int.natAbs_ne_zero.mp hs.ne_zero
  have hc := (hd.2.2.coprime_dvd_right (characterTwistParameter_abs_dvd_two_conductor (freyCurve t) ξ)).symm
  have hprod : Squarefree (κ * d).natAbs := by
    rw [Int.natAbs_mul, Nat.squarefree_mul hc]
    exact ⟨hs, hd.2.1⟩
  have hp := rationalPlacePrime_prime v
  have hdvd : rationalPlacePrime v ∣ κ.natAbs := by
    rw [hp.dvd_iff_one_le_factorization hs.ne_zero,
      show κ.natAbs.factorization _ = _ from characterTwistParameter_odd_factorization (freyCurve t) ξ hp ho]
    exact hp.factorization_pos_of_dvd ξ.conductor_ne_zero hr
  rw [twistAt_twistAt_eq_product _ hκ hd.1]
  apply rationalPlacePolynomial_eq_one_of_two_le_ogg
  rw [freyTwist_ogg_at_ramified_odd t (mul_ne_zero hκ hd.1) hprod hp ho
    (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hdvd) d)]

/-- Assemble the omitted local polynomials for the two actual class representatives.
The two curves have identical polynomials away from the ramification place by
local isomorphism; at the ramification place both polynomials are one. -/
theorem frey_character_omitted_eq_of_square_ratios {I : CurveInvariants} (t : AbcTriple)
    (ξ : DirichletCharacter ℂ (residueClassModulus I (freyCurve t)))
    {p : ℕ} (ho : p ≠ 2) (hr : p ∣ ξ.conductor) (A B : CurveResidueClasses I (freyCurve t))
    (hsq : ∀ v ∈ rationalOmittedPlaces (2 * I.conductor (freyCurve t)), rationalPlacePrime v ≠ p →
      IsSquare (((sectorRepresentative (freyCurve t) (true,A)).val.1 : v.adicCompletion ℚ) /
        ((sectorRepresentative (freyCurve t) (true,B)).val.1 : v.adicCompletion ℚ))) :
    rationalOmittedPolynomialProduct (twistAt (freyCurve t) (characterAuxiliaryTwistRepresentative
      (freyCurve t) ξ A)) (2 * I.conductor (freyCurve t)) =
    rationalOmittedPolynomialProduct (twistAt (freyCurve t) (characterAuxiliaryTwistRepresentative
      (freyCurve t) ξ B)) (2 * I.conductor (freyCurve t)) := by
  let E := freyCurve t
  let κ := characterTwistParameter ξ
  have hκ : κ ≠ 0 := by
    apply Int.natAbs_ne_zero.mp
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
    exact (squarefree_squarefreePart _).ne_zero
  let W := twistAt E κ
  let i := sectorRepresentative E (true,A)
  let j := sectorRepresentative E (true,B)
  change rationalOmittedPolynomialProduct (twistAt E (κ*i.val.1)) _ =
    rationalOmittedPolynomialProduct (twistAt E (κ*j.val.1)) _
  rw [← twistAt_twistAt_eq_product E hκ i.property.1.1,
    ← twistAt_twistAt_eq_product E hκ j.property.1.1]
  funext s
  unfold rationalOmittedPolynomialProduct
  apply Finset.prod_congr rfl
  intro v hv
  have he : rationalPlacePolynomial (twistAt W i.val.1) v =
      rationalPlacePolynomial (twistAt W j.val.1) v := by
    by_cases heq : rationalPlacePrime v = p
    · have hv₂ := heq ▸ ho
      have hvr : rationalPlacePrime v ∣ ξ.conductor := heq ▸ hr
      exact (frey_character_ramified_euler_eq_one t ξ i.property.1 v hv₂ hvr).trans
        (frey_character_ramified_euler_eq_one t ξ j.property.1 v hv₂ hvr).symm
    · exact rationalPlacePolynomial_twistAt_eq_of_ratio_isSquare W i.property.1.1
        j.property.1.1 v (hsq v hv heq)
  rw [show rationalPlacePolynomial (twistAt (twistAt E κ) i.val.1) v = _ from he]

/-- The entire omitted Euler product in the ramified row is invariant under variation
of the component at the odd ramification prime. -/
theorem frey_character_omitted_eq_of_primeComponent {I : CurveInvariants} (t : AbcTriple)
    (ξ : DirichletCharacter ℂ (residueClassModulus I (freyCurve t))) {p : ℕ}
    (hp : p.Prime) (ho : p ≠ 2) (hr : p ∣ ξ.conductor)
    {h : CurveResidueClasses I (freyCurve t)} (hh : h ∈ primeComponentClasses _ p)
    (C : CurveResidueClasses I (freyCurve t)) :
    rationalOmittedPolynomialProduct (twistAt (freyCurve t) (characterAuxiliaryTwistRepresentative
      (freyCurve t) ξ (h*C))) (2 * I.conductor (freyCurve t)) =
    rationalOmittedPolynomialProduct (twistAt (freyCurve t) (characterAuxiliaryTwistRepresentative
      (freyCurve t) ξ C)) (2 * I.conductor (freyCurve t)) :=
  frey_character_omitted_eq_of_square_ratios t ξ ho hr (h*C) C
    (representative_ratio_isSquare_of_primeComponent (freyCurve t) hp ho hh C)

end AbcLFunctions
