import CanonicalReductionBridge
import TauCeti.AlgebraicGeometry.EllipticCurve.Tamagawa.Product
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion

/-! The completed point-group Tamagawa factors used by the Frey arithmetic argument. -/

namespace AbcLFunctions

open IsDedekindDomain WeierstrassCurve
open scoped BigOperators WithZero

section EquivalentValuations

variable {F Γ Γ' : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ']

-- The valuation-comparison proofs are adapted from TauCeti 03c4c88, respectively from
-- `Affine/Point/NonsingularReduction.lean` and `Tamagawa/Local.lean` (Apache-2.0).
private theorem nonsingularReduction_eq_of_isEquiv [DecidableEq F] (W : WeierstrassCurve F)
    (v : Valuation F Γ) (v' : Valuation F Γ')
    [IsIntegral v.valuationSubring W] [IsIntegral v'.valuationSubring W] (h : v.IsEquiv v') :
    W.toAffine.nonsingularReduction v = W.toAffine.nonsingularReduction v' := by
  have hA := (Valuation.isEquiv_iff_valuationSubring v v').1 h
  ext P
  rcases P with _ | ⟨x, y, hP⟩
  · simp only [← Affine.Point.zero_def, zero_mem]
  by_cases hx : v x ≤ 1
  · rw [Affine.some_mem_nonsingularReduction_iff v hP hx,
      Affine.some_mem_nonsingularReduction_iff v' hP (h.le_one_iff_le_one.1 hx)]
    have key (A B : ValuationSubring F) (hAB : A = B) [IsIntegral A W] [IsIntegral B W]
        (hxA : x ∈ A) (hyA : y ∈ A) (hxB : x ∈ B) (hyB : y ∈ B) :
        ((integralModel A W).map (IsLocalRing.residue A)).toAffine.Nonsingular
          (IsLocalRing.residue A ⟨x, hxA⟩) (IsLocalRing.residue A ⟨y, hyA⟩) ↔
        ((integralModel B W).map (IsLocalRing.residue B)).toAffine.Nonsingular
          (IsLocalRing.residue B ⟨x, hxB⟩) (IsLocalRing.residue B ⟨y, hyB⟩) := by
      subst B
      rfl
    exact key _ _ hA _ _ _ _
  · rw [not_le] at hx
    exact iff_of_true (Affine.mem_nonsingularReduction_of_one_lt v (by rwa [Affine.Point.xCoord_some]))
      (Affine.mem_nonsingularReduction_of_one_lt v'
        (by rw [Affine.Point.xCoord_some]; exact not_le.1 fun h' ↦ hx.not_ge (h.le_one_iff_le_one.2 h')))

private theorem tamagawaNumber_eq_of_isEquiv (E : WeierstrassCurve F)
    (v : Valuation F Γ) (v' : Valuation F Γ')
    [IsDiscreteValuationRing v.valuationSubring] [IsDiscreteValuationRing v'.valuationSubring]
    (h : v.IsEquiv v') : E.tamagawaNumber v = E.tamagawaNumber v' := by
  classical
  have hmin : E.minimal v.valuationSubring = E.minimal v'.valuationSubring := by
    suffices ∀ (A B : ValuationSubring F) [IsDiscreteValuationRing A] [IsDiscreteValuationRing B],
        A = B → E.minimal A = E.minimal B from
      this _ _ ((Valuation.isEquiv_iff_valuationSubring v v').1 h)
    rintro A B _ _ rfl
    rfl
  let _ : IsIntegral v'.valuationSubring (E.minimal v.valuationSubring) := hmin ▸ inferInstance
  have hidx (W₁ W₂ : WeierstrassCurve F) [IsIntegral v'.valuationSubring W₁]
      [IsIntegral v'.valuationSubring W₂] (hW : W₁ = W₂) :
      (W₁.toAffine.nonsingularReduction v').index = (W₂.toAffine.nonsingularReduction v').index := by
    subst W₂
    rfl
  rw [tamagawaNumber_def, tamagawaNumber_def, nonsingularReduction_eq_of_isEquiv _ _ _ h]
  exact hidx _ _ hmin

end EquivalentValuations

local notation "K(" v ")" => HeightOneSpectrum.adicCompletion ℚ v
local notation "O(" v ")" => HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "val(" v ")" => (Valued.v : Valuation K(v) ℤᵐ⁰)
local notation "curveAt(" E "," v ")" =>
  (@WeierstrassCurve.baseChange ℚ _ (Subtype.val E) K(v) _
    (HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v))

/-- The Tamagawa number over the completion at a finite prime, the index of the subgroup of
points with nonsingular reduction on a minimal equation. -/
noncomputable def rationalPlaceTamagawaNumber (E : RationalCurve) (v : RationalEulerPlace) : ℕ :=
  (curveAt(E,v)).tamagawaNumber val(v)

theorem rationalPlaceTamagawaNumber_eq_tamagawaNumberAt (E : RationalCurve)
    (v : RationalEulerPlace) : rationalPlaceTamagawaNumber E v = E.val.tamagawaNumberAt v := by
  rw [rationalPlaceTamagawaNumber, tamagawaNumberAt_def]
  exact tamagawaNumber_eq_of_isEquiv _ _ _ (ValuativeRel.isEquiv _ _)

private theorem rationalPlaceTamagawaNumber_at_terminal (E : RationalCurve) (v : RationalEulerPlace) :
    letI : E.val.IsElliptic := E.property
    ∃ (V : WeierstrassCurve O(v)) (π : O(v)), Irreducible π ∧
      V.IsTateTerminal π ((curveAt(E,v)).reductionSymbol O(v)) ∧
      rationalPlaceTamagawaNumber E v =
        V.tateLocalIndex π ((curveAt(E,v)).reductionSymbol O(v)) := by
  classical
  let R := O(v)
  let K := K(v)
  let _ : E.val.IsElliptic := E.property
  let _ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero ((rationalPlace_residue_card v).symm ▸
      (rationalPlacePrime_prime v).ne_zero)
  let _ : HenselianLocalRing R := inferInstanceAs (HenselianLocalRing O(v))
  let _ : HenselianLocalRing val(v).valuationSubring := inferInstanceAs (HenselianLocalRing R)
  let _ : Finite (IsLocalRing.ResidueField val(v).valuationSubring) :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField R))
  let _ : FaithfulSMul R K := (faithfulSMul_iff_algebraMap_injective R K).mpr Subtype.val_injective
  let hFaithful : FaithfulSMul val(v).valuationSubring K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  let W := curveAt(E,v)
  obtain ⟨V, D, π, hmin, hD, hπ, hV⟩ := W.exists_isTateTerminal_reductionSymbol R
  let _ : IsMinimal val(v).valuationSubring (V.baseChange K) := hmin
  let hIntegral : IsIntegral val(v).valuationSubring (V.baseChange K) := ⟨V, rfl⟩
  let _ : (V.baseChange K).IsElliptic := hD ▸ inferInstanceAs ((D • W).IsElliptic)
  have hmodel : integralModel val(v).valuationSubring (V.baseChange K) = V :=
    @integralModel_baseChange_self val(v).valuationSubring _ K _ _ hFaithful V hIntegral
  have hterm : (integralModel val(v).valuationSubring (V.baseChange K)).IsTateTerminal π
      (W.reductionSymbol R) := by rwa [hmodel]
  refine ⟨V, π, hπ, hV, ?_⟩
  change W.tamagawaNumber val(v) = _
  rw [← tamagawaNumber_smul W val(v) D, hD]
  rw [tamagawaNumber_eq_tateLocalIndex _ val(v) hπ.maximalIdeal_eq hterm, hmodel]
  rfl

theorem rationalPlaceTamagawaNumber_eq_one_of_not_dvd (E : RationalCurve) (v : RationalEulerPlace)
    (hp : ¬ rationalPlacePrime v ∣ leastIntegralDiscriminant E) :
    rationalPlaceTamagawaNumber E v = 1 := by
  let _ : E.val.IsElliptic := E.property
  obtain ⟨V, π, -, -, h⟩ := rationalPlaceTamagawaNumber_at_terminal E v
  have hgood := (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mpr
    (fun hN => hp (hN.trans (curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E)))
  rw [rationalPlaceGoodAt] at hgood
  rw [h, (reductionSymbol_eq_I_zero_iff (curveAt(E,v))).mpr hgood, tateLocalIndex_I_zero]

theorem rationalPlaceTamagawaNumber_le_discriminant_factorization (E : RationalCurve)
    (v : RationalEulerPlace) (hp : rationalPlacePrime v ∣ leastIntegralDiscriminant E) :
    rationalPlaceTamagawaNumber E v ≤
      (leastIntegralDiscriminant E).factorization (rationalPlacePrime v) := by
  let _ : E.val.IsElliptic := E.property
  let W := curveAt(E,v)
  let R := O(v)
  obtain ⟨V, π, hπ, hterm, h⟩ := rationalPlaceTamagawaNumber_at_terminal E v
  by_cases hgood : rationalPlaceGoodAt E v
  · unfold rationalPlaceGoodAt at hgood
    rw [h, (reductionSymbol_eq_I_zero_iff (curveAt(E,v))).mpr hgood, tateLocalIndex_I_zero]
    exact (rationalPlacePrime_prime v).factorization_pos_of_dvd
      (leastIntegralDiscriminant_pos E).ne' hp
  · unfold rationalPlaceGoodAt at hgood
    have he : 0 < W.algorithmicOggExponent R :=
      Nat.pos_of_ne_zero (fun hz => hgood ((algorithmicOggExponent_eq_zero_iff W).mp hz))
    have he' := natCast_algorithmicOggExponent (R := R) W
    unfold TauCeti.ReductionSymbol.algorithmicOggExponent at he'
    have hc : (W.reductionSymbol R).componentCount ≤ W.localMinimalDiscriminantValuation R := by
      omega
    rw [h]
    exact (hterm.tateLocalIndex_le_componentCount hπ.prime).trans
      (hc.trans (rationalPlace_localMinimalDiscriminantValuation_le E v))

/-- Tamagawa numbers at the rational primes. -/
noncomputable def rationalTamagawaNumber (E : RationalCurve) (p : ℕ) : ℕ :=
  if hp : p.Prime then rationalPlaceTamagawaNumber E
    ((Rat.HeightOneSpectrum.primesEquiv (R := NumberField.RingOfIntegers ℚ)).symm ⟨p, hp⟩)
  else 1

private theorem rationalTamagawaNumber_eq (E : RationalCurve) (v : RationalEulerPlace) :
    rationalTamagawaNumber E (rationalPlacePrime v) = rationalPlaceTamagawaNumber E v := by
  rw [rationalTamagawaNumber, dite_eq_left (rationalPlacePrime_prime v)]
  exact congrArg (rationalPlaceTamagawaNumber E) ((Rat.HeightOneSpectrum.primesEquiv
    (R := NumberField.RingOfIntegers ℚ)).symm_apply_apply v)

/-- The product of the actual local Tamagawa numbers over the primes dividing the minimal
discriminant. The omitted primes contribute one. -/
noncomputable def rationalGeometricTamagawaProduct (E : RationalCurve) : ℕ :=
  ∏ p ∈ (leastIntegralDiscriminant E).primeFactors, rationalTamagawaNumber E p

theorem rationalTamagawaNumber_eq_one_of_not_mem_primeFactors (E : RationalCurve) {p : ℕ}
    (hp : p ∉ (leastIntegralDiscriminant E).primeFactors) : rationalTamagawaNumber E p = 1 := by
  by_cases hprime : p.Prime
  · obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hprime
    rw [rationalTamagawaNumber_eq]
    exact rationalPlaceTamagawaNumber_eq_one_of_not_dvd E v (fun hdiv =>
      hp (Nat.mem_primeFactors.mpr ⟨hprime, hdiv, (leastIntegralDiscriminant_pos E).ne'⟩))
  · rw [rationalTamagawaNumber, dite_eq_right hprime]

theorem rationalTamagawaNumber_le_discriminant_factorization (E : RationalCurve) {p : ℕ}
    (hp : p ∈ (leastIntegralDiscriminant E).primeFactors) :
    rationalTamagawaNumber E p ≤ (leastIntegralDiscriminant E).factorization p := by
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p (Nat.prime_of_mem_primeFactors hp)
  rw [rationalTamagawaNumber_eq]
  exact rationalPlaceTamagawaNumber_le_discriminant_factorization E v (Nat.dvd_of_mem_primeFactors hp)

/-- The rational-prime product used in BSD equals TauCeti's product over all finite places. -/
theorem rationalGeometricTamagawaProduct_eq (E : RationalCurve) :
    letI : E.val.IsElliptic := E.property
    rationalGeometricTamagawaProduct E = E.val.tamagawaProduct (R := NumberField.RingOfIntegers ℚ) := by
  classical
  let _ : E.val.IsElliptic := E.property
  let S := rationalOmittedPlaces (leastIntegralDiscriminant E)
  have hS (v : RationalEulerPlace) (hv : v ∉ S) : E.val.tamagawaNumberAt v = 1 := by
    rw [← rationalPlaceTamagawaNumber_eq_tamagawaNumberAt, ← rationalTamagawaNumber_eq]
    exact rationalTamagawaNumber_eq_one_of_not_mem_primeFactors E (mt mem_rationalOmittedPlaces.mpr hv)
  have himage : S.image rationalPlacePrime = (leastIntegralDiscriminant E).primeFactors := by
    ext p
    constructor
    · rintro hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact mem_rationalOmittedPlaces.mp hv
    · intro hp
      obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p (Nat.prime_of_mem_primeFactors hp)
      exact Finset.mem_image.mpr ⟨v, mem_rationalOmittedPlaces.mpr hp, rfl⟩
  rw [rationalGeometricTamagawaProduct, tamagawaProduct_eq_prod _ S hS, ← himage,
    Finset.prod_image rationalPlacePrime_injective.injOn]
  simp only [rationalTamagawaNumber_eq, rationalPlaceTamagawaNumber_eq_tamagawaNumberAt]

/-- Use the finite-place completed point-group product in the BSD formula. -/
noncomputable def CurveInvariants.withGeometricTamagawa (I : CurveInvariants) : CurveInvariants :=
  { I with tamagawaProduct := rationalGeometricTamagawaProduct }

/-- With the geometric Tamagawa product defined from local elliptic points, the only comparison
required to derive the section-four Frey estimates concerns the conductor. -/
theorem FreyEstimates.of_tateConductor_geometricTamagawa (I : CurveInvariants)
    (hConductor : ∀ (t : AbcTriple) (d : ℤ), SquarefreeTwist d →
      I.conductor (twistAt (freyCurve t) d) =
        curveAlgorithmicConductor (twistAt (freyCurve t) d)) :
    FreyEstimates I.withGeometricTamagawa := by
  let J : CurveInvariants := { I with tamagawaProduct := fun E =>
    ∏ p ∈ (leastIntegralDiscriminant E).primeFactors, curveTateLocalIndex E p }
  have hJ : FreyEstimates J := .of_tateComparisons hConductor (fun _ _ _ => rfl)
  refine ⟨hJ.conductor, hJ.twistConductor, fun t d _ => ?_⟩
  let E := twistAt (freyCurve t) d
  refine ⟨rationalTamagawaNumber E, rfl, fun p hp => ?_⟩
  change rationalTamagawaNumber E p ≤ 4 * (leastIntegralDiscriminant E).factorization p
  exact (rationalTamagawaNumber_le_discriminant_factorization E hp).trans (by omega)

end AbcLFunctions
