import AbcLFunctions.HasseSatake
import AbcLFunctions.LocalSquareClassEuler
import TauCeti.AlgebraicGeometry.EllipticCurve.LocalPolynomial

/-! Comparing the point count of an integral equation used in residual modularity
with the coefficients of the elliptic Euler product. -/

namespace AbcLFunctions

open WeierstrassCurve IsLocalRing IsDedekindDomain.HeightOneSpectrum

local instance (v : RationalEulerPlace) : Fact (rationalPlacePrime v).Prime :=
  ⟨rationalPlacePrime_prime v⟩

private theorem pointCount_map_equiv {F L : Type*} [Field F] [Field L]
    (W : WeierstrassCurve F) (e : F ≃+* L) :
    (W.map e.toRingHom).pointCount = W.pointCount := by
  rw [WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def]
  congr 1
  symm
  apply Nat.card_congr
  exact (e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun xy =>
    (W.toAffine.map_equation e.injective xy.1 xy.2).symm

/-- The coefficient at a prime is the projective equation count on the reduction
of any locally minimal integral model. This includes singular reductions. -/
theorem rationalLFunction_prime_of_minimal_integralModel (E : RationalCurve)
    (W : WeierstrassCurve ℤ) (C : VariableChange ℚ) (hC : C • E.val = W.baseChange ℚ)
    (v : RationalEulerPlace)
    (hmin : IsMinimal (v.adicCompletionIntegers ℚ)
      ((W.baseChange (v.adicCompletionIntegers ℚ)).baseChange (v.adicCompletion ℚ))) :
    E.val.LFunction (rationalPlacePrime v) = (rationalPlacePrime v : ℤ) + 1 -
      (W.map (Int.castRingHom (ZMod (rationalPlacePrime v)))).pointCount := by
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let V := E.val.baseChange K
  let W' := W.baseChange R
  let _ : E.val.IsElliptic := E.property
  let _ : Finite (ResidueField R) := Nat.finite_of_card_ne_zero
    ((rationalPlace_residue_card v).trans_ne (rationalPlacePrime_prime v).ne_zero)
  let _ : IsMinimal R (W'.baseChange K) := hmin
  have hbase : C.baseChange K • V = W'.baseChange K := by
    rw [show C.baseChange K • V = (C • E.val).baseChange K from baseChange_smul_baseChange .., hC]
    simp only [W', baseChange, map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  obtain ⟨D, hD⟩ := exists_smul_minimal_eq_of_smul_eq R _ hbase
  obtain ⟨D₀, hD₀⟩ := V.exists_smul_eq_minimal R
  let _ : (V.minimal R).IsElliptic := hD₀ ▸ inferInstanceAs ((D₀ • V).IsElliptic)
  obtain ⟨U, hU⟩ := exists_smul_reduction_eq_of_isMinimal_smul R D hD
  have hred : (W'.baseChange K).reduction R = W'.map (residue R) := by
    unfold reduction
    congr 1
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    exact baseChange_integralModel_eq R (W'.baseChange K)
  let e : ResidueField R ≃+* ZMod (rationalPlacePrime v) :=
    (ResidueField.mapEquiv (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField
  have hmap : ((W'.map (residue R)).map e.toRingHom) =
      W.map (Int.castRingHom (ZMod (rationalPlacePrime v))) := by
    simp only [W', baseChange, map_map]
    exact congrArg W.map (RingHom.ext_int _ _)
  have ht : E.val.LFunction (rationalPlacePrime v) = ((V.minimal R).reduction R).frobeniusTrace := by
    rw [rationalLFunction_prime]
    change -((V.localPolynomial R).coeff 1) = _
    by_cases hg : (V.minimal R).HasGoodReduction R
    · rw [localPolynomial_eq_of_hasGoodReduction R V hg]
      simp [Polynomial.coeff_one]
    · rw [localPolynomial_eq_of_not_hasGoodReduction R V hg]
      simp [Polynomial.coeff_one]
  rw [ht, ← variableChange_frobeniusTrace _ U, hU, hred, frobeniusTrace_def,
    ← pointCount_map_equiv _ e, hmap, rationalPlace_residue_card]

/-- At a good prime of an arbitrary integral equation representing the curve,
the FLT point count on the nonsingular locus gives its actual Fourier target. -/
theorem rationalLFunction_prime_eq_integralModel_ap (E : RationalCurve)
    (W : WeierstrassCurve ℤ) (C : VariableChange ℚ) (hC : C • E.val = W.baseChange ℚ)
    {p : ℕ} (hp : p.Prime) (hg : ¬ (p : ℤ) ∣ W.Δ) :
    E.val.LFunction p = (p : ℤ) + 1 - Nat.card (W.map (Int.castRingHom (ZMod p))).toAffine.Point := by
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
  let R := v.adicCompletionIntegers ℚ
  have hunit : IsUnit (W.baseChange R).Δ := by
    rw [baseChange, map_Δ, eq_intCast]
    exact canonicalInt_isUnit_of_not_dvd v W.Δ hg
  have hmin := isMinimal_baseChange_of_isUnit_Δ_or_isUnit_c₄ (K := v.adicCompletion ℚ) R
    (W.baseChange R) (.inl hunit)
  let _ : (W.map (Int.castRingHom (ZMod (rationalPlacePrime v)))).IsElliptic := by
    rw [isElliptic_iff, map_Δ, isUnit_iff_ne_zero]
    exact fun h => hg ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  rw [rationalLFunction_prime_of_minimal_integralModel E W C hC v hmin,
    pointCount_eq_card_point]

end AbcLFunctions
