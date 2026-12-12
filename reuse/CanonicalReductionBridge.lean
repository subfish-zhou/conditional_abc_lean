import FreyTateBridge
import AbcLFunctions.InitialConvergence

namespace AbcLFunctions

noncomputable section

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing

private def primePlace (v : RationalEulerPlace) : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(rationalPlacePrime v : ℤ)},
    (Ideal.span_singleton_prime (by exact_mod_cast (rationalPlacePrime_prime v).ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp (rationalPlacePrime_prime v)),
    by simpa using (rationalPlacePrime_prime v).ne_zero⟩

local notation "S(" v ")" => Localization.AtPrime (HeightOneSpectrum.asIdeal (primePlace v))
local notation "R(" v ")" => HeightOneSpectrum.adicCompletionIntegers ℚ v
local notation "K(" v ")" => HeightOneSpectrum.adicCompletion ℚ v

local instance (v : RationalEulerPlace) : Finite (IsLocalRing.ResidueField R(v)) := by
  apply Nat.finite_of_card_ne_zero
  rw [rationalPlace_residue_card]
  exact (rationalPlacePrime_prime v).ne_zero

private theorem prime_irreducible_localization (v : RationalEulerPlace) :
    Irreducible (rationalPlacePrime v : S(v)) := by
  simpa only [map_natCast] using
    (primePlace v).irreducible_algebraMap_localizationAtPrime_of_prime
      (Nat.prime_iff_prime_int.mp (rationalPlacePrime_prime v)) (Ideal.mem_span_singleton_self _)

private theorem prime_irreducible_completion (v : RationalEulerPlace) :
    Irreducible (rationalPlacePrime v : R(v)) := by
  let p := rationalPlacePrime v
  let _ : Fact p.Prime := ⟨rationalPlacePrime_prime v⟩
  let e : ℤ_[p] ≃+* R(v) :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).symm.toRingEquiv
  have hp₀ : (p : R(v)) ≠ 0 := by
    intro h
    have h' : (p : ℤ_[p]) = 0 := by simpa only [map_natCast, map_zero] using congrArg e.symm h
    exact (Nat.cast_ne_zero.mpr (rationalPlacePrime_prime v).ne_zero) h'
  have hspan : Ideal.span {(p : R(v))} = IsLocalRing.maximalIdeal R(v) := by
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, PadicInt.maximalIdeal_eq_span_p,
      Ideal.map_span, Set.image_singleton, map_natCast]
  have hprime : (Ideal.span {(p : R(v))}).IsPrime := by rw [hspan]; infer_instance
  exact ((Ideal.span_singleton_prime hp₀).mp hprime).irreducible

private theorem localization_pow_dvd_int (v : RationalEulerPlace) (n : ℕ) (x : ℤ) :
    (rationalPlacePrime v : S(v)) ^ n ∣ (x : S(v)) ↔ (rationalPlacePrime v : ℤ) ^ n ∣ x := by
  let p := rationalPlacePrime v
  change (p : S(v)) ^ n ∣ (x : S(v)) ↔ (p : ℤ) ^ n ∣ x
  have hpCast : algebraMap ℤ S(v) (p : ℤ) = (p : S(v)) := map_natCast _ _
  have hxCast : algebraMap ℤ S(v) x = (x : S(v)) := map_intCast _ _
  rw [← hpCast, ← hxCast]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primePlace v).asIdeal.primeCompl y
    have he : x * (s : ℤ) = (p : ℤ) ^ n * a := by
      apply IsLocalization.injective S(v) (primePlace v).asIdeal.primeCompl_le_nonZeroDivisors
      simp only [map_mul, map_pow]
      rw [hy, mul_assoc, hs]
    exact (Nat.prime_iff_prime_int.mp (rationalPlacePrime_prime v)).pow_dvd_of_dvd_mul_left n
      (fun h => s.property (Ideal.mem_span_singleton.mpr h)) ⟨a, by simpa [mul_comm] using he⟩
  · intro h
    simpa only [map_pow] using map_dvd (algebraMap ℤ S(v)) h

private theorem completion_pow_dvd_int (v : RationalEulerPlace) (n : ℕ) (x : ℤ) :
    (rationalPlacePrime v : R(v)) ^ n ∣ (x : R(v)) ↔ (rationalPlacePrime v : ℤ) ^ n ∣ x := by
  let _ : Fact (rationalPlacePrime v).Prime := ⟨rationalPlacePrime_prime v⟩
  let e : R(v) ≃+* ℤ_[rationalPlacePrime v] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  constructor
  · intro h
    apply (PadicInt.pow_p_dvd_int_iff n x).mp
    simpa only [map_pow, map_natCast, map_intCast] using map_dvd e h
  · intro h
    simpa only [map_pow, map_natCast, map_intCast] using
      map_dvd e.symm ((PadicInt.pow_p_dvd_int_iff n x).mpr h)

private def localizationToCompletion (v : RationalEulerPlace) : S(v) →+* R(v) :=
  IsLocalization.lift (M := (primePlace v).asIdeal.primeCompl) (g := Int.castRingHom R(v))
    (fun s => canonicalInt_isUnit_of_not_dvd v s (fun h =>
      s.property (Ideal.mem_span_singleton.mpr h)))

private theorem localizationToCompletion_int (v : RationalEulerPlace) (a : ℤ) :
    localizationToCompletion v (algebraMap ℤ S(v) a) = (a : R(v)) :=
  IsLocalization.lift_eq _ a

private theorem localizationToCompletion_pow_dvd (v : RationalEulerPlace) (n : ℕ) (x : S(v)) :
    (rationalPlacePrime v : R(v)) ^ n ∣ localizationToCompletion v x ↔
      (rationalPlacePrime v : S(v)) ^ n ∣ x := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (primePlace v).asIdeal.primeCompl x
  have hsUnit : IsUnit (algebraMap ℤ S(v) (s : ℤ)) := IsLocalization.map_units S(v) s
  have htUnit : IsUnit ((s : ℤ) : R(v)) :=
    canonicalInt_isUnit_of_not_dvd v s (fun h => s.property (Ideal.mem_span_singleton.mpr h))
  have ht : localizationToCompletion v x * ((s : ℤ) : R(v)) = (a : R(v)) := by
    simpa only [map_mul, localizationToCompletion_int] using congrArg (localizationToCompletion v) hs
  have hcast : algebraMap ℤ S(v) a = (a : S(v)) := map_intCast _ _
  calc
    (rationalPlacePrime v : R(v)) ^ n ∣ localizationToCompletion v x ↔
        (rationalPlacePrime v : R(v)) ^ n ∣ (a : R(v)) := by rw [← ht, htUnit.dvd_mul_right]
    _ ↔ (rationalPlacePrime v : ℤ) ^ n ∣ a := completion_pow_dvd_int v n a
    _ ↔ (rationalPlacePrime v : S(v)) ^ n ∣ (a : S(v)) := (localization_pow_dvd_int v n a).symm
    _ ↔ (rationalPlacePrime v : S(v)) ^ n ∣ x := by rw [← hcast, ← hs, hsUnit.dvd_mul_right]

private theorem localizationToCompletion_addVal (v : RationalEulerPlace) (x : S(v)) :
    addVal R(v) (localizationToCompletion v x) = addVal S(v) x := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  calc
    (n : ℕ∞) ≤ addVal R(v) (localizationToCompletion v x) ↔
        (rationalPlacePrime v : R(v)) ^ n ∣ localizationToCompletion v x := by
      rw [← (prime_irreducible_completion v).addVal_pow n, addVal_le_iff_dvd]
    _ ↔ (rationalPlacePrime v : S(v)) ^ n ∣ x := localizationToCompletion_pow_dvd v n x
    _ ↔ (n : ℕ∞) ≤ addVal S(v) x := by
      rw [← (prime_irreducible_localization v).addVal_pow n, addVal_le_iff_dvd]

private theorem localizationToCompletion_comp (v : RationalEulerPlace) :
    (algebraMap R(v) K(v)).comp (localizationToCompletion v) =
      (algebraMap ℚ K(v)).comp (algebraMap S(v) ℚ) := by
  apply IsLocalization.ringHom_ext (primePlace v).asIdeal.primeCompl
  exact RingHom.ext_int _ _

/-- Tate's algorithm computes the same reduction symbol and minimal discriminant valuation
over the localization at a rational prime and the corresponding adic completion. -/
theorem rationalPlace_reductionData_eq (E : RationalCurve) (v : RationalEulerPlace) :
    letI : E.val.IsElliptic := E.property
    ((E.val.baseChange K(v)).reductionSymbol R(v) = E.val.reductionSymbol S(v)) ∧
    ((E.val.baseChange K(v)).localMinimalDiscriminantValuation R(v) =
      E.val.localMinimalDiscriminantValuation S(v)) := by
  let _ : E.val.IsElliptic := E.property
  let f := localizationToCompletion v
  obtain ⟨V, D, π, hmin, hD, hπ, hterminal⟩ := E.val.exists_isTateTerminal_reductionSymbol S(v)
  have hassoc := associated_of_irreducible S(v) hπ (prime_irreducible_localization v)
  have hterminal' := (isTateTerminal_iff_of_associated hassoc).mp hterminal
  have hterminalR : (V.map f).IsTateTerminal (rationalPlacePrime v : R(v))
      (E.val.reductionSymbol S(v)) := by
    have hreflect (n : ℕ) (x : S(v)) :
        f (rationalPlacePrime v : S(v)) ^ n ∣ f x ↔ (rationalPlacePrime v : S(v)) ^ n ∣ x := by
      rw [map_natCast f]
      exact localizationToCompletion_pow_dvd v n x
    simpa only [map_natCast f] using (isTateTerminal_map_iff f hreflect).mpr hterminal'
  have hD' : D.map (algebraMap ℚ K(v)) • (E.val.baseChange K(v)) = (V.map f).baseChange K(v) := by
    change D.map (algebraMap ℚ K(v)) • E.val.map (algebraMap ℚ K(v)) = _
    rw [map_variableChange, hD]
    change (V.map (algebraMap S(v) ℚ)).map (algebraMap ℚ K(v)) =
      (V.map f).map (algebraMap R(v) K(v))
    rw [map_map, map_map, localizationToCompletion_comp v]
  let _ : IsMinimal R(v) ((V.map f).baseChange K(v)) :=
    hterminalR.isMinimal_baseChange (prime_irreducible_completion v)
  refine ⟨reductionSymbol_eq_of_isTateTerminal _ hD' (prime_irreducible_completion v) hterminalR, ?_⟩
  let _ : IsMinimal S(v) (V.baseChange ℚ) := hmin
  apply ENat.natCast_inj.mp
  rw [localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R(v) _ _ hD',
    localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange S(v) _ _ hD,
    map_Δ]
  exact localizationToCompletion_addVal v V.Δ

/-- The local minimal discriminant over the completion divides the global integral discriminant
at its underlying rational prime. -/
theorem rationalPlace_localMinimalDiscriminantValuation_le (E : RationalCurve)
    (v : RationalEulerPlace) :
    letI : E.val.IsElliptic := E.property
    (E.val.baseChange K(v)).localMinimalDiscriminantValuation R(v) ≤
      (leastIntegralDiscriminant E).factorization (rationalPlacePrime v) := by
  let _ : E.val.IsElliptic := E.property
  rw [(rationalPlace_reductionData_eq E v).2]
  exact integerPrimePlace_local_minimal_le E (rationalPlacePrime_prime v)

/-- The algorithmic Ogg exponent agrees at the canonical adic completion and the localization. -/
theorem rationalPlace_algorithmicOggExponent_eq (E : RationalCurve) (v : RationalEulerPlace) :
    letI : E.val.IsElliptic := E.property
    (E.val.baseChange K(v)).algorithmicOggExponent R(v) =
      curveOggExponent E (rationalPlacePrime v) (rationalPlacePrime_prime v) := by
  let _ : E.val.IsElliptic := E.property
  change (E.val.baseChange K(v)).algorithmicOggExponent R(v) = E.val.algorithmicOggExponent S(v)
  apply Nat.cast_inj (R := ℤ).mp
  obtain ⟨hs, hΔ⟩ := rationalPlace_reductionData_eq E v
  rw [natCast_algorithmicOggExponent, natCast_algorithmicOggExponent, hs, hΔ]

/-- The good primes seen by the canonical Euler factors are exactly the primes outside
the algorithmic conductor. -/
theorem rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor (E : RationalCurve)
    (v : RationalEulerPlace) :
    rationalPlaceGoodAt E v ↔ ¬ rationalPlacePrime v ∣ curveAlgorithmicConductor E := by
  let _ : E.val.IsElliptic := E.property
  unfold rationalPlaceGoodAt
  rw [← algorithmicOggExponent_eq_zero_iff, rationalPlace_algorithmicOggExponent_eq,
    ← curveAlgorithmicConductor_factorization]
  rw [Nat.factorization_eq_zero_iff]
  simp only [rationalPlacePrime_prime, not_true_eq_false, false_or, curveAlgorithmicConductor_ne_zero, or_false]

/-- If the omitted set contains the algorithmic conductor, all retained Euler
places of the base curve are good. -/
theorem rationalPlaceGoodAt_of_algorithmicConductor_dvd {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (v : RationalEulerPlace) (hv : (rationalPlacePrime v).Coprime (2 * I.conductor E)) :
    rationalPlaceGoodAt E v :=
  (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mpr
    (fun hp => ((rationalPlacePrime_prime v).coprime_iff_not_dvd.mp hv) (hp.trans hN))

/-- With the canonical good-reduction criterion, the initial double series is
holomorphic on the paper's tube for the algorithmic conductor. -/
theorem initialSeries_differentiableOn_two_of_algorithmicConductor_dvd {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ => (∑' i, P.term E z.1 z.2 i) / 2)
      ({s : ℂ | 2 < s.re} ×ˢ {s : ℂ | 2 < s.re}) :=
  initialSeries_differentiableOn_two P E (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN)

/-- The incomplete Hasse–Weil series has Jacobi-twisted coefficients once its modulus
contains the algorithmic conductor. -/
theorem incompleteLSeries_eq_jacobi_of_algorithmicConductor_dvd (I : CurveInvariants)
    (E : RationalCurve) {d : ℤ} (hd : d ≠ 0) (hs : Squarefree d.natAbs) (s : ℂ)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) :
    incompleteLSeries I E d s = LSeries (fun n : ℕ =>
      if n.Coprime (2 * I.conductor E) then
        (jacobiSym d n : ℂ) * (E.val.LFunction n : ℂ) else 0) (s + 1 / 2) := by
  apply incompleteLSeries_eq_jacobi I E hd hs s
  exact rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN

end

end AbcLFunctions

#print axioms AbcLFunctions.rationalPlace_reductionData_eq
#print axioms AbcLFunctions.rationalPlace_algorithmicOggExponent_eq
#print axioms AbcLFunctions.rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor
#print axioms AbcLFunctions.incompleteLSeries_eq_jacobi_of_algorithmicConductor_dvd
