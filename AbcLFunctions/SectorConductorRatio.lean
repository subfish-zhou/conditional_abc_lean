import AbcLFunctions.LocalSquareClassEuler
import AbcLFunctions.RamifiedGoodTwist
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Discriminant

/-! The algorithmic conductor divided by the parameter squared is constant on a sector. -/

namespace AbcLFunctions

open WeierstrassCurve WithZero IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

noncomputable section

private theorem addVal_eq_of_valuation_algebraMap
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (x : R) (n : ℕ)
    (h : valuation K (maximalIdeal R) (algebraMap R K x) = exp (-(n : ℤ))) :
    addVal R x = n := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp only [map_zero] at h
    exact (exp_pos (a := -(n : ℤ))).ne' h.symm
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (addVal_eq_top_iff.not.mpr hx)
  rw [valuation_of_algebraMap, intValuation_maximalIdeal, ← hm,
    ENat.recTopCoe_natCast, ← exp_eq_coe_ofAdd, ← exp_neg, exp_inj, neg_inj] at h
  simp only [← hm, Int.natCast_inj.mp h]

/-- A uniformizer twist of an elliptic curve with good reduction at an odd
place has type I₀* and algorithmic Ogg exponent two. -/
private theorem completedSquareTwist_ogg_eq_two
    (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [PerfectField (IsLocalRing.ResidueField R)]
    (W : WeierstrassCurve K) {two : Rˣ} (htwo : (two : R) = 2) (d : R)
    (hd : valuation K (maximalIdeal R) (algebraMap R K d) = exp (-1 : ℤ))
    (hW : (W.minimal R).HasGoodReduction R)
    [(completedSquareTwist W (algebraMap R K d)).IsElliptic] :
    (completedSquareTwist W (algebraMap R K d)).algorithmicOggExponent R = 2 := by
  let M := W.minimal R
  let dK := algebraMap R K d
  let Wd := completedSquareTwist W dK
  let T := integralCompletedSquareTwist (M.integralModel R) two d
  have hT : T.baseChange K = completedSquareTwist M dK := by
    unfold T
    rw [baseChange, integralCompletedSquareTwist_map _ _ htwo, ← baseChange, baseChange_integralModel_eq]
  have htK := two_ne_zero_of_unit R (algebraMap R K) htwo
  have hΔ : valuation K (maximalIdeal R) (T.baseChange K).Δ = exp (-6 : ℤ) := by
    rw [hT, completedSquareTwist_discriminant M dK htK, map_mul, map_pow, hd,
      hW.goodReduction, mul_one, ← exp_nsmul]
    rfl
  have hΔR : addVal R T.Δ = 6 :=
    addVal_eq_of_valuation_algebraMap R K _ 6 (by simpa only [baseChange, map_Δ, Nat.cast_ofNat] using hΔ)
  have hvd : addVal R d = 1 := addVal_eq_of_valuation_algebraMap R K d 1 (by simpa using hd)
  obtain ⟨π, hπ⟩ := exists_irreducible R
  have hπv : addVal R π = 1 := by simpa using hπ.addVal_pow 1
  have hdπ := (addVal_eq_iff_associated d π).mp (hvd.trans hπv.symm)
  have hdu : Irreducible d := hdπ.irreducible_iff.mpr hπ
  have hno : ¬d ^ 7 ∣ T.Δ := by
    rw [← addVal_le_iff_dvd, hdu.addVal_pow, hΔR]
    decide
  have hident : T.Δ = 16 * (Cubic.mk 1 T.a₂ T.a₄ T.a₆).discr := by
    simp only [T, integralCompletedSquareTwist, Δ, b₂, b₄, b₆, b₈, Cubic.discr]
    ring
  have hterm : T.IsTateTerminal d (.IStar 0) := by
    apply isTateTerminal_IStar_zero.mpr
    refine ⟨dvd_zero _, dvd_mul_right _ _, dvd_zero _, dvd_mul_right _ _, dvd_mul_right _ _, ?_⟩
    intro h
    apply hno
    rw [hident]
    exact dvd_mul_of_dvd_right h 16
  let _ : IsMinimal R (T.baseChange K) := hterm.isMinimal_baseChange (K := K) hdu
  let C₀ := (W.exists_isMinimal R).choose
  let C : VariableChange K := ⟨C₀.u, dK * C₀.r, 0, 0⟩
  have hC : C • Wd = T.baseChange K := by
    rw [hT]
    exact (completedSquareTwist_change W dK C₀ htK).symm
  have hs := reductionSymbol_eq_of_isTateTerminal C hC hdu hterm
  have hv := (Wd.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange R C hC).trans hΔR
  have hv₆ : Wd.localMinimalDiscriminantValuation R = 6 := by exact_mod_cast hv
  change Wd.algorithmicOggExponent R = 2
  rw [algorithmicOggExponent, hs, hv₆]
  decide

theorem algorithmicOggExponent_congr
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [PerfectField (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {W W' : WeierstrassCurve K} [W.IsElliptic] [W'.IsElliptic] (h : W = W') :
    W.algorithmicOggExponent R = W'.algorithmicOggExponent R := by
  subst W'
  rfl

theorem curveOggExponent_twistAt_at_good_odd (E : RationalCurve) {d : ℤ}
    (hd : d ≠ 0) (hs : Squarefree d.natAbs) (v : RationalEulerPlace)
    (hodd : rationalPlacePrime v ≠ 2) (hgood : rationalPlaceGoodAt E v) :
    curveOggExponent (twistAt E d) (rationalPlacePrime v) (rationalPlacePrime_prime v) =
      2 * d.natAbs.factorization (rationalPlacePrime v) := by
  let p := rationalPlacePrime v
  let R := v.adicCompletionIntegers ℚ
  let _ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero ((rationalPlace_residue_card v).symm ▸
      (rationalPlacePrime_prime v).ne_zero)
  let K := v.adicCompletion ℚ
  let W := E.val.baseChange K
  let _ : (twistAt E d).val.IsElliptic := (twistAt E d).property
  let X := (twistAt E d).val.baseChange K
  let _ : X.IsElliptic := inferInstance
  let dK := algebraMap R K (d : R)
  have hcoef : dK = algebraMap ℚ K (d : ℚ) := by simp [dK]
  have hX : X = completedSquareTwist W dK := by
    change (twistAt E d).val.baseChange K = _
    rw [twistAt_of_ne_zero E hd]
    change (completedSquareTwist E.val (d : ℚ)).baseChange K = _
    rw [baseChange, completedSquareTwist_map, hcoef]
    rfl
  change (W.minimal R).HasGoodReduction R at hgood
  rw [← rationalPlace_algorithmicOggExponent_eq]
  change X.algorithmicOggExponent R = 2 * d.natAbs.factorization p
  let two := (canonicalTwo_isUnit v hodd).unit
  have ht : (two : R) = 2 := (canonicalTwo_isUnit v hodd).unit_spec
  by_cases hpd : (p : ℤ) ∣ d
  · let _ : (completedSquareTwist W dK).IsElliptic := hX ▸ (inferInstance : X.IsElliptic)
    have hdv : d.natAbs.factorization p = 1 := by
      apply le_antisymm ((Nat.squarefree_iff_factorization_le_one (Int.natAbs_ne_zero.mpr hd)).mp hs p)
      exact ((rationalPlacePrime_prime v).pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hd)).mp
        (by simpa using Int.natCast_dvd.mp hpd)
    rw [hdv, mul_one]
    exact (algorithmicOggExponent_congr R hX).trans
      (completedSquareTwist_ogg_eq_two R K W ht (d : R)
        (canonical_valuation_int_of_squarefree_dvd v hs hpd) hgood)
  · have hu := canonicalInt_isUnit_of_not_dvd v d hpd
    have hg := (completedSquareTwist_good_iff R W two ht hu.unit).mpr hgood
    rw [hu.unit_spec] at hg
    have hg' : (X.minimal R).HasGoodReduction R := hX ▸ hg
    rw [(algorithmicOggExponent_eq_zero_iff X).mpr hg',
      Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hpd), mul_zero]

private theorem curveOggExponent_twistAt_eq_of_sector_eq
    {I : CurveInvariants} (E : RationalCurve)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j)
    (v : RationalEulerPlace) (hv : v ∈ rationalOmittedPlaces (2 * I.conductor E)) :
    curveOggExponent (twistAt E i.val.1) (rationalPlacePrime v) (rationalPlacePrime_prime v) =
      curveOggExponent (twistAt E j.val.1) (rationalPlacePrime v) (rationalPlacePrime_prime v) := by
  let K := v.adicCompletion ℚ
  let R := v.adicCompletionIntegers ℚ
  let _ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero ((rationalPlace_residue_card v).symm ▸
      (rationalPlacePrime_prime v).ne_zero)
  let X := (twistAt E i.val.1).val
  let Y := (twistAt E j.val.1).val
  let _ : X.IsElliptic := (twistAt E i.val.1).property
  let _ : Y.IsElliptic := (twistAt E j.val.1).property
  obtain ⟨C, hC⟩ := twistAt_exists_local_variableChange E i.property.1.1 j.property.1.1 v
    (twistAt_ratio_isSquare_of_sector_eq E h v hv)
  change C • X.baseChange K = Y.baseChange K at hC
  rw [← rationalPlace_algorithmicOggExponent_eq (twistAt E i.val.1) v,
    ← rationalPlace_algorithmicOggExponent_eq (twistAt E j.val.1) v]
  change (X.baseChange K).algorithmicOggExponent R = (Y.baseChange K).algorithmicOggExponent R
  exact (algorithmicOggExponent_smul (R := R) C (X.baseChange K)).symm.trans
    (algorithmicOggExponent_congr R hC)

private theorem twistAt_factorization_outside_sector {I : CurveInvariants}
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (i : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ 2 * I.conductor E) :
    (curveAlgorithmicConductor (twistAt E i.val.1)).factorization p =
      2 * i.val.1.natAbs.factorization p := by
  obtain ⟨v, hv⟩ := rationalPlacePrime_cover p hp
  have hodd : rationalPlacePrime v ≠ 2 := by
    rw [hv]
    exact fun he => hpN (he.symm ▸ dvd_mul_right 2 (I.conductor E))
  have hgood := rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN v
    (by rw [hv]; exact hp.coprime_iff_not_dvd.mpr hpN)
  have h := curveOggExponent_twistAt_at_good_odd E i.property.1.1 i.property.1.2.1 v hodd hgood
  rw [curveAlgorithmicConductor_factorization _ hp]
  simpa only [hv] using h

/-- The algorithmic conductor divided by the square of the twisting parameter
is constant on each actual sector. -/
theorem twistAt_algorithmicConductor_mul_sq_eq_of_sector_eq {I : CurveInvariants}
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j) :
    curveAlgorithmicConductor (twistAt E i.val.1) * j.val.1.natAbs ^ 2 =
      curveAlgorithmicConductor (twistAt E j.val.1) * i.val.1.natAbs ^ 2 := by
  have hi := Int.natAbs_ne_zero.mpr i.property.1.1
  have hj := Int.natAbs_ne_zero.mpr j.property.1.1
  have hNi := curveAlgorithmicConductor_ne_zero (twistAt E i.val.1)
  have hNj := curveAlgorithmicConductor_ne_zero (twistAt E j.val.1)
  apply Nat.factorization_inj (mul_ne_zero hNi (pow_ne_zero 2 hj)) (mul_ne_zero hNj (pow_ne_zero 2 hi))
  ext p
  rw [Nat.factorization_mul hNi (pow_ne_zero 2 hj), Nat.factorization_mul hNj (pow_ne_zero 2 hi),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpN : p ∣ 2 * I.conductor E
    · obtain ⟨v, hv⟩ := rationalPlacePrime_cover p hp
      have hvm : v ∈ rationalOmittedPlaces (2 * I.conductor E) := by
        rw [mem_rationalOmittedPlaces, hv]
        exact hp.mem_primeFactors hpN (mul_ne_zero (by decide) (I.conductor_pos E).ne')
      have hi₀ : i.val.1.natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (hp.coprime_iff_not_dvd.mp (i.property.1.2.2.coprime_dvd_right hpN).symm)
      have hj₀ : j.val.1.natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd
          (hp.coprime_iff_not_dvd.mp (j.property.1.2.2.coprime_dvd_right hpN).symm)
      simp only [hi₀, hj₀, mul_zero, add_zero, curveAlgorithmicConductor_factorization _ hp]
      simpa only [hv] using curveOggExponent_twistAt_eq_of_sector_eq E h v hvm
    · rw [twistAt_factorization_outside_sector E hN i hp hpN, twistAt_factorization_outside_sector E hN j hp hpN]
      exact Nat.add_comm _ _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The square of the admissible twisting parameter divides the actual algorithmic conductor. -/
theorem twistAt_natAbs_sq_dvd_algorithmicConductor {I : CurveInvariants}
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (i : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}) :
    i.val.1.natAbs ^ 2 ∣ curveAlgorithmicConductor (twistAt E i.val.1) := by
  refine (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr i.property.1.1))
    (curveAlgorithmicConductor_ne_zero _)).mp ?_
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpN : p ∣ 2 * I.conductor E
    · rw [Nat.factorization_eq_zero_of_not_dvd
        (hp.coprime_iff_not_dvd.mp (i.property.1.2.2.coprime_dvd_right hpN).symm), mul_zero]
      exact Nat.zero_le _
    · rw [twistAt_factorization_outside_sector E hN i hp hpN]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end

end AbcLFunctions
