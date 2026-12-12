import AbcLFunctions.SectorConductorRatio
import AbcLFunctions.SectorRepresentatives
import AbcLFunctions.CharacterTwistIdentification
import SquareClassGroup

/-! Local comparison of sectors after a fixed auxiliary quadratic twist. -/

namespace AbcLFunctions

open WeierstrassCurve IsDedekindDomain.HeightOneSpectrum

noncomputable section

private theorem auxiliaryTwist_ratio_isSquare {I : CurveInvariants}
    (E : RationalCurve) {κ : ℤ} (hκ₀ : κ ≠ 0)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j)
    (v : RationalEulerPlace) (hv : v ∈ rationalOmittedPlaces (2 * I.conductor E)) :
    IsSquare (((κ * i.val.1 : ℤ) : v.adicCompletion ℚ) / ((κ * j.val.1 : ℤ) : v.adicCompletion ℚ)) := by
  let K := v.adicCompletion ℚ
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  change IsSquare (((κ * i.val.1 : ℤ) : K) / ((κ * j.val.1 : ℤ) : K))
  rw [Int.cast_mul, Int.cast_mul, mul_div_mul_left _ _ (Int.cast_ne_zero.mpr hκ₀)]
  exact twistAt_ratio_isSquare_of_sector_eq E h v hv

private theorem auxiliaryTwist_squarefree {N : ℕ} {κ d : ℤ}
    (hκ : Squarefree κ.natAbs) (hκN : κ.natAbs ∣ 2 * N) (hd : TwistAdmissible N d) :
    Squarefree (κ * d).natAbs := by
  rw [Int.natAbs_mul, Nat.squarefree_mul (hd.2.2.coprime_dvd_right hκN).symm]
  exact ⟨hκ, hd.2.1⟩

private theorem auxiliaryTwist_factorization_outside_sector {I : CurveInvariants}
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    {κ : ℤ} (hκ : Squarefree κ.natAbs) (hκN : κ.natAbs ∣ 2 * I.conductor E)
    (i : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}) {p : ℕ}
    (hp : p.Prime) (hpN : ¬ p ∣ 2 * I.conductor E) :
    (curveAlgorithmicConductor (twistAt E (κ * i.val.1))).factorization p =
      2 * i.val.1.natAbs.factorization p := by
  have hκ₀ : κ.natAbs ≠ 0 := hκ.ne_zero
  obtain ⟨v, hv⟩ := rationalPlacePrime_cover p hp
  have hodd : rationalPlacePrime v ≠ 2 := by
    rw [hv]
    exact fun he => hpN (he.symm ▸ dvd_mul_right 2 (I.conductor E))
  have hgood := rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN v
    (by rw [hv]; exact hp.coprime_iff_not_dvd.mpr hpN)
  have h := curveOggExponent_twistAt_at_good_odd E
    (mul_ne_zero (Int.natAbs_ne_zero.mp hκ₀) i.property.1.1)
    (auxiliaryTwist_squarefree hκ hκN i.property.1) v hodd hgood
  rw [← curveAlgorithmicConductor_factorization _ (rationalPlacePrime_prime v), hv,
    Int.natAbs_mul, Nat.factorization_mul hκ₀ (Int.natAbs_ne_zero.mpr i.property.1.1),
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd (fun h => hpN (h.trans hκN)),
    zero_add] at h
  exact h

private theorem auxiliaryTwist_ogg_eq_of_sector_eq {I : CurveInvariants}
    (E : RationalCurve) {κ : ℤ} (hκ₀ : κ ≠ 0)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j)
    (v : RationalEulerPlace) (hv : v ∈ rationalOmittedPlaces (2 * I.conductor E)) :
    curveOggExponent (twistAt E (κ * i.val.1)) (rationalPlacePrime v) (rationalPlacePrime_prime v) =
      curveOggExponent (twistAt E (κ * j.val.1)) (rationalPlacePrime v) (rationalPlacePrime_prime v) := by
  let K := v.adicCompletion ℚ
  let _ : Algebra ℚ K := instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
  let R := v.adicCompletionIntegers ℚ
  let _ : Finite (IsLocalRing.ResidueField R) :=
    Nat.finite_of_card_ne_zero ((rationalPlace_residue_card v).symm ▸
      (rationalPlacePrime_prime v).ne_zero)
  let X := (twistAt E (κ * i.val.1)).val
  let Y := (twistAt E (κ * j.val.1)).val
  let _ : X.IsElliptic := (twistAt E (κ * i.val.1)).property
  let _ : Y.IsElliptic := (twistAt E (κ * j.val.1)).property
  obtain ⟨C, hC⟩ := twistAt_exists_local_variableChange E (mul_ne_zero hκ₀ i.property.1.1)
    (mul_ne_zero hκ₀ j.property.1.1) v (auxiliaryTwist_ratio_isSquare E hκ₀ h v hv)
  change C • X.baseChange K = Y.baseChange K at hC
  rw [← rationalPlace_algorithmicOggExponent_eq (twistAt E (κ * i.val.1)) v,
    ← rationalPlace_algorithmicOggExponent_eq (twistAt E (κ * j.val.1)) v]
  change (X.baseChange K).algorithmicOggExponent R = (Y.baseChange K).algorithmicOggExponent R
  exact (algorithmicOggExponent_smul (R := R) C (X.baseChange K)).symm.trans
    (algorithmicOggExponent_congr R hC)

/-- After a fixed squarefree auxiliary twist supported on the omitted primes,
the algorithmic conductor divided by the original parameter squared is constant on the sector. -/
theorem auxiliaryTwist_algorithmicConductor_mul_sq_eq_of_sector_eq {I : CurveInvariants}
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    {κ : ℤ} (hκ : Squarefree κ.natAbs) (hκN : κ.natAbs ∣ 2 * I.conductor E)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j) :
    curveAlgorithmicConductor (twistAt E (κ * i.val.1)) * j.val.1.natAbs ^ 2 =
      curveAlgorithmicConductor (twistAt E (κ * j.val.1)) * i.val.1.natAbs ^ 2 := by
  have hi := Int.natAbs_ne_zero.mpr i.property.1.1
  have hj := Int.natAbs_ne_zero.mpr j.property.1.1
  have hNi := curveAlgorithmicConductor_ne_zero (twistAt E (κ * i.val.1))
  have hNj := curveAlgorithmicConductor_ne_zero (twistAt E (κ * j.val.1))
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
      simpa only [hv] using auxiliaryTwist_ogg_eq_of_sector_eq E (Int.natAbs_ne_zero.mp hκ.ne_zero) h v hvm
    · rw [auxiliaryTwist_factorization_outside_sector E hN hκ hκN i hp hpN,
        auxiliaryTwist_factorization_outside_sector E hN hκ hκN j hp hpN]
      exact Nat.add_comm _ _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- The square of the original parameter divides the algorithmic conductor
after applying a fixed squarefree auxiliary twist supported on the omitted primes. -/
theorem auxiliaryTwist_natAbs_sq_dvd_algorithmicConductor {I : CurveInvariants}
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    {κ : ℤ} (hκ : Squarefree κ.natAbs) (hκN : κ.natAbs ∣ 2 * I.conductor E)
    (i : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}) :
    i.val.1.natAbs ^ 2 ∣ curveAlgorithmicConductor (twistAt E (κ * i.val.1)) := by
  refine (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr i.property.1.1))
    (curveAlgorithmicConductor_ne_zero _)).mp ?_
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpN : p ∣ 2 * I.conductor E
    · rw [Nat.factorization_eq_zero_of_not_dvd
        (hp.coprime_iff_not_dvd.mp (i.property.1.2.2.coprime_dvd_right hpN).symm), mul_zero]
      exact Nat.zero_le _
    · rw [auxiliaryTwist_factorization_outside_sector E hN hκ hκN i hp hpN]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- A fixed auxiliary twist preserves the equality of omitted Euler products within a sector. -/
theorem rationalOmittedPolynomialProduct_auxiliaryTwist_eq_of_sector_eq {I : CurveInvariants}
    (E : RationalCurve) {κ : ℤ} (hκ₀ : κ ≠ 0)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j) :
    rationalOmittedPolynomialProduct (twistAt E (κ * i.val.1)) (2 * I.conductor E) =
      rationalOmittedPolynomialProduct (twistAt E (κ * j.val.1)) (2 * I.conductor E) := by
  funext s
  unfold rationalOmittedPolynomialProduct
  apply Finset.prod_congr rfl
  intro v hv
  rw [rationalPlacePolynomial_twistAt_eq_of_ratio_isSquare E
    (mul_ne_zero hκ₀ i.property.1.1) (mul_ne_zero hκ₀ j.property.1.1) v
    (auxiliaryTwist_ratio_isSquare E hκ₀ h v hv)]

namespace DirichletSide

/-- The squarefree auxiliary parameter is supported on the omitted primes. -/
theorem characterTwistParameter_abs_dvd_two_conductor {I : CurveInvariants}
    (E : RationalCurve) (ξ : DirichletCharacter ℂ (residueClassModulus I E)) :
    (characterTwistParameter ξ).natAbs ∣ 2 * I.conductor E := by
  let a := (characterTwistParameter ξ).natAbs
  have ha : Squarefree a := by
    change Squarefree (characterTwistParameter ξ).natAbs
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have hM : 2 * I.conductor E ≠ 0 := mul_ne_zero (by decide) (I.conductor_pos E).ne'
  apply (Nat.factorization_le_iff_dvd ha.ne_zero hM).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpa : p ∣ a
    · have hpm := hpa.trans (characterTwistParameter_natAbs_dvd_level ξ)
      have hpM : p ∣ 2 * I.conductor E := by
        by_contra hpM
        exact (hp.coprime_iff_not_dvd.mp ((coprime_residueClassModulus_iff E p).mpr
          (hp.coprime_iff_not_dvd.mpr hpM))) hpm
      exact ((Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p).trans
        ((hp.dvd_iff_one_le_factorization hM).mp hpM)
    · rw [Nat.factorization_eq_zero_of_not_dvd hpa]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem exists_positive_seriesIndex_squarefreePart {I : CurveInvariants}
    (E : RationalCurve) {r : ℕ} (hr : r.Coprime (residueClassModulus I E)) :
    ∃ i : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x},
      i.val.1 = (squarefreePart r : ℤ) ∧
        ellipticColumnSector E i = (true, natUnitSquareClass r hr) := by
  let m := residueClassModulus I E
  have hm : m ≠ 1 := by
    intro he
    have h := four_dvd_residueClassModulus I E
    change 4 ∣ m at h
    norm_num [he] at h
  have hr₀ : r ≠ 0 := by
    intro he
    exact hm (by simpa [he] using hr)
  have hd : (squarefreePart r).Coprime m := hr.coprime_dvd_left (squarefreePart_dvd _ hr₀)
  have hs : (squarePart r).Coprime m := by
    have hdiv : squarePart r ∣ r :=
      ⟨squarefreePart r * squarePart r, (squarefreePart_mul_squarePart r hr₀).symm.trans (by ring)⟩
    exact hr.coprime_dvd_left hdiv
  have hd₀ : squarefreePart r ≠ 0 := (squarefree_squarefreePart r).ne_zero
  let i : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x} :=
    ⟨((squarefreePart r : ℤ), 1),
      ⟨⟨Int.natCast_ne_zero.mpr hd₀, by simpa using squarefree_squarefreePart r,
        by simpa using (coprime_residueClassModulus_iff E _).mp hd⟩,
        Nat.zero_lt_one, by simp⟩⟩
  refine ⟨i, rfl, Prod.ext ?_ ?_⟩
  · have hpos : 0 < squarefreePart r := Nat.pos_of_ne_zero hd₀
    simp [ellipticColumnSector, i, hpos]
  · have he :
        ZMod.unitOfCoprime (squarefreePart r) hd * (ZMod.unitOfCoprime (squarePart r) hs) ^ 2 =
          ZMod.unitOfCoprime r hr := by
      apply Units.ext
      simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
      rw [← Nat.cast_pow, ← Nat.cast_mul, squarefreePart_mul_squarePart r hr₀]
    change modUnitClass m (ZMod.unitOfCoprime i.val.1.natAbs _) = natUnitSquareClass r hr
    have hclass := congrArg (unitSquareClassMap m) he
    simp only [map_mul, map_pow, unitSquareClass_sq] at hclass
    have hmul : unitSquareClassMap m (ZMod.unitOfCoprime (squarefreePart r) hd) * 1 =
        unitSquareClassMap m (ZMod.unitOfCoprime (squarefreePart r) hd) :=
      @mul_one (UnitSquareClass m) inferInstance (unitSquareClassMap m (ZMod.unitOfCoprime (squarefreePart r) hd))
    exact hmul.symm.trans hclass

/-- The parameter representing a local class after the fixed auxiliary character twist. -/
def characterAuxiliaryTwistRepresentative {I : CurveInvariants}
    (E : RationalCurve) (ξ : DirichletCharacter ℂ (residueClassModulus I E))
    (C : CurveResidueClasses I E) : ℤ :=
  characterTwistParameter ξ * (sectorRepresentative E (true, C)).val.1

/-- A single positive integral conductor level and a single omitted Euler product
serve all columns of a class after the auxiliary coefficient twist. -/
theorem exists_characterAuxiliaryTwist_conductor_level {I : CurveInvariants}
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (ξ : DirichletCharacter ℂ (residueClassModulus I E)) (C : CurveResidueClasses I E) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ (r : ℕ) (hr : r.Coprime (residueClassModulus I E)),
      natUnitSquareClass r hr = C →
      let d := characterTwistParameter ξ * (squarefreePart r : ℤ)
      curveAlgorithmicConductor (twistAt E d) = Q * (squarefreePart r) ^ 2 ∧
      rationalOmittedPolynomialProduct (twistAt E d) (2 * I.conductor E) =
        rationalOmittedPolynomialProduct (twistAt E (characterAuxiliaryTwistRepresentative E ξ C))
          (2 * I.conductor E) := by
  let κ := characterTwistParameter ξ
  have hκ : Squarefree κ.natAbs := by
    change Squarefree (characterTwistParameter ξ).natAbs
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have hκN := characterTwistParameter_abs_dvd_two_conductor E ξ
  let j := sectorRepresentative E (true, C)
  obtain ⟨Q, hQ⟩ := auxiliaryTwist_natAbs_sq_dvd_algorithmicConductor E hN hκ hκN j
  have hQ₀ : 0 < Q := by
    apply Nat.pos_of_ne_zero
    intro he
    exact curveAlgorithmicConductor_ne_zero _ (hQ.trans (by rw [he, mul_zero]))
  refine ⟨Q, hQ₀, fun r hr hrC => ?_⟩
  obtain ⟨i, hi, hiC⟩ := exists_positive_seriesIndex_squarefreePart E hr
  have hC : ellipticColumnSector E i = ellipticColumnSector E j := by
    exact (hiC.trans (congrArg (Prod.mk true) hrC)).trans (sectorRepresentative_sector E (true, C)).symm
  have hr := auxiliaryTwist_algorithmicConductor_mul_sq_eq_of_sector_eq E hN hκ hκN hC
  rw [hQ] at hr
  have hcond : curveAlgorithmicConductor (twistAt E (κ * i.val.1)) = Q * i.val.1.natAbs ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr j.property.1.1)) 2)
    exact hr.trans (by ring)
  have hEuler := rationalOmittedPolynomialProduct_auxiliaryTwist_eq_of_sector_eq E
    (Int.natAbs_ne_zero.mp hκ.ne_zero) hC
  simpa only [hi, Int.natAbs_natCast, characterAuxiliaryTwistRepresentative] using And.intro hcond hEuler

end DirichletSide

end

end AbcLFunctions
