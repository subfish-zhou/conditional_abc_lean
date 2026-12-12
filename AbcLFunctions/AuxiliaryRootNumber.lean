import AbcLFunctions.ActualAnalyticMain
import AbcLFunctions.AuxiliaryTwistClass

/-! Transport the coprime twist root number formula through a fixed auxiliary twist. -/

namespace AbcLFunctions
open DirichletSide
noncomputable section

theorem twistAt_twistAt_eq_product (E : RationalCurve) {κ d : ℤ} (hκ : κ ≠ 0) (hd : d ≠ 0) :
    twistAt (twistAt E κ) d = twistAt E (κ*d) := by
  rw [twistAt_of_ne_zero _ hd, twistAt_of_ne_zero _ hκ, twistAt_of_ne_zero _ (mul_ne_zero hκ hd)]
  apply Subtype.ext
  ext <;> simp [quadraticTwist, twistModel, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆] <;> ring

/-- Primes outside the original omitted set stay good after an auxiliary twist supported there. -/
theorem auxiliaryTwist_residueClassModulus_dvd (F : TateLevelFrickeForms) (E : RationalCurve)
    {κ : ℤ} (hκ : Squarefree κ.natAbs) (hκN : κ.natAbs ∣ 2 * curveAlgorithmicConductor E) :
    residueClassModulus F.bsdInvariants (twistAt E κ) ∣ residueClassModulus F.bsdInvariants E := by
  let I := F.bsdInvariants
  unfold residueClassModulus
  apply Nat.mul_dvd_mul_left
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hp₂, hpW⟩ := Finset.mem_erase.mp hp
  have hp' := Nat.prime_of_mem_primeFactors hpW
  apply Finset.mem_erase.mpr
  refine ⟨hp₂, hp'.mem_primeFactors ?_ (curveAlgorithmicConductor_ne_zero E)⟩
  by_contra hpN
  have hpB : ¬ p ∣ 2 * curveAlgorithmicConductor E := by
    intro hh
    exact (hp'.dvd_mul.mp hh).elim (fun h => hp₂ ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h)) hpN
  obtain ⟨v,hv⟩ := rationalPlacePrime_cover p hp'
  have hgood := rationalPlaceGoodAt_of_algorithmicConductor_dvd (I := I) E (F.conductor_dvd_twice E) v
    (by rw [hv]; exact hp'.coprime_iff_not_dvd.mpr hpB)
  have h := curveOggExponent_twistAt_at_good_odd E (Int.natAbs_ne_zero.mp hκ.ne_zero) hκ v
    (by rwa [hv]) hgood
  rw [← curveAlgorithmicConductor_factorization _ (rationalPlacePrime_prime v), hv,
    Nat.factorization_eq_zero_of_not_dvd (fun hpκ => hpB (hpκ.trans hκN)), mul_zero] at h
  have hpos := (hp'.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero (twistAt E κ))).mp
    (Nat.dvd_of_mem_primeFactors hpW)
  omega

private def reduceUnitClass {m n : ℕ} (h : n ∣ m) : ModUnitSquareClass m →* ModUnitSquareClass n :=
  QuotientGroup.lift _ ((modUnitClass n).comp (ZMod.unitsMap h)) (by
    rintro _ ⟨u,rfl⟩
    change modUnitClass n (ZMod.unitsMap h (u^2)) = 1
    rw [map_pow, map_pow]
    exact unitSquareClass_sq n _)

private theorem reduceUnitClass_nat {m n a : ℕ} (h : n ∣ m) (ha : a.Coprime m) :
    reduceUnitClass h (modUnitClass m (ZMod.unitOfCoprime a ha)) =
      modUnitClass n (ZMod.unitOfCoprime a (ha.coprime_dvd_right h)) := by
  change modUnitClass n (ZMod.unitsMap h (ZMod.unitOfCoprime a ha)) = _
  apply congrArg (modUnitClass n)
  apply Units.ext
  change ZMod.castHom h (ZMod n) (ZMod.unitOfCoprime a ha : ZMod m) = _
  simp

private def restrictTwistIndex {I : CurveInvariants} (E W : RationalCurve)
    (hm : residueClassModulus I W ∣ residueClassModulus I E)
    (i : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}) :
    {x : ℤ × ℕ // SeriesIndex (I.conductor W) x} :=
  ⟨(i.val.1,1), ⟨⟨i.property.1.1, i.property.1.2.1, (coprime_residueClassModulus_iff W _).mp
    ((coprime_residueClassModulus E i.property.1.2.2).coprime_dvd_right hm)⟩, Nat.zero_lt_one, Nat.coprime_one_left _⟩⟩

private theorem sector_eq_after_restriction {I : CurveInvariants} (E W : RationalCurve)
    (hm : residueClassModulus I W ∣ residueClassModulus I E)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j) :
    ellipticColumnSector W (restrictTwistIndex E W hm i) = ellipticColumnSector W (restrictTwistIndex E W hm j) := by
  apply Prod.ext
  · exact congrArg (fun c : CurveResidueSector I E => c.1) h
  · have hc := congrArg (fun c : CurveResidueSector I E => reduceUnitClass hm c.2) h
    change reduceUnitClass hm (modUnitClass _ (ZMod.unitOfCoprime _ _)) =
      reduceUnitClass hm (modUnitClass _ (ZMod.unitOfCoprime _ _)) at hc
    change modUnitClass _ (ZMod.unitOfCoprime i.val.1.natAbs _) =
      modUnitClass _ (ZMod.unitOfCoprime j.val.1.natAbs _)
    simpa only [reduceUnitClass_nat] using hc

private theorem LocalTwistClassData.eigenvalue_eq_of_sector {I : CurveInvariants} {G : RationalFrickeForms I}
    (T : LocalTwistClassData G) (W : RationalCurve)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor W) x}}
    (he : ellipticColumnSector W i = ellipticColumnSector W j) :
    G.eigenvalue (twistAt W i.val.1) = G.eigenvalue (twistAt W j.val.1) := by
  apply neg_injective
  rw [T.rootNumber W i, T.rootNumber W j, he]

/-- Equality of sectors descends along reduction of the auxiliary modulus. -/
theorem LocalTwistClassData.auxiliary_eigenvalue_eq {I : CurveInvariants} {G : RationalFrickeForms I}
    (T : LocalTwistClassData G) (E : RationalCurve) {κ : ℤ} (hk : κ ≠ 0)
    (hm : residueClassModulus I (twistAt E κ) ∣ residueClassModulus I E)
    {i j : {x : ℤ × ℕ // SeriesIndex (I.conductor E) x}}
    (h : ellipticColumnSector E i = ellipticColumnSector E j) :
    G.eigenvalue (twistAt E (κ * i.val.1)) = G.eigenvalue (twistAt E (κ * j.val.1)) := by
  let W := twistAt E κ
  have he := sector_eq_after_restriction E W hm h
  have eq := @LocalTwistClassData.eigenvalue_eq_of_sector I G T W
    (restrictTwistIndex E W hm i) (restrictTwistIndex E W hm j) he
  change G.eigenvalue (twistAt (twistAt E κ) i.val.1) = G.eigenvalue (twistAt (twistAt E κ) j.val.1) at eq
  exact (congrArg G.eigenvalue (twistAt_twistAt_eq_product E hk i.property.1.1)).symm.trans
    (eq.trans (congrArg G.eigenvalue (twistAt_twistAt_eq_product E hk j.property.1.1)))

theorem LocalTwistClassData.characterAuxiliary_eigenvalue {I : CurveInvariants} {G : RationalFrickeForms I}
    (T : LocalTwistClassData G) (E : RationalCurve)
    (ξ : DirichletCharacter ℂ (residueClassModulus I E))
    (hm : residueClassModulus I (twistAt E (characterTwistParameter ξ)) ∣ residueClassModulus I E)
    {r : ℕ} (hr : r.Coprime (residueClassModulus I E)) :
    G.eigenvalue (twistAt E (characterTwistParameter ξ * (squarefreePart r : ℤ))) =
      G.eigenvalue (twistAt E (characterAuxiliaryTwistRepresentative (I := I) E ξ (natUnitSquareClass r hr))) := by
  obtain ⟨i, hi, hiC⟩ := exists_positive_seriesIndex_squarefreePart (I := I) E hr
  let j := sectorRepresentative (I := I) E (true,natUnitSquareClass r hr)
  have hC : ellipticColumnSector E i = ellipticColumnSector E j :=
    hiC.trans (sectorRepresentative_sector E (true,natUnitSquareClass r hr)).symm
  have hκ : Squarefree (characterTwistParameter ξ).natAbs := by
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have he := T.auxiliary_eigenvalue_eq E (Int.natAbs_ne_zero.mp hκ.ne_zero) hm (i := i) (j := j) hC
  rw [hi] at he
  exact he

end
end AbcLFunctions

