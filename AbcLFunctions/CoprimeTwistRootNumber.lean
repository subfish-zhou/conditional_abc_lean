import AbcLFunctions.ActualAnalyticMain

/-! The signed discriminant and the omitted local symbols in the coprime root-number formula. -/

namespace AbcLFunctions

open ZMod DirichletSide

noncomputable section

/-- For odd fundamental discriminants this gives the Kronecker symbol at every prime,
including the unramified value at two. -/
def oddDiscriminantLocalSymbol (d : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then χ₈ (d : ZMod 8) else jacobiSym d p

private def localSymbolOnClasses {m q : ℕ} (hq : q ∣ m) (ψ : MulChar (ZMod q) ℤ) :
    ModUnitSquareClass m →* ℤˣ :=
  QuotientGroup.lift (modUnitSquares m) (ψ.toUnitHom.comp (ZMod.unitsMap hq)) (by
    rintro _ ⟨u, rfl⟩
    change (ψ.toUnitHom.comp (ZMod.unitsMap hq)) (u ^ 2) = 1
    rw [map_pow]
    rcases Int.units_eq_one_or ((ψ.toUnitHom.comp (ZMod.unitsMap hq)) u) with h | h
    · rw [h, one_pow]
    · rw [h]
      apply Units.ext
      norm_num)

private theorem localSymbolOnClasses_eval {m q : ℕ} (hq : q ∣ m) (ψ : MulChar (ZMod q) ℤ)
    (u : (ZMod m)ˣ) (d : ℤ) (hu : (u : ZMod m) = (d : ZMod m)) :
    ((localSymbolOnClasses hq ψ (modUnitClass m u) : ℤˣ) : ℤ) = ψ (d : ZMod q) := by
  change (ψ.toUnitHom (ZMod.unitsMap hq u) : ℤ) = _
  rw [MulChar.coe_toUnitHom, ZMod.unitsMap_val, hu]
  change ψ (ZMod.castHom hq (ZMod q) (d : ZMod m)) = _
  rw [map_intCast]

private theorem omittedPrime_dvd_residueClassModulus {I : CurveInvariants} (E : RationalCurve)
    {p : ℕ} (hp : p ∈ (2 * I.conductor E).primeFactors) :
    p ∣ residueClassModulus I E := by
  by_contra h
  have hpr := Nat.prime_of_mem_primeFactors hp
  exact (hpr.coprime_iff_not_dvd.mp ((coprime_residueClassModulus_iff E p).mp
    (hpr.coprime_iff_not_dvd.mpr h))) (Nat.dvd_of_mem_primeFactors hp)

/-- The Kronecker symbols at the omitted primes, as functions on the actual unit square classes. -/
noncomputable def residueLocalRootCharacter {I : CurveInvariants} (E : RationalCurve)
    (C : CurveResidueClasses I E) (p : ℕ) : ℝ :=
  if p = 2 then
    (((localSymbolOnClasses (m := residueClassModulus I E) (dvd_mul_right 8 _) χ₈ C : ℤˣ) : ℤ) : ℝ)
  else if hp : p ∈ (2 * I.conductor E).primeFactors then
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    (((localSymbolOnClasses (omittedPrime_dvd_residueClassModulus E hp) (quadraticChar (ZMod p)) C :
      ℤˣ) : ℤ) : ℝ)
  else 1

private theorem residueLocalRootCharacter_eval {I : CurveInvariants} (E : RationalCurve)
    {p : ℕ} (hp : p ∈ (2 * I.conductor E).primeFactors)
    (u : (ZMod (residueClassModulus I E))ˣ) (d : ℤ)
    (hu : (u : ZMod (residueClassModulus I E)) = (d : ZMod (residueClassModulus I E))) :
    residueLocalRootCharacter E (modUnitClass _ u) p = (oddDiscriminantLocalSymbol d p : ℝ) := by
  unfold residueLocalRootCharacter oddDiscriminantLocalSymbol
  by_cases h : p = 2
  · rw [ite_eq_left h, ite_eq_left h]
    exact congrArg (Int.cast : ℤ → ℝ)
      (localSymbolOnClasses_eval (show 8 ∣ residueClassModulus I E from dvd_mul_right 8 _) χ₈ u d hu)
  · rw [ite_eq_right h, ite_eq_right h, dite_eq_left hp]
    let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [← jacobiSym.legendreSym.to_jacobiSym]
    exact congrArg (Int.cast : ℤ → ℝ)
      (localSymbolOnClasses_eval (omittedPrime_dvd_residueClassModulus E hp) (quadraticChar (ZMod p)) u d hu)

private theorem signedUnit_natAbs {d : ℤ} :
    ((signedUnit (decide (0 < d)) : ℤˣ) : ℤ) * (d.natAbs : ℤ) = d := by
  by_cases hd : 0 < d
  · simp [signedUnit, hd, Int.natAbs_of_nonneg hd.le]
  · simp [signedUnit, hd, Int.ofNat_natAbs_of_nonpos (le_of_not_gt hd)]

private theorem intUnit_natAbs (u : ℤˣ) : (u : ℤ).natAbs = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

private theorem intUnit_sq_eq_one (u : ℤˣ) : (u : ℤ) * (u : ℤ) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- The odd signed discriminant chosen in the paper is congruent to one modulo four.
Multiplying it by the base sign recovers the original parameter. -/
theorem normalizedSectorDiscriminant {I : CurveInvariants} (E : RationalCurve)
    (i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j}) :
    let C := ellipticColumnSector E i
    let δ := modFourSquareClassChar (four_dvd_residueClassModulus I E) C.2
    let D := (δ : ℤ) * (i.val.1.natAbs : ℤ)
    D % 4 = 1 ∧ D.natAbs = i.val.1.natAbs ∧ Int.sign D = (δ : ℤ) ∧
      ((signedUnit C.1 * δ : ℤˣ) : ℤ) * D = i.val.1 := by
  let n := i.val.1.natAbs
  let hm := four_dvd_residueClassModulus I E
  let hnm := coprime_residueClassModulus E i.property.1.2.2
  let u := ZMod.unitOfCoprime n hnm
  let δ := modFourSquareClassChar hm (modUnitClass _ u)
  change ((δ : ℤ) * (n : ℤ)) % 4 = 1 ∧ ((δ : ℤ) * (n : ℤ)).natAbs = n ∧
    Int.sign ((δ : ℤ) * (n : ℤ)) = (δ : ℤ) ∧
    ((signedUnit (decide (0 < i.val.1)) * δ : ℤˣ) : ℤ) * ((δ : ℤ) * (n : ℤ)) = i.val.1
  have hδ : (δ : ℤ) = χ₄ (n : ZMod 4) := by
    dsimp only [δ, u]
    rw [modFourSquareClassChar_apply, MulChar.coe_toUnitHom, ZMod.unitsMap_val,
      ZMod.coe_unitOfCoprime]
    change χ₄ (ZMod.castHom hm (ZMod 4) (n : ZMod (residueClassModulus I E))) = _
    rw [map_natCast]
  have hn₂ : n % 2 = 1 := by
    exact Nat.odd_iff.mp (Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp i.property.1.2.2).1)
  have hδ' : (δ : ℤ) = if n % 4 = 1 then 1 else -1 := by
    rw [hδ, χ₄_nat_eq_if_mod_four, hn₂]
    simp
  have hpos : 0 < (n : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr i.property.1.1)
  refine ⟨?_, by rw [Int.natAbs_mul, intUnit_natAbs, Int.natAbs_natCast, one_mul], ?_, ?_⟩
  · by_cases h : n % 4 = 1
    · rw [hδ', ite_eq_left h, one_mul]
      exact_mod_cast h
    · have hn₄ : n % 4 = 3 := by omega
      rw [hδ', ite_eq_right h, neg_one_mul]
      have hn₄' : (n : ℤ) % 4 = 3 := by exact_mod_cast hn₄
      omega
  · rcases Int.units_eq_one_or δ with h | h
    · simp [h, Int.sign_eq_one_of_pos hpos]
    · simp [h, Int.sign_eq_neg_one_of_neg (neg_neg_of_pos hpos)]
  · rw [Units.val_mul, mul_assoc, ← mul_assoc (δ : ℤ), intUnit_sq_eq_one, one_mul]
    exact signedUnit_natAbs

/-- All the omitted symbols of the normalized signed discriminant are obtained
by translating the unsigned sector by the mod-four sign. -/
theorem normalizedSectorDiscriminant_symbols {I : CurveInvariants} (E : RationalCurve)
    (i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j})
    {p : ℕ} (hp : p ∈ (2 * I.conductor E).primeFactors) :
    let C := ellipticColumnSector E i
    let δ := modFourSquareClassChar (four_dvd_residueClassModulus I E) C.2
    residueLocalRootCharacter E (integerUnitSquareClass (residueClassModulus I E) δ * C.2) p =
      (oddDiscriminantLocalSymbol ((δ : ℤ) * (i.val.1.natAbs : ℤ)) p : ℝ) := by
  let m := residueClassModulus I E
  let n := i.val.1.natAbs
  let u := ZMod.unitOfCoprime n (coprime_residueClassModulus E i.property.1.2.2)
  let δ := modFourSquareClassChar (four_dvd_residueClassModulus I E) (modUnitClass m u)
  let t := Units.map (Int.castRingHom (ZMod m)).toMonoidHom δ * u
  have ht : (t : ZMod m) = (Int.cast ((δ : ℤ) * (n : ℤ)) : ZMod m) := by
    change (↑(Units.map (Int.castRingHom (ZMod m)).toMonoidHom δ) : ZMod m) *
      (u : ZMod m) = _
    rw [Units.coe_map, ZMod.coe_unitOfCoprime]
    change ((δ : ℤ) : ZMod m) * (n : ZMod m) = _
    rw [Int.cast_mul, Int.cast_natCast]
  have he : modUnitClass m t = integerUnitSquareClass m δ * modUnitClass m u := by
    change modUnitClass m (Units.map (Int.castRingHom (ZMod m)).toMonoidHom δ * u) = _
    rw [map_mul]
    rfl
  change residueLocalRootCharacter E (integerUnitSquareClass m δ * modUnitClass m u) p =
    (oddDiscriminantLocalSymbol ((δ : ℤ) * (n : ℤ)) p : ℝ)
  rw [← he]
  exact residueLocalRootCharacter_eval E hp t _ ht

private def residueRootBaseCurve (E : RationalCurve) (t : ℤˣ) : RationalCurve :=
  if t = 1 then E else twistAt E (-1)

private theorem residueRootBaseCurve_conductor (F : TateLevelFrickeForms) (E : RationalCurve) (t : ℤˣ) :
    F.bsdInvariants.conductor (residueRootBaseCurve E t) = residueTwistConductor F.bsdInvariants E t := by
  unfold residueRootBaseCurve residueTwistConductor
  split_ifs
  · rfl
  · rw [twistAt_of_ne_zero _ (by decide)]

private theorem residueRootBaseCurve_support (F : TateLevelFrickeForms) (E : RationalCurve) (t : ℤˣ) :
    (F.bsdInvariants.conductor (residueRootBaseCurve E t)).primeFactors ⊆
      (2 * F.bsdInvariants.conductor E).primeFactors := by
  let I := F.bsdInvariants
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  apply hprime.mem_primeFactors _ (mul_ne_zero (by decide) (I.conductor_pos E).ne')
  by_cases ht : t = 1
  · exact (Nat.dvd_of_mem_primeFactors (by simpa [residueRootBaseCurve, ht] using hp)).trans (dvd_mul_left _ _)
  by_contra hpN
  obtain ⟨v, hv⟩ := rationalPlacePrime_cover p hprime
  have hv₂ : rationalPlacePrime v ≠ 2 := by
    rw [hv]
    exact fun h => hpN (h.symm ▸ dvd_mul_right 2 (I.conductor E))
  have hgood := rationalPlaceGoodAt_of_algorithmicConductor_dvd (I := I) E (F.conductor_dvd_twice E) v
    (by rw [hv]; exact hprime.coprime_iff_not_dvd.mpr hpN)
  have h := curveOggExponent_twistAt_at_good_odd E (d := -1) (by decide) (by change Squarefree (1 : ℕ); simp) v hv₂ hgood
  rw [← curveAlgorithmicConductor_factorization _ (rationalPlacePrime_prime v), hv] at h
  have hzero : (I.conductor (residueRootBaseCurve E t)).factorization p = 0 := by
    change (curveAlgorithmicConductor (residueRootBaseCurve E t)).factorization p = 0
    simpa [residueRootBaseCurve, ht] using h
  exact (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hp).2.2
    (Nat.dvd_of_mem_primeFactors hp) |>.ne' hzero

private theorem residueRootBaseCurve_coprime (F : TateLevelFrickeForms) (E : RationalCurve)
    (t : ℤˣ) {n : ℕ} (hn : n.Coprime (2 * F.bsdInvariants.conductor E)) :
    n.Coprime (2 * F.bsdInvariants.conductor (residueRootBaseCurve E t)) := by
  refine Nat.Coprime.mul_right (Nat.coprime_mul_iff_right.mp hn).1 ?_
  by_contra h
  obtain ⟨p, hp, hpn, hpV⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have hpB := residueRootBaseCurve_support F E t
    (hp.mem_primeFactors hpV (F.bsdInvariants.conductor_pos _).ne')
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hpn, Nat.dvd_of_mem_primeFactors hpB⟩) hn

private theorem residueRootBaseCurve_twist (E : RationalCurve) (t : ℤˣ) {D : ℤ} (hD : D ≠ 0) :
    twistAt (residueRootBaseCurve E t) D = twistAt E ((t : ℤ) * D) := by
  rcases Int.units_eq_one_or t with rfl | rfl
  · simp [residueRootBaseCurve]
  · have ht : (-1 : ℤˣ) ≠ 1 := by decide
    rw [residueRootBaseCurve, ite_eq_right ht]
    have hm : ((-1 : ℤˣ) : ℤ) * D ≠ 0 := by simpa using hD
    rw [twistAt_of_ne_zero _ hD, twistAt_of_ne_zero _ (show (-1 : ℤ) ≠ 0 by decide),
      twistAt_of_ne_zero _ hm]
    apply Subtype.ext
    change completedSquareTwist (completedSquareTwist E.val ((-1 : ℤ) : ℚ)) (D : ℚ) =
      completedSquareTwist E.val ((((-1 : ℤˣ) : ℤ) * D : ℤ) : ℚ)
    rw [completedSquareTwist_twice _ _ _ (by decide), Int.cast_mul]
    congr 1
    simp

private theorem frickeRootNumber_re (F : TateLevelFrickeForms) (E : RationalCurve) :
    (((-F.eigenvalue E).re : ℝ) : ℂ) = -F.eigenvalue E := by
  let _ : NeZero (curveAlgorithmicConductor E) := ⟨curveAlgorithmicConductor_ne_zero E⟩
  have h := sq_frickeEigenvalue_eq_one (F.form E) (F.eigenvalue E) (F.fricke_eq E)
    (by rw [F.coeff_eq, rationalLFunction_coeff_one, Int.cast_one])
  have hm : (F.eigenvalue E - 1) * (F.eigenvalue E + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hm with h₁ | h₂
  · rw [sub_eq_zero.mp h₁]
    norm_num
  · rw [eq_neg_of_add_eq_zero_left h₂]
    norm_num

/-- The customary Fricke twist identity for an odd fundamental discriminant coprime to the
level. The product represents the quadratic discriminant character evaluated at the conductor,
and the sign represents its value at minus one. -/
def CoprimeNormalizedFrickeTwist (F : TateLevelFrickeForms) : Prop :=
  ∀ E : RationalCurve, ∀ D : ℤ, D % 4 = 1 → Squarefree D.natAbs →
    D.natAbs.Coprime (2 * F.bsdInvariants.conductor E) →
    -F.eigenvalue (twistAt E D) =
      (-F.eigenvalue E) * (Int.sign D : ℂ) *
        ∏ p ∈ (F.bsdInvariants.conductor E).primeFactors,
          (oddDiscriminantLocalSymbol D p : ℂ) ^ (F.bsdInvariants.conductor E).factorization p

/-- The coprime Fricke twist identity for odd normalized discriminants supplies the classwise
paper formula, with actual base root numbers and actual local symbols, including at two. -/
def LocalTwistClassData.ofCoprimeNormalizedFrickeTwist (F : TateLevelFrickeForms)
    (hF : CoprimeNormalizedFrickeTwist F) : LocalTwistClassData F.bsdFrickeForms where
  baseRootNumber E t := (-F.eigenvalue (residueRootBaseCurve E t)).re
  character := residueLocalRootCharacter
  rootNumber E i := by
    let I := F.bsdInvariants
    let C := ellipticColumnSector (I := I) E i
    let δ := modFourSquareClassChar (four_dvd_residueClassModulus I E) C.2
    let D := (δ : ℤ) * (i.val.1.natAbs : ℤ)
    let t := signedUnit C.1 * δ
    let V := residueRootBaseCurve E t
    obtain ⟨hmod, habs, hsign, hi⟩ := normalizedSectorDiscriminant (I := I) E i
    change D % 4 = 1 at hmod
    change D.natAbs = i.val.1.natAbs at habs
    change Int.sign D = (δ : ℤ) at hsign
    change (t : ℤ) * D = i.val.1 at hi
    have hD : D ≠ 0 := Int.natAbs_ne_zero.mp (habs ▸ Int.natAbs_ne_zero.mpr i.property.1.1)
    have h := hF V D hmod (habs.symm ▸ i.property.1.2.1)
      (habs.symm ▸ residueRootBaseCurve_coprime F E t i.property.1.2.2)
    rw [show twistAt V D = twistAt E i.val.1 from (residueRootBaseCurve_twist E t hD).trans
      (congrArg (twistAt E) hi), hsign] at h
    let W := I.conductor V
    have hprod :
        (∏ p ∈ W.primeFactors, (oddDiscriminantLocalSymbol D p : ℂ) ^ W.factorization p) =
        ∏ p ∈ (2 * I.conductor E).primeFactors,
          ((residueLocalRootCharacter E (integerUnitSquareClass (residueClassModulus I E) δ * C.2) p : ℝ) : ℂ)
            ^ W.factorization p := by
      calc
        _ = ∏ p ∈ (2 * I.conductor E).primeFactors,
          (oddDiscriminantLocalSymbol D p : ℂ) ^ W.factorization p := by
            apply Finset.prod_subset (residueRootBaseCurve_support F E t)
            intro p _ hp
            rw [Nat.factorization_eq_zero_of_not_dvd (fun h => hp
              ((Nat.prime_of_mem_primeFactors (by assumption)).mem_primeFactors h (I.conductor_pos V).ne')), pow_zero]
        _ = _ := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [normalizedSectorDiscriminant_symbols E i hp, Complex.ofReal_intCast]
    change -F.eigenvalue (twistAt E i.val.1) = _
    rw [h, hprod]
    change _ = ((rootNumberByClass _ _ _ _ _ _ C : ℝ) : ℂ)
    unfold rootNumberByClass
    push_cast
    rw [frickeRootNumber_re, ← residueRootBaseCurve_conductor]

end

end AbcLFunctions
