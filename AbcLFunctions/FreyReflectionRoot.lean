import AbcLFunctions.FreyCharacterRamification
import AbcLFunctions.FreyDyadicTwistSign
import AbcLFunctions.FrickeTwistTheorem

namespace AbcLFunctions
open DirichletSide ZMod
noncomputable section

private theorem component_unitsMap {m p q : ℕ} (hq : q ∣ m) (hpq : ¬ p ∣ q)
    {u : (ZMod m)ˣ} (hu : u ∈ (ZMod.unitsMap (Nat.ordCompl_dvd m p)).ker) :
    ZMod.unitsMap hq u = 1 := by
  have hd := Nat.dvd_ordCompl_of_dvd_not_dvd hq hpq
  rw [← ZMod.unitsMap_comp hd (Nat.ordCompl_dvd m p), MonoidHom.comp_apply,
    show ZMod.unitsMap (Nat.ordCompl_dvd m p) u = 1 from hu, map_one]

private theorem component_modFour {m p : ℕ} (hm : 4 ∣ m) (hp : p.Prime) (hp₂ : p ≠ 2)
    {h : UnitSquareClass m} (hh : h ∈ primeComponentClasses m p) :
    modFourSquareClassChar hm h = 1 := by
  obtain ⟨u,hu,rfl⟩ := hh
  change χ₄.toUnitHom (ZMod.unitsMap hm u) = 1
  rw [component_unitsMap hm (show ¬p ∣ 4 from hp.coprime_iff_not_dvd.mp
    (((Nat.coprime_primes hp Nat.prime_two).mpr hp₂).pow_right 2)) hu, map_one]

private theorem intUnit_real_sq (u : ℤˣ) : ((u : ℤ) : ℝ)^2 = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

private theorem residueLocalRootCharacter_sq {I : CurveInvariants} (E : RationalCurve)
    (C : CurveResidueClasses I E) (q : ℕ) : (residueLocalRootCharacter E C q)^2 = 1 := by
  unfold residueLocalRootCharacter
  split_ifs <;> first | exact intUnit_real_sq _ | norm_num

private theorem residueLocalRootCharacter_component {I : CurveInvariants} (E : RationalCurve)
    {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    {h : CurveResidueClasses I E} (hh : h ∈ primeComponentClasses _ p)
    (C : CurveResidueClasses I E) {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) :
    residueLocalRootCharacter E (h * C) q = residueLocalRootCharacter E C q := by
  obtain ⟨u,hu,rfl⟩ := hh
  unfold residueLocalRootCharacter
  split_ifs with he hbad
  · erw [map_mul]
    have h8 := component_unitsMap (show 8 ∣ residueClassModulus I E from dvd_mul_right 8 _)
      (show ¬p ∣ 8 from hp.coprime_iff_not_dvd.mp
        (((Nat.coprime_primes hp Nat.prime_two).mpr hp₂).pow_right 3)) hu
    change ((↑(χ₈.toUnitHom (ZMod.unitsMap _ u) * _) : ℤ) : ℝ) = _
    rw [h8, map_one, one_mul]
  · dsimp only
    erw [map_mul]
    have hn := (Nat.prime_dvd_prime_iff_eq hp hq).not.mpr (Ne.symm hqp)
    let _ : Fact q.Prime := ⟨hq⟩
    change ((↑((quadraticChar (ZMod q)).toUnitHom (ZMod.unitsMap _ u) * _) : ℤ) : ℝ) = _
    rw [component_unitsMap _ hn hu, map_one, one_mul]
  · rfl

private theorem frey_root_of_class (F : TateLevelFrickeForms) (t : AbcTriple)
    {κ : ℤ} (hκ : SquarefreeTwist κ) (hS : κ.natAbs ∣ 2 * curveAlgorithmicConductor (freyCurve t))
    (C : CurveResidueClasses F.bsdInvariants (freyCurve t)) :
    let I := F.bsdInvariants
    let E := freyCurve t
    let i := sectorRepresentative (I := I) E (true,C)
    let δ := modFourSquareClassChar (four_dvd_residueClassModulus I E) C
    let V := twistAt E (κ * (δ : ℤ))
    (-F.eigenvalue (twistAt E (κ * i.val.1))) =
      (-F.eigenvalue V) * ((δ : ℤ) : ℂ) *
        ∏ q ∈ (I.conductor V).primeFactors,
          ((residueLocalRootCharacter (I := I) E
            (integerUnitSquareClass (residueClassModulus I E) δ * C) q : ℝ) : ℂ) ^
              (I.conductor V).factorization q := by
  let I := F.bsdInvariants
  let E := freyCurve t
  let i := sectorRepresentative (I := I) E (true,C)
  have hi := sectorRepresentative_sector (I := I) E (true,C)
  change ellipticColumnSector E i = (true,C) at hi
  let δ := modFourSquareClassChar (four_dvd_residueClassModulus I E) C
  let D := (δ : ℤ) * (i.val.1.natAbs : ℤ)
  let V := twistAt E (κ * (δ : ℤ))
  have hδ : (δ : ℤ) = jacobiSym (-1) i.val.1.natAbs := by
    have hc := congrArg Prod.snd hi
    change modUnitClass _ (ZMod.unitOfCoprime i.val.1.natAbs _) = C at hc
    dsimp only [δ]
    rw [← hc, modFourSquareClassChar_jacobi]
  have hn := normalizedSectorDiscriminant (I := I) E i
  rw [hi] at hn
  change D % 4 = 1 ∧ D.natAbs = i.val.1.natAbs ∧ Int.sign D = (δ : ℤ) ∧
      ((signedUnit true * δ : ℤˣ) : ℤ) * D = i.val.1 at hn
  obtain ⟨hmod,ha,hsign,hprod⟩ := hn
  have hD := Int.natAbs_ne_zero.mp (ha ▸ Int.natAbs_ne_zero.mpr i.property.1.1)
  have hκδ : κ * (δ : ℤ) ≠ 0 := mul_ne_zero hκ.1 δ.ne_zero
  have hVD : twistAt V D = twistAt E (κ * i.val.1) := by
    rw [show V = _ from rfl, twistAt_twistAt_eq_product _ hκδ hD, mul_assoc]
    exact congrArg (fun x => twistAt E (κ*x)) (by simpa [signedUnit] using hprod)
  have hcop : i.val.1.natAbs.Coprime (2 * I.conductor V) := by
    change i.val.1.natAbs.Coprime (2 * curveAlgorithmicConductor (twistAt (freyCurve t) (κ * (δ : ℤ))))
    rw [hδ]
    exact freyDyadicTwistSign_coprime t hκ hS i.property.1.2.2
  have hr := F.coprimeNormalizedFrickeTwist V D hmod (ha ▸ i.property.1.2.1) (ha ▸ hcop)
  rw [hVD,hsign] at hr
  apply hr.trans
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hδa : (κ * (δ : ℤ)).natAbs = κ.natAbs := by
    rcases Int.units_eq_one_or δ with h | h <;> simp [h]
  have hV := frey_auxiliary_conductor_dvd t (d := κ * (δ : ℤ))
    ⟨hκδ, hδa ▸ hκ.2⟩ (hδa ▸ hS)
  have hprime := Nat.prime_of_mem_primeFactors hq
  have hqdiv : q ∣ 2 * I.conductor E := by
    have hd := (Nat.dvd_of_mem_primeFactors hq).trans hV
    rcases hprime.dvd_mul.mp hd with hd | hd
    · rcases hprime.dvd_mul.mp hd with hd | hd
      · exact (hprime.dvd_of_dvd_pow hd).trans (dvd_mul_right 2 _)
      · exact hd.trans (dvd_mul_left _ _)
    · exact hd.trans (hδa ▸ hS)
  have hloc := normalizedSectorDiscriminant_symbols (I := I) E i
    (hprime.mem_primeFactors hqdiv (mul_ne_zero (by decide) (I.conductor_pos E).ne'))
  rw [hi] at hloc
  change residueLocalRootCharacter (I := I) E (integerUnitSquareClass _ δ * C) q =
    (oddDiscriminantLocalSymbol D q : ℝ) at hloc
  rw [hloc, Complex.ofReal_intCast]

/-- In a ramified auxiliary row, translating the class only at the odd prime
`p` preserves the actual Fricke eigenvalue of the chosen twist. -/
theorem frey_character_eigenvalue_primeComponent (F : TateLevelFrickeForms) (t : AbcTriple)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
    {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hξ : p ∣ ξ.conductor)
    {h : CurveResidueClasses F.bsdInvariants (freyCurve t)} (hh : h ∈ primeComponentClasses _ p)
    (C : CurveResidueClasses F.bsdInvariants (freyCurve t)) :
    F.eigenvalue (twistAt (freyCurve t) (characterAuxiliaryTwistRepresentative _ ξ (h*C))) =
      F.eigenvalue (twistAt (freyCurve t) (characterAuxiliaryTwistRepresentative _ ξ C)) := by
  let I := F.bsdInvariants
  let E := freyCurve t
  let κ := characterTwistParameter ξ
  let δ := modFourSquareClassChar (four_dvd_residueClassModulus I E) C
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]
    exact squarefree_squarefreePart _
  have hk : SquarefreeTwist κ := ⟨Int.natAbs_ne_zero.mp hs.ne_zero, hs⟩
  have hS : κ.natAbs ∣ 2 * curveAlgorithmicConductor E :=
    characterTwistParameter_abs_dvd_two_conductor (I := I) E ξ
  have hδ := component_modFour (four_dvd_residueClassModulus I E) hp hp₂ hh
  have hleft := frey_root_of_class F t hk hS (h*C)
  have hright := frey_root_of_class F t hk hS C
  dsimp only at hleft hright
  rw [map_mul, hδ, one_mul] at hleft
  apply neg_injective
  refine hleft.trans (Eq.trans ?_ hright.symm)
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  let A := integerUnitSquareClass (residueClassModulus I E) δ
  change ((residueLocalRootCharacter (I := I) E (A * (h*C)) q : ℝ) : ℂ)^_ = _
  rw [mul_left_comm A h C]
  by_cases hqp : q = p
  · subst q
    have hκp : p ∣ κ.natAbs := by
      rw [hp.dvd_iff_one_le_factorization hs.ne_zero,
        show κ.natAbs.factorization p = ξ.conductor.factorization p from
          characterTwistParameter_odd_factorization E ξ hp hp₂]
      exact hp.factorization_pos_of_dvd ξ.conductor_ne_zero hξ
    have ha : (κ * (δ : ℤ)).natAbs = κ.natAbs := by
      rcases Int.units_eq_one_or δ with h | h <;> simp [h]
    have he := freyTwist_algorithmicConductor_factorization_odd_general t
      (mul_ne_zero hk.1 δ.ne_zero) (ha ▸ hs) hp hp₂
    rw [ha] at he
    have h1 : κ.natAbs.factorization p = 1 :=
      le_antisymm (hs.natFactorization_le_one p) (hp.factorization_pos_of_dvd hs.ne_zero hκp)
    simp only [hκp, not_true_eq_false, and_false, ite_false, zero_add, h1, mul_one] at he
    change ((residueLocalRootCharacter (I := I) E (h * (A*C)) p : ℝ) : ℂ) ^
        (curveAlgorithmicConductor (twistAt E (κ * (δ : ℤ)))).factorization p =
      ((residueLocalRootCharacter (I := I) E (A*C) p : ℝ) : ℂ) ^
        (curveAlgorithmicConductor (twistAt E (κ * (δ : ℤ)))).factorization p
    rw [he, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      residueLocalRootCharacter_sq, residueLocalRootCharacter_sq]
  · rw [residueLocalRootCharacter_component E hp hp₂ hh _ (Nat.prime_of_mem_primeFactors hq) hqp]

end
end AbcLFunctions
