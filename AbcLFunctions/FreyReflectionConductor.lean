import AbcLFunctions.FreyCharacterRamification
import AbcLFunctions.FreyConductorPadic
import AbcLFunctions.PaperMain

namespace AbcLFunctions
open DirichletSide
noncomputable section

/-- For admissible positive twists, the level remaining after the square of the
variable parameter is removed depends only on its residue modulo eight.
The fixed auxiliary squarefree parameter may be even. -/
theorem frey_auxiliary_conductor_mul_sq_eq (t : AbcTriple) {κ a b : ℤ}
    (hκ : SquarefreeTwist κ) (hs : κ.natAbs ∣ 2 * curveAlgorithmicConductor (freyCurve t))
    (ha : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) a)
    (hb : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) b)
    (hab : a ≡ b [ZMOD 8]) :
    curveAlgorithmicConductor (twistAt (freyCurve t) (κ*a)) * b.natAbs^2 =
      curveAlgorithmicConductor (twistAt (freyCurve t) (κ*b)) * a.natAbs^2 := by
  have sf {d : ℤ} (hd : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) d) :
      Squarefree (κ*d).natAbs := by
    rw [Int.natAbs_mul, Nat.squarefree_mul (hd.2.2.coprime_dvd_right hs).symm]
    exact ⟨hκ.2, hd.2.1⟩
  have unitAt {q : ℕ} (hq : q.Prime) (hqN : q ∣ 2 * curveAlgorithmicConductor (freyCurve t))
      {d : ℤ} (hd : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) d) :
      ¬q ∣ d.natAbs := hq.coprime_iff_not_dvd.mp (hd.2.2.coprime_dvd_right hqN).symm
  have htwo := dvd_mul_right 2 (curveAlgorithmicConductor (freyCurve t))
  have hNa := curveAlgorithmicConductor_ne_zero (twistAt (freyCurve t) (κ*a))
  have hNb := curveAlgorithmicConductor_ne_zero (twistAt (freyCurve t) (κ*b))
  have ha₀ := Int.natAbs_ne_zero.mpr ha.1
  have hb₀ := Int.natAbs_ne_zero.mpr hb.1
  apply Nat.factorization_inj (mul_ne_zero hNa (pow_ne_zero 2 hb₀))
    (mul_ne_zero hNb (pow_ne_zero 2 ha₀))
  ext q
  rw [Nat.factorization_mul hNa (pow_ne_zero 2 hb₀), Nat.factorization_mul hNb (pow_ne_zero 2 ha₀),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hq : q.Prime
  · by_cases hq₂ : q = 2
    · subst q
      simp only [Nat.factorization_eq_zero_of_not_dvd (unitAt Nat.prime_two htwo ha),
        Nat.factorization_eq_zero_of_not_dvd (unitAt Nat.prime_two htwo hb), mul_zero, add_zero,
        curveAlgorithmicConductor_factorization _ Nat.prime_two]
      by_cases he : (2 : ℤ) ∣ κ
      · rw [freyTwist_ogg_at_two_even t (mul_ne_zero hκ.1 ha.1) (sf ha) (dvd_mul_of_dvd_left he _),
          freyTwist_ogg_at_two_even t (mul_ne_zero hκ.1 hb.1) (sf hb) (dvd_mul_of_dvd_left he _)]
      · apply freyTwist_ogg_at_two_eq_of_modEq t (mul_ne_zero hκ.1 ha.1)
          (mul_ne_zero hκ.1 hb.1) (hab.mul_left κ)
        intro h
        rcases (Int.prime_two.dvd_mul.mp h) with hk | hd
        · exact he hk
        · exact unitAt Nat.prime_two htwo hb (Int.natCast_dvd.mp hd)
    · have hdvd : (q ∣ t.a*t.b*t.c ∧ ¬q ∣ (κ*a).natAbs) ↔
            (q ∣ t.a*t.b*t.c ∧ ¬q ∣ (κ*b).natAbs) := by
        by_cases h : q ∣ t.a*t.b*t.c
        · have hqN : q ∣ curveAlgorithmicConductor (freyCurve t) := by
            apply (hq.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero _)).mpr
            simp [freyCurve_algorithmicConductor_factorization_odd t hq hq₂, h]
          have hqN' := dvd_mul_of_dvd_right hqN 2
          simp only [Int.natAbs_mul, hq.dvd_mul, unitAt hq hqN' ha, unitAt hq hqN' hb]
        · simp [h]
      rw [freyTwist_algorithmicConductor_factorization_odd_general t (mul_ne_zero hκ.1 ha.1)
        (sf ha) hq hq₂, freyTwist_algorithmicConductor_factorization_odd_general t
        (mul_ne_zero hκ.1 hb.1) (sf hb) hq hq₂, if_congr hdvd rfl rfl]
      simp only [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr hκ.1) ha₀,
        Nat.factorization_mul (Int.natAbs_ne_zero.mpr hκ.1) hb₀, Finsupp.add_apply]
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

/-- Evaluate the level used by the actual reflection on its positive prime representative. -/
theorem paperReflectionClasses_conductor_mul_rep (F : TateLevelFrickeForms) (E : RationalCurve)
    (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
    (C : CurveResidueClasses F.bsdInvariants E) :
    let j := sectorRepresentative E (true,C)
    curveAlgorithmicConductor (twistAt E (characterTwistParameter (squareClassDirichletCharacter ξ)
        * j.val.1)) = (F.paperReflectionClasses E).conductor ξ C * j.val.1.natAbs^2 := by
  let j := sectorRepresentative (I := F.bsdInvariants) E (true,C)
  let n := j.val.1.natAbs
  have hn : Squarefree n := j.property.1.2.1
  have hsf : squarefreePart n = n := by
    apply Nat.factorization_inj (squarefree_squarefreePart _).ne_zero hn.ne_zero
    ext p
    rw [factorization_squarefreePart hn.ne_zero, Nat.mod_eq_of_lt (by have := hn.natFactorization_le_one p; omega)]
  have hpos : 0 < j.val.1 := of_decide_eq_true (congrArg Prod.fst (sectorRepresentative_sector E (true,C)))
  have hnZ : (n : ℤ) = j.val.1 := Int.natAbs_of_nonneg hpos.le
  let r : CurveColumnIndex F.bsdInvariants E :=
    ⟨n,coprime_residueClassModulus E j.property.1.2.2⟩
  have hc : curveColumnClass r = C := congrArg Prod.snd (sectorRepresentative_sector E (true,C))
  have H := ((F.paperReflectionClasses E).identification ξ r).1
  change curveAlgorithmicConductor (twistAt E (_ * (squarefreePart n : ℤ))) =
    (F.paperReflectionClasses E).conductor ξ (curveColumnClass r) * (squarefreePart n)^2 at H
  rw [hsf, hnZ, hc] at H
  exact H

/-- Positive classes with the same residue modulo eight have the same
normalized conductor in the Frey reflection matrix. -/
theorem frey_paperReflectionClasses_conductor_eq_of_modEq (F : TateLevelFrickeForms)
    (t : AbcTriple) (ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
    (C C' : CurveResidueClasses F.bsdInvariants (freyCurve t))
    (h : (sectorRepresentative (freyCurve t) (true,C)).val.1.natAbs ≡
      (sectorRepresentative (freyCurve t) (true,C')).val.1.natAbs [MOD 8]) :
    (F.paperReflectionClasses (freyCurve t)).conductor ξ C =
      (F.paperReflectionClasses (freyCurve t)).conductor ξ C' := by
  let E := freyCurve t
  let χ := squareClassDirichletCharacter ξ
  let κ := characterTwistParameter χ
  let rep (B : CurveResidueClasses F.bsdInvariants E) :=
    sectorRepresentative (I := F.bsdInvariants) E (true,B)
  have hpos (B : CurveResidueClasses F.bsdInvariants E) : 0 < (rep B).val.1 :=
    of_decide_eq_true (congrArg Prod.fst (sectorRepresentative_sector E (true,B)))
  have hm : (rep C).val.1 ≡ (rep C').val.1 [ZMOD 8] := by
    have hh : ((rep C).val.1.natAbs : ℤ) ≡ ((rep C').val.1.natAbs : ℤ) [ZMOD 8] :=
      Int.natCast_modEq_iff.mpr h
    simpa only [Int.natAbs_of_nonneg (hpos C).le, Int.natAbs_of_nonneg (hpos C').le] using hh
  have hs : Squarefree κ.natAbs := by
    change Squarefree (characterTwistParameter χ).natAbs
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have he := frey_auxiliary_conductor_mul_sq_eq t ⟨Int.natAbs_ne_zero.mp hs.ne_zero,hs⟩
    (characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) E χ)
    (rep C).property.1 (rep C').property.1 hm
  change curveAlgorithmicConductor (twistAt E (κ * (rep C).val.1)) * (rep C').val.1.natAbs^2 =
    curveAlgorithmicConductor (twistAt E (κ * (rep C').val.1)) * (rep C).val.1.natAbs^2 at he
  rw [paperReflectionClasses_conductor_mul_rep F E ξ C,
    paperReflectionClasses_conductor_mul_rep F E ξ C'] at he
  have hcancel : 0 < (rep C).val.1.natAbs^2 * (rep C').val.1.natAbs^2 :=
    mul_pos (pow_pos (Int.natAbs_pos.mpr (hpos C).ne') _) (pow_pos (Int.natAbs_pos.mpr (hpos C').ne') _)
  apply Nat.eq_of_mul_eq_mul_right hcancel
  calc
    _ = _ := (mul_assoc _ _ _).symm
    _ = _ := he
    _ = _ := by ac_rfl

end
end AbcLFunctions
