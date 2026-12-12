import AbcLFunctions.FreyReflectionConductor

namespace AbcLFunctions
open DirichletSide
noncomputable section

variable (F : TateLevelFrickeForms) (t : AbcTriple)
local notation "E" => freyCurve t
local notation "G" => CurveResidueClasses F.bsdInvariants E

private theorem reflection_twist_squarefree (ξ : ProjectionChar G) (C : G) :
    let κ := characterTwistParameter (squareClassDirichletCharacter ξ)
    let j := sectorRepresentative E (true,C)
    SquarefreeTwist (κ * j.val.1) := by
  let χ := squareClassDirichletCharacter ξ
  let κ := characterTwistParameter χ
  let j := sectorRepresentative E (true,C)
  have hs : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs χ]
    exact squarefree_squarefreePart _
  refine ⟨mul_ne_zero (Int.natAbs_ne_zero.mp hs.ne_zero) j.property.1.1, ?_⟩
  rw [Int.natAbs_mul, Nat.squarefree_mul
    (j.property.1.2.2.coprime_dvd_right (characterTwistParameter_abs_dvd_two_conductor E χ)).symm]
  exact ⟨hs,j.property.1.2.1⟩

/-- Odd exponents of the actual normalized elliptic reflection level. -/
theorem frey_reflection_level_odd (ξ : ProjectionChar G) (C : G) {p : ℕ}
    (hp : p.Prime) (ho : p ≠ 2) :
    ((F.paperReflectionClasses E).conductor ξ C).factorization p =
      if p ∣ curveAlgorithmicConductor E then
        (if p ∣ (squareClassDirichletCharacter ξ).conductor then 2 else 1) else 0 := by
  let χ := squareClassDirichletCharacter ξ
  let κ := characterTwistParameter χ
  let j := sectorRepresentative E (true,C)
  let Q := (F.paperReflectionClasses E).conductor ξ C
  have hκ : Squarefree κ.natAbs := by
    rw [show κ.natAbs = _ from characterTwistParameter_natAbs χ]
    exact squarefree_squarefreePart _
  have hκN := characterTwistParameter_abs_dvd_two_conductor E χ
  have hj := Int.natAbs_ne_zero.mpr j.property.1.1
  have hs := reflection_twist_squarefree F t ξ C
  have H := congrArg (fun n : ℕ => n.factorization p) (paperReflectionClasses_conductor_mul_rep F E ξ C)
  change (curveAlgorithmicConductor (twistAt E (κ*j.val.1))).factorization p =
    (Q*j.val.1.natAbs^2).factorization p at H
  rw [Nat.factorization_mul ((F.paperReflectionClasses E).conductor_pos ξ C).ne' (pow_ne_zero 2 hj),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    freyTwist_algorithmicConductor_factorization_odd_general t hs.1 hs.2 hp ho,
    Int.natAbs_mul, Nat.factorization_mul hκ.ne_zero hj, Finsupp.add_apply] at H
  change (if p ∣ t.a*t.b*t.c ∧ ¬p ∣ κ.natAbs*j.val.1.natAbs then 1 else 0) +
    2*(κ.natAbs.factorization p+j.val.1.natAbs.factorization p) =
      Q.factorization p + 2*j.val.1.natAbs.factorization p at H
  have hb : p ∣ curveAlgorithmicConductor E ↔ p ∣ t.a*t.b*t.c := by
    rw [hp.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero _),
      freyCurve_algorithmicConductor_factorization_odd t hp ho]
    split_ifs <;> simp_all
  change Q.factorization p = _
  by_cases h : p ∣ curveAlgorithmicConductor E
  · have hq : p ∣ 2*curveAlgorithmicConductor E := dvd_mul_of_dvd_right h 2
    have hn : ¬p ∣ j.val.1.natAbs := hp.coprime_iff_not_dvd.mp
      (j.property.1.2.2.coprime_dvd_right hq).symm
    have haux := frey_character_conductor_at_bad_prime F t χ hp ho h
    rw [freyTwist_algorithmicConductor_factorization_odd_general t
      (Int.natAbs_ne_zero.mp hκ.ne_zero) hκ hp ho] at haux
    change (if p ∣ t.a*t.b*t.c ∧ ¬p ∣ κ.natAbs then 1 else 0) + 2*κ.natAbs.factorization p =
      (if p ∣ χ.conductor then 2 else 1) at haux
    simp only [hb.mp h, true_and, hp.dvd_mul, hn, or_false] at H
    simp only [hb.mp h, true_and] at haux
    rw [ite_eq_left h]
    change Q.factorization p = (if p ∣ χ.conductor then 2 else 1)
    rw [← haux]
    omega
  · have hn : ¬p ∣ κ.natAbs := fun hd => (hp.dvd_mul.mp (hd.trans hκN)).elim
      (fun h₂ => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h₂)) h
    simp only [mt hb.mpr h, false_and, ite_false, Nat.factorization_eq_zero_of_not_dvd hn,
      zero_add] at H
    rw [ite_eq_right h]
    omega

/-- Uniform exponent at two for the normalized reflection level, sufficient
to absorb its local conductor contribution into an absolute constant. -/
theorem frey_reflection_level_two_le_eight (ξ : ProjectionChar G) (C : G) :
    ((F.paperReflectionClasses E).conductor ξ C).factorization 2 ≤ 8 := by
  let κ := characterTwistParameter (squareClassDirichletCharacter ξ)
  let j := sectorRepresentative E (true,C)
  have hs := reflection_twist_squarefree F t ξ C
  have H := freyTwist_ogg_at_two_le_eight t hs.1 hs.2
  rw [← curveAlgorithmicConductor_factorization _ Nat.prime_two,
    paperReflectionClasses_conductor_mul_rep F E ξ C,
    Nat.factorization_mul ((F.paperReflectionClasses E).conductor_pos ξ C).ne'
      (pow_ne_zero 2 (Int.natAbs_ne_zero.mpr j.property.1.1)), Finsupp.add_apply] at H
  omega

theorem frey_reflection_level_two_le (ξ : ProjectionChar G) (C : G) :
    ((F.paperReflectionClasses E).conductor ξ C).factorization 2 ≤ 12 :=
  (frey_reflection_level_two_le_eight F t ξ C).trans (by decide)

end
end AbcLFunctions
