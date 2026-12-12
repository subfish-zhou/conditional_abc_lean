import AbcLFunctions.FreyAuxiliaryConductor
import AbcLFunctions.ReflectionConductorSupport

namespace AbcLFunctions
open DirichletSide Finset

/-- Every odd prime occurs at most once in the conductor of a character
of the paper's square-class modulus. -/
theorem character_odd_conductor_exponent_le_one {I : CurveInvariants} (E : RationalCurve)
    (ξ : DirichletCharacter ℂ (residueClassModulus I E)) {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    ξ.conductor.factorization p ≤ 1 := by
  let s := (I.conductor E).primeFactors.erase 2
  let b := ∏ q ∈ s,q
  have hs : Squarefree b := (Nat.squarefree_prod_primeFactors (I.conductor E)).squarefree_of_dvd
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p) (Finset.erase_subset ..))
  have h := (Nat.factorization_le_iff_dvd ξ.conductor_ne_zero (residueClassModulus_pos I E).ne').mpr
    ξ.conductor_dvd_level p
  have h8 : ¬p ∣ 8 := (hp.coprime_iff_not_dvd.mp
    (show p.Coprime 8 from ((Nat.coprime_primes hp Nat.prime_two).mpr h₂).pow_right 3))
  change ξ.conductor.factorization p ≤ (8*b).factorization p at h
  rw [Nat.factorization_mul (by decide : (8:ℕ) ≠ 0) hs.ne_zero,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h8,zero_add] at h
  exact h.trans (hs.natFactorization_le_one p)

/-- At odd primes the signed squarefree parameter and the primitive character
conductor have exactly the same exponent. -/
theorem characterTwistParameter_odd_factorization {I : CurveInvariants} (E : RationalCurve)
    (ξ : DirichletCharacter ℂ (residueClassModulus I E)) {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (characterTwistParameter ξ).natAbs.factorization p = ξ.conductor.factorization p := by
  rw [characterTwistParameter_natAbs,factorization_squarefreePart ξ.conductor_ne_zero,
    Nat.mod_eq_of_lt (by have := character_odd_conductor_exponent_le_one E ξ hp h₂; omega)]

/-- At an odd bad prime of the Frey curve the auxiliary character raises the
elliptic conductor exponent from one to two exactly when it is ramified. -/
theorem frey_character_conductor_at_bad_prime (F : TateLevelFrickeForms) (t : AbcTriple)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
    {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hbad : p ∣ curveAlgorithmicConductor (freyCurve t)) :
    (curveAlgorithmicConductor (twistAt (freyCurve t) (characterTwistParameter ξ))).factorization p =
      if p ∣ ξ.conductor then 2 else 1 := by
  let κ := characterTwistParameter ξ
  have hs : Squarefree κ.natAbs := by rw [show κ.natAbs = _ from characterTwistParameter_natAbs ξ]; exact squarefree_squarefreePart _
  have he := characterTwistParameter_odd_factorization (freyCurve t) ξ hp h₂
  change κ.natAbs.factorization p = ξ.conductor.factorization p at he
  have hdiv : p ∣ κ.natAbs ↔ p ∣ ξ.conductor := by
    rw [hp.dvd_iff_one_le_factorization hs.ne_zero,hp.dvd_iff_one_le_factorization ξ.conductor_ne_zero]
    exact he ▸ Iff.rfl
  have habc : p ∣ t.a*t.b*t.c := by
    have h := hp.factorization_pos_of_dvd (curveAlgorithmicConductor_ne_zero _) hbad
    rw [freyCurve_algorithmicConductor_factorization_odd t hp h₂] at h
    split_ifs at h with H
    · exact H
    · omega
  rw [freyTwist_algorithmicConductor_factorization_odd_general t (Int.natAbs_ne_zero.mp hs.ne_zero) hs hp h₂]
  change (if p ∣ t.a*t.b*t.c ∧ ¬p ∣ κ.natAbs then 1 else 0) + 2*κ.natAbs.factorization p = _
  simp only [hdiv,he]
  by_cases h : p ∣ ξ.conductor
  · have hv := hp.factorization_pos_of_dvd ξ.conductor_ne_zero h
    have hle := character_odd_conductor_exponent_le_one (freyCurve t) ξ hp h₂
    simp [h,show ξ.conductor.factorization p = 1 by omega]
  · simp [h,habc,Nat.factorization_eq_zero_of_not_dvd h]

end AbcLFunctions
