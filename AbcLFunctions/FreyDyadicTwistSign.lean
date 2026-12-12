import AbcLFunctions.AuxiliaryRootNumber
import AbcLFunctions.FreyAuxiliaryConductor

/-! The two odd-discriminant sectors of the dyadic central-value sum in §4.2. -/

namespace AbcLFunctions

/-- The Jacobi symbol at minus one selects the unique signed odd discriminant
of absolute value `d` congruent to one modulo four. -/
theorem dyadicTwistSign_spec {d : ℕ} (hd : Odd d) :
    let σ := jacobiSym (-1) d
    let d₀ := σ * (d : ℤ)
    (σ = 1 ∨ σ = -1) ∧ d₀ % 4 = 1 ∧ d₀.natAbs = d ∧ σ * d₀ = (d : ℤ) := by
  have hd₂ := Nat.odd_iff.mp hd
  have h := jacobiSym.at_neg_one hd
  by_cases hd₄ : d % 4 = 1
  · rw [ZMod.χ₄_nat_one_mod_four hd₄] at h
    have he : (d : ℤ) % 4 = 1 := by exact_mod_cast hd₄
    simp [h, he]
  · have hd₃ : d % 4 = 3 := by omega
    rw [ZMod.χ₄_nat_three_mod_four hd₃] at h
    have he : (d : ℤ) % 4 = 3 := by exact_mod_cast hd₃
    have he' : (-(d : ℤ)) % 4 = 1 := by omega
    simp [h, he']

/-- Frey twists with equal absolute parameters have the same odd conductor
exponents. The complete conductors divide one another up to a factor of 2^12. -/
theorem freyTwist_conductor_dvd_of_natAbs_eq (t : AbcTriple) {κ κ' : ℤ}
    (hκ : SquarefreeTwist κ) (ha : κ'.natAbs = κ.natAbs) :
    curveAlgorithmicConductor (twistAt (freyCurve t) κ') ∣
      2^12 * curveAlgorithmicConductor (twistAt (freyCurve t) κ) := by
  have hκ' : SquarefreeTwist κ' :=
    ⟨Int.natAbs_ne_zero.mp (ha ▸ Int.natAbs_ne_zero.mpr hκ.1), ha ▸ hκ.2⟩
  have hN := curveAlgorithmicConductor_ne_zero (twistAt (freyCurve t) κ)
  apply (Nat.factorization_prime_le_iff_dvd (curveAlgorithmicConductor_ne_zero _)
    (mul_ne_zero (by decide) hN)).mp
  intro p hp
  rw [Nat.factorization_mul (by decide : (2 : ℕ)^12 ≠ 0) hN, Finsupp.add_apply]
  by_cases hp₂ : p = 2
  · subst p
    rw [curveAlgorithmicConductor_factorization _ Nat.prime_two,
      Nat.factorization_pow_self Nat.prime_two]
    exact (freyTwist_ogg_at_two_le t hκ'.1 hκ'.2).trans (Nat.le_add_right _ _)
  · rw [freyTwist_algorithmicConductor_factorization_odd_general t hκ'.1 hκ'.2 hp hp₂,
      freyTwist_algorithmicConductor_factorization_odd_general t hκ.1 hκ.2 hp hp₂, ha]
    exact Nat.le_add_left _ _

/-- Changing the base sign preserves the family of curves and compares its
conductor in both directions, uniformly in the fixed squarefree auxiliary twist. -/
theorem freyDyadicTwistSign (t : AbcTriple) {κ : ℤ} (hκ : SquarefreeTwist κ)
    {d : ℕ} (hd : Odd d) :
    let σ := jacobiSym (-1) d
    let d₀ := σ * (d : ℤ)
    let V := twistAt (freyCurve t) (κ * σ)
    let W := twistAt (freyCurve t) κ
    twistAt V d₀ = twistAt W (d : ℤ) ∧
      curveAlgorithmicConductor V ∣ 2^12 * curveAlgorithmicConductor W ∧
      curveAlgorithmicConductor W ∣ 2^12 * curveAlgorithmicConductor V := by
  let σ := jacobiSym (-1) d
  let d₀ := σ * (d : ℤ)
  obtain ⟨hs, _, ha, hm⟩ := dyadicTwistSign_spec hd
  change σ = 1 ∨ σ = -1 at hs
  change d₀.natAbs = d at ha
  change σ * d₀ = (d : ℤ) at hm
  have hd' : d ≠ 0 := by
    have := Nat.odd_iff.mp hd
    omega
  have hd₀ : d₀ ≠ 0 := Int.natAbs_ne_zero.mp (ha ▸ hd')
  have hκa : (κ * σ).natAbs = κ.natAbs := by rcases hs with h | h <;> simp [h]
  have hsκ : SquarefreeTwist (κ * σ) :=
    ⟨Int.natAbs_ne_zero.mp (hκa ▸ Int.natAbs_ne_zero.mpr hκ.1), hκa ▸ hκ.2⟩
  refine ⟨?_, freyTwist_conductor_dvd_of_natAbs_eq t hκ hκa,
    freyTwist_conductor_dvd_of_natAbs_eq t hsκ hκa.symm⟩
  change twistAt (twistAt (freyCurve t) (κ * σ)) d₀ = twistAt (twistAt (freyCurve t) κ) (d : ℤ)
  rw [twistAt_twistAt_eq_product _ hsκ.1 hd₀,
    twistAt_twistAt_eq_product _ hκ.1 (Int.natCast_ne_zero.mpr hd'), mul_assoc, hm]

/-- Auxiliary parameters supported at 2N introduce no excluded odd primes
outside 2N, including after selection of the sign sector. -/
theorem freyDyadicTwistSign_coprime (t : AbcTriple) {κ : ℤ} (hκ : SquarefreeTwist κ)
    (hs : κ.natAbs ∣ 2 * curveAlgorithmicConductor (freyCurve t)) {d : ℕ}
    (hd : d.Coprime (2 * curveAlgorithmicConductor (freyCurve t))) :
    d.Coprime (2 * curveAlgorithmicConductor (twistAt (freyCurve t) (κ * jacobiSym (-1) d))) := by
  have h₂ := (Nat.coprime_mul_iff_right.mp hd).1
  obtain ⟨hsign, _, _, _⟩ := dyadicTwistSign_spec (Nat.coprime_two_right.mp h₂)
  have ha : (κ * jacobiSym (-1) d).natAbs = κ.natAbs := by
    rcases hsign with h | h <;> simp [h]
  have hu : SquarefreeTwist (κ * jacobiSym (-1) d) :=
    ⟨Int.natAbs_ne_zero.mp (ha ▸ Int.natAbs_ne_zero.mpr hκ.1), ha ▸ hκ.2⟩
  have hdiv := frey_auxiliary_conductor_dvd t hu (ha ▸ hs)
  refine h₂.mul_right (Nat.Coprime.coprime_dvd_right hdiv ?_)
  exact ((h₂.pow_right 12).mul_right (Nat.coprime_mul_iff_right.mp hd).2).mul_right
    (hd.coprime_dvd_right (ha ▸ hs))

end AbcLFunctions
