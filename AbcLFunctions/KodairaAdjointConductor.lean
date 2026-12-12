import AbcLFunctions.IStarZeroUntwist

/-! The part at primes above three of the Martin–Watkins symmetric-square
conductor table. At a bad prime of residue characteristic at least five,
the exponent is zero for I₀* and two for each other Kodaira type.
The small-conductor argument below uses the curve's computed Kodaira symbols. -/

namespace AbcLFunctions
noncomputable section

/-- Bad primes above three with nonzero exponent in the symmetric-square table. -/
def adjointBadPrimesAboveThree (E : RationalCurve) : Finset ℕ := by
  classical
  exact (curveAlgorithmicConductor E).primeFactors.filter fun p =>
    3 < p ∧ ∀ hp : p.Prime, rationalKodairaSymbol E ⟨p, hp⟩ ≠ .IStar 0

/-- The conductor factors at two and three are omitted. -/
def adjointConductorAboveThree (E : RationalCurve) : ℕ :=
  (∏ p ∈ adjointBadPrimesAboveThree E, p) ^ 2

theorem adjointConductorAboveThree_dvd (E : RationalCurve) :
    adjointConductorAboveThree E ∣ (curveAlgorithmicConductor E)^2 := by
  classical
  apply pow_dvd_pow_of_dvd _ 2
  exact (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)).trans
    (Nat.prod_primeFactors_dvd (curveAlgorithmicConductor E))

theorem adjointConductorAboveThree_pos (E : RationalCurve) :
    0 < adjointConductorAboveThree E :=
  Nat.pos_of_dvd_of_pos (adjointConductorAboveThree_dvd E)
    (pow_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)) _)

/-- At p > 3 the table multiplies the conductor by p² exactly at its listed primes. -/
theorem adjointConductorAboveThree_prime_sq_dvd_iff (E : RationalCurve) (p : Nat.Primes) :
    (p : ℕ)^2 ∣ adjointConductorAboveThree E ↔
      3 < p.val ∧ p.val ∣ curveAlgorithmicConductor E ∧ rationalKodairaSymbol E p ≠ .IStar 0 := by
  classical
  let S := adjointBadPrimesAboveThree E
  have hmem : p.val ∈ S ↔ 3 < p.val ∧ p.val ∣ curveAlgorithmicConductor E ∧
      rationalKodairaSymbol E p ≠ .IStar 0 := by
    change _ ∈ (curveAlgorithmicConductor E).primeFactors.filter _ ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hm, hp, hs⟩
      exact ⟨hp, Nat.dvd_of_mem_primeFactors hm, hs p.property⟩
    · rintro ⟨hp, hd, hs⟩
      exact ⟨Nat.mem_primeFactors.mpr ⟨p.property, hd, curveAlgorithmicConductor_ne_zero E⟩,
        hp, fun _ => hs⟩
  rw [← hmem]
  constructor
  · intro h
    have hprod : p.val ∣ ∏ q ∈ S, q :=
      p.property.dvd_of_dvd_pow ((dvd_pow_self p.val (by decide : 2 ≠ 0)).trans h)
    obtain ⟨q, hq, hd⟩ := (p.property.prime.dvd_finsetProd_iff _).mp hprod
    have hqprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact ((Nat.prime_dvd_prime_iff_eq p.property hqprime).mp hd).symm ▸ hq
  · exact fun h => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem id h) 2

/-- Small tabulated conductor implies good reduction after the specified prime twist.
The criterion includes curves with unbounded original elliptic conductor. -/
theorem primeTwist_goodAt_of_small_adjointConductorAboveThree (E : RationalCurve)
    {v : RationalEulerPlace} (hp : 3 < rationalPlacePrime v)
    (hlarge : adjointConductorAboveThree E < (rationalPlacePrime v)^2)
    (hbad : rationalPlacePrime v ∣ curveAlgorithmicConductor E) :
    rationalPlaceGoodAt (twistAt E (rationalPlacePrime v : ℤ)) v := by
  apply (primeTwist_goodAt_iff_IStar_zero E v (by omega)).mpr
  by_contra hn
  have hd := (adjointConductorAboveThree_prime_sq_dvd_iff E
    ⟨rationalPlacePrime v, rationalPlacePrime_prime v⟩).mpr ⟨hp, hbad, hn⟩
  exact (Nat.not_le_of_lt hlarge) (Nat.le_of_dvd (adjointConductorAboveThree_pos E) hd)

theorem largeBadPrimeTwist_bounded_of_small_adjointConductorAboveThree (E : RationalCurve)
    (hsmall : adjointConductorAboveThree E < 142) :
    curveAlgorithmicConductor (twistAt E (largeBadPrimeTwist E : ℤ)) ∣
      (2^8 * 3^5) * (Nat.factorial 142)^2 := by
  apply largeBadPrimeTwist_conductor_dvd E
  intro v hp hbad
  apply (largeBadPrimeTwist_goodAt_iff_prime_twist E v hp hbad).mpr
  apply primeTwist_goodAt_of_small_adjointConductorAboveThree E (by omega) _ hbad
  exact hsmall.trans_le (hp.le.trans (Nat.le_self_pow (by decide) _))

/-- Lemma 3.3 on the small branch of the explicit table, for all rational curves. -/
theorem TateLevelFrickeForms.residue_lower_small_adjointConductorAboveThree
    (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, adjointConductorAboveThree E < 142 →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let B := (2^8 * 3^5) * (Nat.factorial 142)^2
  obtain ⟨c, hc, h⟩ := F.residue_lower_of_bounded_twist B hδ
  refine ⟨c, hc, fun E hsmall => ?_⟩
  obtain ⟨hs, hd⟩ := largeBadPrimeTwist_squarefree_dvd E
  apply h E (largeBadPrimeTwist E : ℤ) (Int.natCast_ne_zero.mpr hs.ne_zero)
  · simpa only [Int.natAbs_natCast] using hs
  · simpa only [Int.natAbs_natCast] using hd.trans (dvd_mul_left _ 2)
  · exact Nat.le_of_dvd (show 0 < B by dsimp [B]; positivity)
      (largeBadPrimeTwist_bounded_of_small_adjointConductorAboveThree E hsmall)

end
end AbcLFunctions
