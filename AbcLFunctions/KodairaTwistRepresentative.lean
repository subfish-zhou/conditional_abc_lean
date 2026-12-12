import AbcLFunctions.KodairaAdjointConductor

/-! The quadratic twist at all primes above three of type I₀* in Lemma 3.3. -/

namespace AbcLFunctions
noncomputable section

private def iStarZeroPrimes (E : RationalCurve) : Finset ℕ := by
  classical
  exact (curveAlgorithmicConductor E).primeFactors.filter fun p =>
    3 < p ∧ ∃ hp : p.Prime, rationalKodairaSymbol E ⟨p, hp⟩ = .IStar 0

/-- Product of the primes above three of type I₀*. -/
def iStarZeroTwist (E : RationalCurve) : ℕ := ∏ p ∈ iStarZeroPrimes E, p

theorem iStarZeroTwist_squarefree_dvd (E : RationalCurve) :
    Squarefree (iStarZeroTwist E) ∧ iStarZeroTwist E ∣ curveAlgorithmicConductor E := by
  have hd : iStarZeroTwist E ∣ ∏ p ∈ (curveAlgorithmicConductor E).primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  exact ⟨(Nat.squarefree_prod_primeFactors _).squarefree_of_dvd hd,
    hd.trans (Nat.prod_primeFactors_dvd _)⟩

private theorem dvd_iStarZeroTwist_iff (E : RationalCurve) (p : Nat.Primes) :
    p.val ∣ iStarZeroTwist E ↔ p.val ∈ iStarZeroPrimes E := by
  constructor
  · intro hd
    obtain ⟨q, hq, hpq⟩ := (p.property.prime.dvd_finsetProd_iff _).mp hd
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    exact ((Nat.prime_dvd_prime_iff_eq p.property hprime).mp hpq).symm ▸ hq
  · exact Finset.dvd_prod_of_mem id

theorem dvd_iStarZeroTwist_of_type (E : RationalCurve) (p : Nat.Primes)
    (hgt : 3 < p.val) (hbad : p.val ∣ curveAlgorithmicConductor E)
    (htype : rationalKodairaSymbol E p = .IStar 0) : p.val ∣ iStarZeroTwist E :=
  (dvd_iStarZeroTwist_iff E p).mpr (Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨p.property,hbad,curveAlgorithmicConductor_ne_zero E⟩,
      hgt,p.property,htype⟩)

theorem dvd_iStarZeroTwist_iff_type (E : RationalCurve) (p : Nat.Primes) :
    p.val ∣ iStarZeroTwist E ↔ 3 < p.val ∧ p.val ∣ curveAlgorithmicConductor E ∧
      rationalKodairaSymbol E p = .IStar 0 := by
  constructor
  · intro hd
    obtain ⟨hm,hgt,_,ht⟩ := Finset.mem_filter.mp ((dvd_iStarZeroTwist_iff E p).mp hd)
    exact ⟨hgt,Nat.dvd_of_mem_primeFactors hm,ht⟩
  · rintro ⟨hgt,hb,ht⟩
    exact dvd_iStarZeroTwist_of_type E p hgt hb ht

theorem rationalPlaceGoodAt_nat_unit_twist_iff (E : RationalCurve) (v : RationalEulerPlace)
    {d : ℕ} (hd : d ≠ 0) (hodd : rationalPlacePrime v ≠ 2)
    (hu : ¬ rationalPlacePrime v ∣ d) :
    rationalPlaceGoodAt (twistAt E (d : ℤ)) v ↔ rationalPlaceGoodAt E v := by
  have hn := Int.natCast_ne_zero.mpr hd
  rw [twistAt_of_ne_zero _ hn]
  exact rationalPlaceGoodAt_quadraticTwist_iff _ hn v hodd (by
    simpa only [Int.natAbs_natCast] using ((rationalPlacePrime_prime v).coprime_iff_not_dvd.mpr hu).symm)

private theorem selected_twist_good (E : RationalCurve) (v : RationalEulerPlace)
    (h : rationalPlacePrime v ∈ iStarZeroPrimes E) :
    rationalPlaceGoodAt (twistAt E (iStarZeroTwist E : ℤ)) v := by
  let p := rationalPlacePrime v
  have hp := rationalPlacePrime_prime v
  obtain ⟨_, hgt, _, htype⟩ := Finset.mem_filter.mp h
  have hodd : rationalPlacePrime v ≠ 2 := by omega
  have hgood := (primeTwist_goodAt_iff_IStar_zero E v hodd).mpr htype
  obtain ⟨r, hr⟩ := (dvd_iStarZeroTwist_iff E ⟨p,hp⟩).mpr h
  have hsq := (iStarZeroTwist_squarefree_dvd E).1
  rw [hr] at hsq
  have hrn := (Nat.squarefree_mul_iff.mp hsq).2.2.ne_zero
  rw [hr, Nat.cast_mul, ← twistAt_twistAt_eq_product E (Int.natCast_ne_zero.mpr hp.ne_zero)
    (Int.natCast_ne_zero.mpr hrn)]
  exact (rationalPlaceGoodAt_nat_unit_twist_iff _ v hrn hodd (hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hsq))).mpr hgood

/-- After this one global twist the remaining bad primes above three are
exactly the primes with exponent two in the Martin–Watkins table. -/
theorem dvd_iStarZeroTwist_conductor_iff (E : RationalCurve) (p : Nat.Primes) (hgt : 3 < p.val) :
    p.val ∣ curveAlgorithmicConductor (twistAt E (iStarZeroTwist E : ℤ)) ↔
      p.val ∈ adjointBadPrimesAboveThree E := by
  obtain ⟨v, hv⟩ := rationalPlacePrime_cover p.val p.property
  have hodd : rationalPlacePrime v ≠ 2 := by omega
  by_cases hsel : p.val ∈ iStarZeroPrimes E
  · have hgood := selected_twist_good E v (hv.symm ▸ hsel)
    have hn := (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor _ v).mp hgood
    rw [hv] at hn
    obtain ⟨_, _, _, ht⟩ := Finset.mem_filter.mp hsel
    exact iff_of_false hn fun h => (Finset.mem_filter.mp h).2.2 _ ht
  · have hd := mt (dvd_iStarZeroTwist_iff E p).mp hsel
    have hlocal := rationalPlaceGoodAt_nat_unit_twist_iff E v (iStarZeroTwist_squarefree_dvd E).1.ne_zero hodd (hv.symm ▸ hd)
    simp only [rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor, hv, not_iff_not] at hlocal
    rw [hlocal, adjointBadPrimesAboveThree, Finset.mem_filter]
    constructor
    · intro hb
      have hm := Nat.mem_primeFactors.mpr ⟨p.property, hb, curveAlgorithmicConductor_ne_zero E⟩
      exact ⟨hm, hgt, fun hprime ht => hsel (Finset.mem_filter.mpr ⟨hm, hgt, hprime, ht⟩)⟩
    · exact fun h => Nat.dvd_of_mem_primeFactors h.1

/-- An elliptic representative for every curve with conductor dividing
2⁸3⁵ times its tabulated symmetric-square conductor above three. -/
theorem iStarZeroTwist_conductor_dvd (E : RationalCurve) :
    curveAlgorithmicConductor (twistAt E (iStarZeroTwist E : ℤ)) ∣
      (2^8 * 3^5) * adjointConductorAboveThree E := by
  let P := ∏ p ∈ adjointBadPrimesAboveThree E, p
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  apply curveAlgorithmicConductor_dvd_of_bad_prime_support _ (K := P) hP
  intro p hp hgt hd
  exact Finset.dvd_prod_of_mem id ((dvd_iStarZeroTwist_conductor_iff E ⟨p,hp⟩ hgt).mp hd)

/-- Uniform residue estimate for all curves with bounded tabulated conductor
above three, including families with unbounded elliptic conductor. -/
theorem TateLevelFrickeForms.residue_lower_bounded_adjointAboveThree
    (F : TateLevelFrickeForms) (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, adjointConductorAboveThree E ≤ B →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  obtain ⟨c,hc,h⟩ := F.residue_lower_of_bounded_twist ((2^8 * 3^5) * B) hδ
  refine ⟨c,hc,fun E hB => ?_⟩
  obtain ⟨hs,hd⟩ := iStarZeroTwist_squarefree_dvd E
  apply h E (iStarZeroTwist E : ℤ) (Int.natCast_ne_zero.mpr hs.ne_zero)
  · simpa only [Int.natAbs_natCast] using hs
  · simpa only [Int.natAbs_natCast] using hd.trans (dvd_mul_left _ 2)
  · apply (Nat.le_of_dvd (Nat.mul_pos (by decide) (adjointConductorAboveThree_pos E))
        (iStarZeroTwist_conductor_dvd E)).trans
    exact Nat.mul_le_mul_left _ hB

end
end AbcLFunctions
