import AbcLFunctions.AdjointTwistComparison
import AbcLFunctions.DyadicConductorBound
import AbcLFunctions.OddConductorBounds
import AbcLFunctions.CurveArtinConductors

/-! The good-reduction and bounded-level steps for small adjoint conductor in Lemma 3.3. -/

namespace AbcLFunctions
noncomputable section

/-- If every bad prime above three divides K, the local conductor bounds
8 at two, 5 at three, and 2 elsewhere give an explicit integral level. -/
theorem curveAlgorithmicConductor_dvd_of_bad_prime_support (E : RationalCurve) {K : ℕ}
    (hK : K ≠ 0) (hs : ∀ p : ℕ, p.Prime → 3 < p → p ∣ curveAlgorithmicConductor E → p ∣ K) :
    curveAlgorithmicConductor E ∣ (2^8 * 3^5) * K^2 := by
  apply (Nat.factorization_prime_le_iff_dvd (curveAlgorithmicConductor_ne_zero E)
    (mul_ne_zero (by decide) (pow_ne_zero _ hK))).mp
  intro p hp
  rw [Nat.factorization_mul (by decide : (2^8*3^5:ℕ) ≠ 0) (pow_ne_zero _ hK),
    Nat.factorization_mul (by decide : (2:ℕ)^8 ≠ 0) (by decide : (3:ℕ)^5 ≠ 0),
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_pow K 2, Finsupp.smul_apply, smul_eq_mul]
  by_cases h₂ : p = 2
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_two]
    have h := curveAlgorithmicConductor_two_le_eight E
    omega
  by_cases h₃ : p = 3
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_three]
    have h := curveAlgorithmicConductor_three_le_five E
    omega
  by_cases hbad : p ∣ curveAlgorithmicConductor E
  · have hlarge : 3 < p := by have := hp.two_le; omega
    have hk := hp.factorization_pos_of_dvd hK (hs p hp hlarge hbad)
    have h := curveAlgorithmicConductor_tame_le_two E hp h₂ h₃
    omega
  · rw [Nat.factorization_eq_zero_of_not_dvd hbad]
    exact Nat.zero_le _

/-- A representative with bad-prime support dividing a fixed integer and
matching squared traces gives a uniform subpower lower bound. -/
theorem TateLevelFrickeForms.residue_lower_of_supported_trace_representative
    (F : TateLevelFrickeForms) {K : ℕ} (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E G : RationalCurve,
      (∀ p : ℕ, p.Prime → p ∣ curveAlgorithmicConductor G → p ∣ K) →
      (∀ p : Nat.Primes, (p:ℕ).Coprime (2*K*curveAlgorithmicConductor E) →
        (E.val.LFunction p : ℂ)^2 = (G.val.LFunction p : ℂ)^2) →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let B := (2^8*3^5)*K^2
  obtain ⟨c,hc,h⟩ := F.residue_lower_of_bounded_trace_representative B (2*K) (by positivity) hδ
  refine ⟨c,hc,fun E G hbad htrace => ?_⟩
  apply h E G (Nat.le_of_dvd (show 0 < B by dsimp [B]; positivity)
    (curveAlgorithmicConductor_dvd_of_bad_prime_support G hK.ne' (fun p hp _ => hbad p hp)))
  intro p hp
  let N := curveAlgorithmicConductor E
  have hne : 2*K*N ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hK.ne') (curveAlgorithmicConductor_ne_zero E)
  have hn : ¬(p:ℕ) ∣ 2*K*N := fun h => hp (Nat.mem_primeFactors.mpr ⟨p.property,h,hne⟩)
  have htwo : ¬(p:ℕ) ∣ 2 := fun h => hn ((h.trans (dvd_mul_right 2 K)).trans (dvd_mul_right _ N))
  have hk : ¬(p:ℕ) ∣ K := fun h => hn ((h.trans (dvd_mul_left K 2)).trans (dvd_mul_right _ N))
  refine ⟨p.property.coprime_iff_not_dvd.mpr (fun h => ?_),
    p.property.coprime_iff_not_dvd.mpr (fun h => ?_), htrace p (p.property.coprime_iff_not_dvd.mpr hn)⟩
  · exact hn ((p.property.dvd_mul.mp h).elim (fun h => (htwo h).elim) (fun h => h.trans (dvd_mul_left N _)))
  · exact (p.property.dvd_mul.mp h).elim htwo (fun h => hk (hbad _ p.property h))

/-- Product of all bad primes exceeding the manuscript's fixed cutoff. -/
def largeBadPrimeTwist (E : RationalCurve) : ℕ :=
  ∏ p ∈ (curveAlgorithmicConductor E).primeFactors.filter (142 < ·), p

theorem largeBadPrimeTwist_squarefree_dvd (E : RationalCurve) :
    Squarefree (largeBadPrimeTwist E) ∧ largeBadPrimeTwist E ∣ curveAlgorithmicConductor E := by
  let N := curveAlgorithmicConductor E
  have hd : largeBadPrimeTwist E ∣ ∏ p ∈ N.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  exact ⟨(Nat.squarefree_prod_primeFactors N).squarefree_of_dvd hd, hd.trans (Nat.prod_primeFactors_dvd N)⟩

/-- At a selected large bad prime the product twist has good reduction
precisely when the twist by that single prime has good reduction. -/
theorem largeBadPrimeTwist_goodAt_iff_prime_twist (E : RationalCurve) (v : RationalEulerPlace)
    (hlarge : 142 < rationalPlacePrime v) (hbad : rationalPlacePrime v ∣ curveAlgorithmicConductor E) :
    rationalPlaceGoodAt (twistAt E (largeBadPrimeTwist E : ℤ)) v ↔
      rationalPlaceGoodAt (twistAt E (rationalPlacePrime v : ℤ)) v := by
  let p := rationalPlacePrime v
  let S := (curveAlgorithmicConductor E).primeFactors.filter (142 < ·)
  have hp := rationalPlacePrime_prime v
  have hmem : p ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_primeFactors.mpr ⟨hp,hbad,curveAlgorithmicConductor_ne_zero E⟩,hlarge⟩
  have hd : p ∣ largeBadPrimeTwist E := Finset.dvd_prod_of_mem id hmem
  obtain ⟨r,hr⟩ := hd
  have hsq := (largeBadPrimeTwist_squarefree_dvd E).1
  rw [hr] at hsq
  have hrn : (r:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.squarefree_mul_iff.mp hsq).2.2.ne_zero
  have hpn : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  rw [hr, Nat.cast_mul, ← twistAt_twistAt_eq_product E hpn hrn, twistAt_of_ne_zero _ hrn]
  exact rationalPlaceGoodAt_quadraticTwist_iff _ hrn v (by omega)
    (by simpa only [Int.natAbs_natCast] using (Nat.coprime_of_squarefree_mul hsq).symm)

/-- At the remaining primes the product twist is a unit twist of a good
curve. Only its local good reduction at the originally bad large primes is needed. -/
theorem largeBadPrimeTwist_conductor_dvd (E : RationalCurve)
    (hbad : ∀ v : RationalEulerPlace, 142 < rationalPlacePrime v →
      rationalPlacePrime v ∣ curveAlgorithmicConductor E →
      rationalPlaceGoodAt (twistAt E (largeBadPrimeTwist E : ℤ)) v) :
    curveAlgorithmicConductor (twistAt E (largeBadPrimeTwist E : ℤ)) ∣
      (2^8 * 3^5) * (Nat.factorial 142)^2 := by
  let d := largeBadPrimeTwist E
  obtain ⟨hs,hd⟩ := largeBadPrimeTwist_squarefree_dvd E
  have hn : (d:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hs.ne_zero
  apply curveAlgorithmicConductor_dvd_of_bad_prime_support _ (Nat.factorial_pos _).ne'
  intro p hp _ hpt
  by_contra hpf
  have hlarge : 142 < p := lt_of_not_ge (fun h => hpf (Nat.dvd_factorial hp.pos h))
  obtain ⟨v,rfl⟩ := rationalPlacePrime_cover p hp
  apply (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor _ v).mp _ hpt
  by_cases hb : rationalPlacePrime v ∣ curveAlgorithmicConductor E
  · exact hbad v hlarge hb
  · rw [twistAt_of_ne_zero _ hn]
    apply (rationalPlaceGoodAt_quadraticTwist_iff E hn v (by omega) ?_).mpr
    · exact (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mpr hb
    · rw [Int.natAbs_natCast]
      exact (hp.coprime_iff_not_dvd.mpr (fun h => hb (h.trans hd))).symm

/-- When the adjoint conductor is below 142, its local Artin exponent
vanishes at every prime above 142. -/
theorem CurveArtinConductors.adjointExponent_zero_above_cutoff {E : RationalCurve}
    (A : CurveArtinConductors E) (hsmall : A.conductor < 142) (p : Nat.Primes) (hp : 142 < p.val) :
    (A.localAction p).adjointExponent = 0 := by
  have hnd : ¬p.val ∣ A.conductor := fun h =>
    (not_lt_of_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero A.conductor_ne_zero) h)) (hsmall.trans hp)
  have hzero := Nat.factorization_eq_zero_of_not_dvd hnd
  rw [A.conductor_factorization] at hzero
  rw [← A.exponent_eq]
  exact_mod_cast (show A.exponent p = 0 from hzero)

/-- Small-adjoint-conductor residue bound for all rational curves once a
ramified quadratic twist kills the bad reduction at each large prime with
zero adjoint Artin exponent. -/
theorem TateLevelFrickeForms.residue_lower_small_adjoint_of_local_twist_reduction
    (F : TateLevelFrickeForms) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : RationalCurve) (A : CurveArtinConductors E), A.conductor < 142 →
      (∀ v : RationalEulerPlace, 142 < rationalPlacePrime v → rationalPlacePrime v ∣ curveAlgorithmicConductor E →
        (A.localAction ⟨rationalPlacePrime v, rationalPlacePrime_prime v⟩).adjointExponent = 0 →
        rationalPlaceGoodAt (twistAt E (rationalPlacePrime v : ℤ)) v) →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let B := (2^8 * 3^5) * (Nat.factorial 142)^2
  obtain ⟨c,hc,h⟩ := F.residue_lower_of_bounded_twist B hδ
  refine ⟨c,hc,fun E A hsmall hlocal => ?_⟩
  obtain ⟨hs,hd⟩ := largeBadPrimeTwist_squarefree_dvd E
  apply h E (largeBadPrimeTwist E : ℤ) (Int.natCast_ne_zero.mpr hs.ne_zero)
  · simpa only [Int.natAbs_natCast] using hs
  · simpa only [Int.natAbs_natCast] using hd.trans (dvd_mul_left _ 2)
  · exact Nat.le_of_dvd (show 0 < B by dsimp [B]; positivity)
      (largeBadPrimeTwist_conductor_dvd E (fun v hp hv => (largeBadPrimeTwist_goodAt_iff_prime_twist E v hp hv).mpr
        (hlocal v hp hv (A.adjointExponent_zero_above_cutoff hsmall ⟨_,rationalPlacePrime_prime v⟩ hp))))

end
end AbcLFunctions
