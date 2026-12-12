import AbcLFunctions.MartinWatkinsEuler

namespace AbcLFunctions
noncomputable section

/-- The trace row at an unomitted prime agrees with the local factor of
the incomplete symmetric square, independently of the Hasse pair chosen. -/
theorem traceRow_eq_unramified (F : TateLevelFrickeForms) (E : RationalCurve)
    (p : Nat.Primes) (hp : p.val.Coprime (2*curveAlgorithmicConductor E)) (s : ℂ) :
    symmetricSquareEulerFactor (fun _ => (SymmetricSquareEulerRow.trace E).roots p) p s =
      symmetricSquareEulerFactor (actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])) p s := by
  obtain ⟨z, hz, htrace, hrow⟩ := SymmetricSquareEulerRow.trace_roots E p
  let P := F.bsdInvariants.dirichletInputs
  let a := P.alpha E p
  let b := P.beta E p
  have hab : a*b = 1 := P.satake_product E p p.property hp
  have hzz : z*starRingEnd ℂ z = 1 := by rw [Complex.mul_conj',hz]; norm_num
  have hsum : z+starRingEnd ℂ z = a+b := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos)).ne')
    (htrace.trans (P.satake_trace E p p.property hp).symm)
  have hzab : (z-a)*(z-b) = 0 := by linear_combination z*hsum - hzz + hab
  unfold symmetricSquareEulerFactor
  rw [hrow, actualAdjointRoots_at_unomitted E _ hp]
  change (([1,z^2,(starRingEnd ℂ z)^2] : List ℂ).map _).prod =
    (([1,a^2,b^2] : List ℂ).map _).prod
  rcases mul_eq_zero.mp hzab with h | h
  · have hz' := sub_eq_zero.mp h
    have hb' : starRingEnd ℂ z = b := by linear_combination hsum - h
    rw [hb',hz']
  · have hz' := sub_eq_zero.mp h
    have ha' : starRingEnd ℂ z = a := by linear_combination hsum - h
    rw [ha',hz']
    simp [mul_comm]

/-- At a deleted I₀* prime above three, the tabulated factor is the
unramified symmetric-square factor of the explicit global twist. -/
theorem iStarZero_eulerFactor_eq_twist (F : TateLevelFrickeForms) (E : RationalCurve)
    (p : Nat.Primes) (hgt : 3 < p.val) (hbad : p.val ∣ curveAlgorithmicConductor E)
    (htype : rationalKodairaSymbol E p = .IStar 0) (s : ℂ) :
    symmetricSquareEulerFactor (adjointRootsAboveThree E) p s =
      symmetricSquareEulerFactor (actualAdjointRoots (I := F.bsdInvariants)
        (twistAt E (iStarZeroTwist E : ℤ)) (fun _ => [])) p s := by
  let W := twistAt E (p.val : ℤ)
  let G := twistAt E (iStarZeroTwist E : ℤ)
  obtain ⟨v,hv⟩ := rationalPlacePrime_cover p.val p.property
  have hnot2 : p.val ≠ 2 := by omega
  have hp2 : p.val.Coprime 2 := p.property.coprime_iff_not_dvd.mpr
    fun hd => hnot2 ((Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp hd)
  have hcopW : p.val.Coprime (2*curveAlgorithmicConductor W) := by
    have ht : rationalKodairaSymbol E ⟨rationalPlacePrime v,rationalPlacePrime_prime v⟩ = .IStar 0 := by
      have hpv : (⟨rationalPlacePrime v, rationalPlacePrime_prime v⟩ : Nat.Primes) = p :=
        Subtype.ext hv
      rw [hpv]
      exact htype
    have hg := (primeTwist_goodAt_iff_IStar_zero E v (by omega)).mpr ht
    have hn := (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor _ v).mp hg
    rw [hv] at hn
    exact hp2.mul_right (p.property.coprime_iff_not_dvd.mpr hn)
  have hcopG : p.val.Coprime (2*curveAlgorithmicConductor G) :=
    hp2.mul_right (p.property.coprime_iff_not_dvd.mpr fun hd =>
      (Finset.mem_filter.mp ((dvd_iStarZeroTwist_conductor_iff E p hgt).mp hd)).2.2 p.property htype)
  have hdvd := dvd_iStarZeroTwist_of_type E p hgt hbad htype
  obtain ⟨r,hr⟩ := hdvd
  have hsq := (iStarZeroTwist_squarefree_dvd E).1
  rw [hr] at hsq
  have hr' := (Nat.squarefree_mul_iff.mp hsq).2.2
  have hrn := Int.natCast_ne_zero.mpr hr'.ne_zero
  have heq : G = twistAt W (r : ℤ) := by
    dsimp only [G,W]
    rw [hr, Nat.cast_mul, twistAt_twistAt_eq_product E (Int.natCast_ne_zero.mpr p.property.ne_zero) hrn]
  have htrace : (G.val.LFunction p : ℂ)^2 = (W.val.LFunction p : ℂ)^2 := by
    rw [heq]
    exact quadraticTwist_trace_sq W hrn (by simpa only [Int.natAbs_natCast] using hr') hcopW
      (by simpa only [Int.natAbs_natCast] using Nat.coprime_of_squarefree_mul hsq)
  have hrow : adjointRootsAboveThree E p = (SymmetricSquareEulerRow.trace W).roots p := by
    rw [adjointRootsAboveThree, dite_eq_left p.property, ite_eq_left hgt]
    change (symmetricSquareRowAboveThree E p).roots p = _
    rw [symmetricSquareRowAboveThree, htype]
  calc
    _ = symmetricSquareEulerFactor (fun _ => (SymmetricSquareEulerRow.trace W).roots p) p s := by
      simp only [symmetricSquareEulerFactor, hrow]
    _ = _ := (traceRow_eq_unramified F W p hcopW s).trans
      (incompleteAdjointFactor_eq_of_trace_sq F W G p hcopW hcopG htrace.symm s)

end
end AbcLFunctions
