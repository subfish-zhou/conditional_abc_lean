import AbcLFunctions.TameAdditiveConductor
import AbcLFunctions.GeneralReflectionConductor

namespace AbcLFunctions
open WeierstrassCurve IsLocalRing IsDedekindDomain
local notation "O(" p "," hp ")" =>
  Localization.AtPrime (HeightOneSpectrum.asIdeal (integerPrimePlace p hp))

private theorem integer_residue_prime_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : (q : ResidueField O(p,hp)) ≠ 0 := by
  let I := (integerPrimePlace p hp).asIdeal
  let O := Localization.AtPrime I
  have hu : IsUnit ((algebraMap ℤ O) (q:ℤ)) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff O I _).mpr
    change (q : ℤ) ∉ Ideal.span {(p:ℤ)}
    rw [Ideal.mem_span_singleton]
    exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (by exact_mod_cast h))
  simpa only [map_natCast,map_intCast,Int.cast_natCast] using
    (residue_ne_zero_iff_isUnit _).mpr hu

/-- The actual conductor exponent of every rational elliptic curve at 3 is at most five. -/
theorem curveAlgorithmicConductor_three_le_five (E : RationalCurve) :
    (curveAlgorithmicConductor E).factorization 3 ≤ 5 := by
  have hp := Nat.prime_three
  let _ : E.val.IsElliptic := E.property
  rw [curveAlgorithmicConductor_factorization _ hp]
  apply algorithmicOggExponent_le_five_at_three O(3,hp) E.val
  simpa only [map_intCast,Int.cast_natCast,Nat.cast_ofNat,map_ofNat] using
    (integerPrimePlace 3 hp).irreducible_algebraMap_localizationAtPrime_of_prime
      (Nat.prime_iff_prime_int.mp hp) (Ideal.mem_span_singleton_self _)

/-- Every prime at least five contributes exponent at most two to the
actual algorithmic conductor of a rational elliptic curve. -/
theorem curveAlgorithmicConductor_tame_le_two (E : RationalCurve) {p : ℕ}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hp₃ : p ≠ 3) :
    (curveAlgorithmicConductor E).factorization p ≤ 2 := by
  let _ : E.val.IsElliptic := E.property
  rw [curveAlgorithmicConductor_factorization _ hp]
  apply algorithmicOggExponent_le_two_of_tame O(p,hp) E.val
  · exact_mod_cast integer_residue_prime_ne_zero hp Nat.prime_two hp₂
  · exact_mod_cast integer_residue_prime_ne_zero hp Nat.prime_three hp₃

/-- For arbitrary auxiliary twists supported on 2N, the local estimates in
the manuscript now reduce to the single dyadic inequality. -/
theorem auxiliaryTwistOggBounds_of_two (E : RationalCurve)
    (h₂ : ∀ κ : ℤ, SquarefreeTwist κ → κ.natAbs ∣ 2*curveAlgorithmicConductor E →
      (curveAlgorithmicConductor (twistAt E κ)).factorization 2 ≤ 8) :
    AuxiliaryTwistOggBounds E := by
  intro κ hk hs p hp _
  split_ifs with h2 h3
  · subst p; exact h₂ κ hk hs
  · subst p; exact curveAlgorithmicConductor_three_le_five _
  · exact curveAlgorithmicConductor_tame_le_two _ hp h2 h3

end AbcLFunctions


