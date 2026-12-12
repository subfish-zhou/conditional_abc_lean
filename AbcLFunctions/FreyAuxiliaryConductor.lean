import AbcLFunctions.AuxiliaryTwistClass
import AbcLFunctions.FreyConductorExact
import AbcLFunctions.GeometricMain

/-! Conductor bounds for the auxiliary quadratic twists on page 19. -/

namespace AbcLFunctions
open DirichletSide

/-- For a squarefree parameter supported on 2N, a ramified odd prime
already divides N. It therefore costs at most one additional conductor power. -/
theorem frey_auxiliary_conductor_dvd (t : AbcTriple) {d : ℤ} (hd : SquarefreeTwist d)
    (hs : d.natAbs ∣ 2 * curveAlgorithmicConductor (freyCurve t)) :
    curveAlgorithmicConductor (twistAt (freyCurve t) d) ∣
      2^12 * curveAlgorithmicConductor (freyCurve t) * d.natAbs := by
  let N := curveAlgorithmicConductor (freyCurve t)
  have hN : N ≠ 0 := curveAlgorithmicConductor_ne_zero _
  have hd₀ := Int.natAbs_ne_zero.mpr hd.1
  have h₂ : (2 : ℕ)^12 ≠ 0 := by decide
  apply (Nat.factorization_prime_le_iff_dvd (curveAlgorithmicConductor_ne_zero _)
    (mul_ne_zero (mul_ne_zero h₂ hN) hd₀)).mp
  intro p hp
  rw [Nat.factorization_mul (mul_ne_zero h₂ hN) hd₀, Nat.factorization_mul h₂ hN,
    Finsupp.add_apply, Finsupp.add_apply]
  by_cases hp₂ : p = 2
  · subst p
    rw [curveAlgorithmicConductor_factorization _ Nat.prime_two]
    have h := freyTwist_ogg_at_two_le t hd.1 hd.2
    have hx : ((2 : ℕ)^12).factorization 2 = 12 := Nat.factorization_pow_self Nat.prime_two
    omega
  · rw [freyTwist_algorithmicConductor_factorization_odd_general t hd.1 hd.2 hp hp₂]
    by_cases hpD : p ∣ d.natAbs
    · have h₁ : p ∣ N := (hp.dvd_mul.mp (hpD.trans hs)).resolve_left
        (fun h => hp₂ ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one))
      have h₂' := hp.factorization_pos_of_dvd hN h₁
      have h₃ := (Nat.squarefree_iff_factorization_le_one hd₀).mp hd.2 p
      simp only [hpD, not_true_eq_false, and_false, ite_false, zero_add]
      change _ ≤ _ + N.factorization p + _
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hpD]
      simp only [hpD, not_false_eq_true, and_true, mul_zero, add_zero]
      rw [← freyCurve_algorithmicConductor_factorization_odd t hp hp₂]
      exact Nat.le_add_left _ _

/-- The conductor of the curve twisted by any auxiliary character is O(N²). -/
theorem frey_characterTwist_conductor_bound (F : TateLevelFrickeForms) (t : AbcTriple)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t))) :
    curveAlgorithmicConductor (twistAt (freyCurve t) (characterTwistParameter ξ)) ≤
      2^13 * curveAlgorithmicConductor (freyCurve t)^2 := by
  let N := curveAlgorithmicConductor (freyCurve t)
  let d := characterTwistParameter ξ
  have dh : Squarefree d.natAbs := by
    change Squarefree (characterTwistParameter ξ).natAbs
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have hn : 0 < N := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)
  have ds : d.natAbs ∣ 2 * N := characterTwistParameter_abs_dvd_two_conductor (I := F.bsdInvariants) _ ξ
  have h := frey_auxiliary_conductor_dvd t (d := d) ⟨Int.natAbs_ne_zero.mp dh.ne_zero, dh⟩ ds
  have hdpos := Nat.pos_of_ne_zero dh.ne_zero
  calc
    _ ≤ 2^12 * N * d.natAbs := Nat.le_of_dvd (by positivity) h
    _ ≤ 2^12 * N * (2*N) := Nat.mul_le_mul_left _ (Nat.le_of_dvd (by positivity) ds)
    _ = _ := by change _ = 2^13 * N^2; ring

/-- Both sign twists occurring in the projected series have conductor O(N). -/
theorem frey_signTwist_conductor_dvd (t : AbcTriple) {d : ℤ} (hd : d.natAbs = 1) :
    curveAlgorithmicConductor (twistAt (freyCurve t) d) ∣
      2^12 * curveAlgorithmicConductor (freyCurve t) := by
  have h := frey_auxiliary_conductor_dvd t (d := d)
    ⟨Int.natAbs_ne_zero.mp (by simp [hd]), by simp [hd]⟩ (by simp [hd])
  simpa [hd] using h

end AbcLFunctions
