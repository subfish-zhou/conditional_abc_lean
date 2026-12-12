import FreyTateBridge

/-! The coprime-twist conductor identity at odd primes. -/

namespace AbcLFunctions

open ArithmeticFunction

theorem freyCurve_algorithmicConductor_factorization_odd (t : AbcTriple)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (curveAlgorithmicConductor (freyCurve t)).factorization p =
      if p ∣ t.a * t.b * t.c then 1 else 0 := by
  rw [curveAlgorithmicConductor_factorization _ hp, ← freyTwist_one t]
  exact freyTwist_ogg_at_unramified_odd t (d := 1) (by decide) hp hp2
    (Nat.prime_iff_prime_int.mp hp).not_dvd_one

/-- At an odd prime dividing the twisting parameter, a squarefree twist of a Frey curve has
exponent two. The original exponent one at a bad prime survives exactly where the twist is
unramified. -/
theorem freyTwist_algorithmicConductor_factorization_odd_general (t : AbcTriple) {d : ℤ}
    (hd : d ≠ 0) (hs : Squarefree d.natAbs) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (curveAlgorithmicConductor (twistAt (freyCurve t) d)).factorization p =
      (if p ∣ t.a * t.b * t.c ∧ ¬ p ∣ d.natAbs then 1 else 0) + 2 * d.natAbs.factorization p := by
  have hd₀ := Int.natAbs_ne_zero.mpr hd
  rw [curveAlgorithmicConductor_factorization _ hp]
  by_cases hpd : p ∣ d.natAbs
  · have hv : d.natAbs.factorization p = 1 :=
      le_antisymm ((Nat.squarefree_iff_factorization_le_one hd₀).mp hs p)
        (hp.factorization_pos_of_dvd hd₀ hpd)
    rw [freyTwist_ogg_at_ramified_odd t hd hs hp hp2 (Int.natCast_dvd.mpr hpd), hv]
    simp [hpd]
  · rw [freyTwist_ogg_at_unramified_odd t hd hp hp2 (mt Int.natCast_dvd.mp hpd),
      Nat.factorization_eq_zero_of_not_dvd hpd]
    simp [hpd]

/-- Every prime that ramifies in a squarefree twist contributes at least two conductor
exponents, including the prime two. -/
theorem natAbs_sq_dvd_freyTwist_algorithmicConductor (t : AbcTriple) {d : ℤ}
    (hd : SquarefreeTwist d) :
    d.natAbs ^ 2 ∣ curveAlgorithmicConductor (twistAt (freyCurve t) d) := by
  have hd₀ := Int.natAbs_ne_zero.mpr hd.1
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hd₀)
    (curveAlgorithmicConductor_ne_zero _)).mp
  intro p
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d.natAbs
    · have hv : d.natAbs.factorization p = 1 :=
        le_antisymm ((Nat.squarefree_iff_factorization_le_one hd₀).mp hd.2 p)
          (hp.factorization_pos_of_dvd hd₀ hpd)
      rw [hv, curveAlgorithmicConductor_factorization _ hp]
      by_cases hp2 : p = 2
      · subst p
        rw [freyTwist_ogg_at_two_even t hd.1 hd.2 (Int.natCast_dvd.mpr hpd)]
        decide
      · rw [freyTwist_ogg_at_ramified_odd t hd.1 hd.2 hp hp2 (Int.natCast_dvd.mpr hpd)]
    · simp [Nat.factorization_eq_zero_of_not_dvd hpd]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- For a squarefree twist prime to twice the untwisted algorithmic conductor, the odd
conductor exponents increase by twice the exponents of the twisting parameter. -/
theorem freyTwist_algorithmicConductor_factorization_odd (t : AbcTriple) {d : ℤ}
    (hd : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) d)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (curveAlgorithmicConductor (twistAt (freyCurve t) d)).factorization p =
      (curveAlgorithmicConductor (freyCurve t)).factorization p + 2 * d.natAbs.factorization p := by
  have hd₀ := Int.natAbs_ne_zero.mpr hd.1
  rw [curveAlgorithmicConductor_factorization _ hp,
    freyCurve_algorithmicConductor_factorization_odd t hp hp2]
  by_cases hpd : p ∣ d.natAbs
  · have hprod₀ : t.a * t.b * t.c ≠ 0 :=
      mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
    have hgood : ¬p ∣ t.a * t.b * t.c := by
      intro hbad
      have hrad : p ∣ t.rad :=
        (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp hprod₀).mpr hbad
      have hcommon := Nat.dvd_gcd hpd (hrad.trans (abcRad_dvd_twice_algorithmicConductor t))
      rw [hd.2.2.gcd_eq_one] at hcommon
      exact hp.ne_one (Nat.dvd_one.mp hcommon)
    have hval : d.natAbs.factorization p = 1 :=
      le_antisymm ((Nat.squarefree_iff_factorization_le_one hd₀).mp hd.2.1 p)
        (hp.factorization_pos_of_dvd hd₀ hpd)
    rw [freyTwist_ogg_at_ramified_odd t hd.1 hd.2.1 hp hp2 (Int.natCast_dvd.mpr hpd),
      ite_eq_right hgood, hval]
  · rw [freyTwist_ogg_at_unramified_odd t hd.1 hp hp2 (mt Int.natCast_dvd.mp hpd),
      Nat.factorization_eq_zero_of_not_dvd hpd, mul_zero, add_zero]

/-- The contribution of the odd primes to the coprime-twist conductor identity is complete.
This equality records both two-adic exponents explicitly. -/
theorem freyTwist_algorithmicConductor_mul_two_pow (t : AbcTriple) {d : ℤ}
    (hd : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) d) :
    let N := curveAlgorithmicConductor (freyCurve t)
    let Nd := curveAlgorithmicConductor (twistAt (freyCurve t) d)
    2 ^ N.factorization 2 * Nd = 2 ^ Nd.factorization 2 * N * d.natAbs ^ 2 := by
  dsimp only
  let N := curveAlgorithmicConductor (freyCurve t)
  let Nd := curveAlgorithmicConductor (twistAt (freyCurve t) d)
  change 2 ^ N.factorization 2 * Nd = 2 ^ Nd.factorization 2 * N * d.natAbs ^ 2
  have hN : N ≠ 0 := curveAlgorithmicConductor_ne_zero _
  have hNd : Nd ≠ 0 := curveAlgorithmicConductor_ne_zero _
  have hd₀ := Int.natAbs_ne_zero.mpr hd.1
  have htwo (k : ℕ) : (2 : ℕ) ^ k ≠ 0 := pow_ne_zero _ (by decide)
  have hdodd : ¬2 ∣ d.natAbs := by
    intro hd₂
    have h := Nat.dvd_gcd hd₂ (dvd_mul_right 2 N)
    rw [hd.2.2.gcd_eq_one] at h
    exact Nat.prime_two.ne_one (Nat.dvd_one.mp h)
  apply Nat.factorization_inj (mul_ne_zero (htwo _) hNd)
    (mul_ne_zero (mul_ne_zero (htwo _) hN) (pow_ne_zero _ hd₀))
  ext p
  rw [Nat.factorization_mul (htwo _) hNd,
    Nat.factorization_mul (mul_ne_zero (htwo _) hN) (pow_ne_zero _ hd₀),
    Nat.factorization_mul (htwo _) hN, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.smul_apply]
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.Prime.factorization_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hdodd]
    simp [add_comm]
  by_cases hp : p.Prime
  · have h₂ : (2 : ℕ).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun h =>
        hp2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
    rw [h₂, freyTwist_algorithmicConductor_factorization_odd t hd hp hp2]
    simp [N, smul_eq_mul]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- For the admissible Frey twists, equality of the two-adic exponents suffices for the full
algorithmic conductor formula. -/
theorem freyTwist_algorithmicConductor_eq_of_factorization_two (t : AbcTriple) {d : ℤ}
    (hd : TwistAdmissible (curveAlgorithmicConductor (freyCurve t)) d)
    (h₂ : (curveAlgorithmicConductor (twistAt (freyCurve t) d)).factorization 2 =
      (curveAlgorithmicConductor (freyCurve t)).factorization 2) :
    curveAlgorithmicConductor (twistAt (freyCurve t) d) =
      curveAlgorithmicConductor (freyCurve t) * d.natAbs ^ 2 := by
  have h := freyTwist_algorithmicConductor_mul_two_pow t hd
  dsimp only at h
  rw [h₂, mul_assoc] at h
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h

end AbcLFunctions
