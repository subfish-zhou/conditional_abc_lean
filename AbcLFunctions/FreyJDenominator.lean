import AbcLFunctions.FreyWatkinsThreshold

namespace AbcLFunctions

/-- At each odd bad prime the entire square of the local contribution to abc
survives in the reduced denominator of j. At every other odd prime j is integral. -/
theorem freyJ_den_factorization_odd (t : AbcTriple) {p : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) :
    (freyJ t).den.factorization p = 2*(t.a*t.b*t.c).factorization p := by
  let j := freyJ t
  let G := t.a*t.b*t.c
  let A := t.a^2+t.a*t.b+t.b^2
  have hG : G ≠ 0 := mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
  have hA : A ≠ 0 := by dsimp [A]; have := t.a_pos; positivity
  have hformula : j * ((G:ℚ)^2) = 256*(A:ℚ)^3 := by
    let _ := (freyCurve t).property
    dsimp only [j,freyJ]
    rw [WeierstrassCurve.j_eq]
    change (freyModel t.a t.b).Δ⁻¹ * (freyModel t.a t.b).c₄^3 * (G:ℚ)^2 = _
    rw [freyModel_discriminant]
    dsimp only [G,A]
    push_cast
    rw [← Nat.cast_add, t.add_eq]
    simp only [freyModel,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄]
    have hc : (t.c:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.c_pos.ne'
    have ha : (t.a:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.a_pos.ne'
    have hb : (t.b:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr t.b_pos.ne'
    field_simp
    ring
  have hcross : j.num* (G:ℤ)^2 = (256*A^3:ℕ)*(j.den:ℤ) := by
    apply (Int.cast_inj (α := ℚ)).mp
    push_cast
    have hj : (j.num : ℚ) = j*(j.den:ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr j.den_ne_zero)).mp j.num_div_den
    rw [hj,← hformula]
    ring
  have he := congrArg Int.natAbs hcross
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at he
  have hP : 256*A^3 ≠ 0 := mul_ne_zero (by decide) (pow_ne_zero _ hA)
  have hn : j.num.natAbs ≠ 0 := by
    intro hz
    apply mul_ne_zero hP j.den_ne_zero
    rw [← he,hz,zero_mul]
  have hv := congrArg (fun k : ℕ => k.factorization p) he
  rw [Nat.factorization_mul hn (pow_ne_zero _ hG),Nat.factorization_mul hP j.den_ne_zero,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] at hv
  by_cases hbad : p ∣ G
  · have h8 : ¬ p ∣ 256 := fun h => h₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
        (hp.dvd_of_dvd_pow (show p ∣ 2^8 from h)))
    have hAp : ¬ p ∣ A := by
      let : Fact p.Prime := ⟨hp⟩
      have hu := freyTwist_c₄_zmod_ne_zero t 1 h₂ (by simp) hbad
      rw [freyTwistIntegralModel_c₄] at hu
      push_cast at hu
      intro hd
      have hz := (ZMod.natCast_eq_zero_iff A p).mpr hd
      dsimp only [A] at hz
      push_cast at hz
      exact hu (by rw [hz,mul_zero])
    have hPp : ¬ p ∣ 256*A^3 := fun h => (hp.dvd_mul.mp h).elim h8 (fun h => hAp (hp.dvd_of_dvd_pow h))
    rw [Nat.factorization_eq_zero_of_not_dvd hPp, zero_add] at hv
    have hpos := hp.factorization_pos_of_dvd hG hbad
    have hd : p ∣ j.den := hp.dvd_iff_one_le_factorization j.den_ne_zero |>.mpr (by omega)
    have hnum : ¬p ∣ j.num.natAbs := fun h => hp.not_dvd_one
      (j.reduced.gcd_eq_one ▸ Nat.dvd_gcd h hd)
    rw [Nat.factorization_eq_zero_of_not_dvd hnum,zero_add] at hv
    exact hv.symm
  · change j.den.factorization p = 2*G.factorization p
    rw [Nat.factorization_eq_zero_of_not_dvd hbad,mul_zero] at hv ⊢
    by_contra hnz
    have hpos : 1 ≤ j.den.factorization p := Nat.one_le_iff_ne_zero.mpr hnz
    have hd : p ∣ j.den := (hp.dvd_iff_one_le_factorization j.den_ne_zero).mpr hpos
    have hnum : p ∣ j.num.natAbs := (hp.dvd_iff_one_le_factorization hn).mpr
      (by rw [add_zero] at hv; omega)
    exact hp.not_dvd_one (j.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnum hd)

/-- It suffices to identify multiplicative ramification via the odd denominator
primes of the actual rational j-invariant. -/
theorem frey_conductor_dvd_of_j_den_support (t : AbcTriple) {Q : ℕ} (hQ : Q ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (freyJ t).den → p ∣ Q) :
    curveAlgorithmicConductor (freyCurve t) ∣ 2^8*Q := by
  apply frey_conductor_dvd_of_odd_bad_support t hQ
  intro p hp h₂ hbad
  apply hs p hp h₂
  apply (hp.dvd_iff_one_le_factorization (freyJ t).den_ne_zero).mpr
  rw [freyJ_den_factorization_odd t hp h₂]
  have := hp.factorization_pos_of_dvd (mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne') hbad
  omega

end AbcLFunctions
