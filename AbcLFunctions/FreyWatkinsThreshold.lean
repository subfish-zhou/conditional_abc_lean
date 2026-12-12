import AbcLFunctions.FreyAdjointInertia

namespace AbcLFunctions
noncomputable section

/-- For the Frey family the odd part of the conductor is squarefree. Any
positive integer containing the odd bad primes therefore controls the level.
The power of two uses the verified bound eight for Ogg's exponent. -/
theorem frey_conductor_dvd_of_odd_bad_support (t : AbcTriple) {Q : ℕ} (hQ : Q ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ t.a*t.b*t.c → p ∣ Q) :
    curveAlgorithmicConductor (freyCurve t) ∣ 2^8*Q := by
  apply (Nat.factorization_prime_le_iff_dvd (curveAlgorithmicConductor_ne_zero _)
    (mul_ne_zero (by decide) hQ)).mp
  intro p hp
  rw [Nat.factorization_mul (by decide : (2:ℕ)^8 ≠ 0) hQ,Finsupp.add_apply]
  by_cases hp₂ : p = 2
  · subst p
    rw [Nat.factorization_pow_self Nat.prime_two,curveAlgorithmicConductor_factorization _ Nat.prime_two]
    have h := freyTwist_ogg_at_two_le_eight t (d := 1) (by decide) (by simp)
    rw [freyTwist_one] at h
    omega
  · rw [freyCurve_algorithmicConductor_factorization_odd t hp hp₂]
    split_ifs with hbad
    · exact (show 1 ≤ Q.factorization p from hp.factorization_pos_of_dvd hQ (hs p hp hp₂ hbad)).trans (Nat.le_add_left ..)
    · exact Nat.zero_le _

/-- At every odd bad prime, the full weight-one inertia layer already suffices
to ensure that the adjoint conductor is divisible by that prime. -/
theorem frey_odd_bad_dvd_adjoint (t : AbcTriple) (A : CurveArtinConductors (freyCurve t))
    {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c)
    (hI : (A.localAction ⟨p,hp⟩).HasFullInertiaLayer) : p ∣ A.conductor := by
  let v : Nat.Primes := ⟨p,hp⟩
  have he : (A.localAction v).ellipticExponent = 1 := by
    rw [← A.elliptic_eq v]
    change ((curveAlgorithmicConductor (freyCurve t)).factorization p : ℝ) = 1
    rw [freyCurve_algorithmicConductor_factorization_odd t hp hp₂,ite_eq_left hbad,Nat.cast_one]
  have h := (A.localAction v).one_le_adjointExponent_of_elliptic_one hI he
  rw [← A.exponent_eq v] at h
  apply (hp.dvd_iff_one_le_factorization A.conductor_ne_zero).mpr
  rw [A.conductor_factorization]
  change 1 ≤ A.exponent p
  exact_mod_cast h

/-- A family with these actual local Artin exponents enters Watkins's range
as soon as its elliptic conductor exceeds 36096. -/
theorem frey_watkins_range_of_full_inertia (t : AbcTriple)
    (A : CurveArtinConductors (freyCurve t))
    (hI : ∀ p : Nat.Primes, p.val ≠ 2 → p.val ∣ t.a*t.b*t.c →
      (A.localAction p).HasFullInertiaLayer)
    (hN : 36096 < curveAlgorithmicConductor (freyCurve t)) : 142 ≤ A.conductor := by
  have hdiv := frey_conductor_dvd_of_odd_bad_support t A.conductor_ne_zero
    (fun p hp hp₂ hbad => frey_odd_bad_dvd_adjoint t A hp hp₂ hbad (hI ⟨p,hp⟩ hp₂ hbad))
  have hbound := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < (2:ℕ)^8)
    (Nat.pos_of_ne_zero A.conductor_ne_zero)) hdiv
  omega

/-- When the complete adjoint conductor is known to be a square, the same
qualitative odd-prime information improves the cutoff to 2816. -/
theorem frey_watkins_range_of_square (t : AbcTriple) {k : ℕ} (hk : k ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ t.a*t.b*t.c → p ∣ k^2)
    (hN : 2816 < curveAlgorithmicConductor (freyCurve t)) : 142 ≤ k^2 := by
  have hdiv := frey_conductor_dvd_of_odd_bad_support t hk
    (fun p hp hp₂ hbad => hp.dvd_of_dvd_pow (hs p hp hp₂ hbad))
  have hb := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < (2:ℕ)^8) (Nat.pos_of_ne_zero hk)) hdiv
  have hk' : 12 ≤ k := by omega
  exact (by decide : 142 ≤ 12^2).trans (Nat.pow_le_pow_left hk' 2)

private def SymmetricSquareLocalData.restrictTo {T : Type*} {N : T → ℕ} {κ : T → ℝ}
    (D : SymmetricSquareLocalData N κ) (P : T → Prop) :
    SymmetricSquareLocalData (fun x : Subtype P => N x.val) (fun x => κ x.val) where
  adjConductor x := D.adjConductor x.val
  adjValue x := D.adjValue x.val
  inverseRoots x := D.inverseRoots x.val
  adjConductor_le x := D.adjConductor_le x.val
  adjValue_pos x := D.adjValue_pos x.val
  watkinsBound := by
    obtain ⟨b,hb,h⟩ := D.watkinsBound
    exact ⟨b,hb,fun x => h x.val⟩
  local_degree x := D.local_degree x.val
  local_unit x := D.local_unit x.val
  residue_eq x := D.residue_eq x.val

/-- The actual residue only requires Watkins's large-conductor bound and the
local Euler-factor match in the nonintegral-j family. Divisibility at the
odd bad primes eliminates any separate small-adjoint-conductor hypothesis.
The remaining bounded elliptic levels are covered by the Sturm theorem. -/
theorem theorem1_3_of_watkins_and_odd_bad_support (F : TateLevelFrickeForms)
    (D : SymmetricSquareLocalData
      (fun t : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} => curveAlgorithmicConductor (freyCurve t.val))
      (fun t => F.incompleteAdjointResidue (freyCurve t.val)))
    (hpos : ∀ t, D.adjConductor t ≠ 0)
    (hs : ∀ t, ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ t.val.a*t.val.b*t.val.c → p ∣ D.adjConductor t) :
    F.Hypothesis11 → Hypothesis12 F.paperDoubleDirichlet → AbcConjecture := by
  apply theorem1_3_of_eventual_incompleteAdjoint_lower F
  intro δ hδ
  let T := {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}
  let P (t : T) := 142 ≤ D.adjConductor t
  let R := D.restrictTo P
  have hsmall : ∃ c : ℝ, 0 < c ∧ ∀ t, R.adjConductor t < 142 → c ≤ R.adjValue t :=
    ⟨1,zero_lt_one,fun t ht => False.elim ((Nat.not_lt.mpr t.property) ht)⟩
  obtain ⟨b,hb,h⟩ := R.uniform_lower_of_small_bound hsmall
    (fun t => Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) δ hδ
  refine ⟨36096,b,hb,fun t hj hN => ?_⟩
  let x : T := ⟨t,hj⟩
  have hn := hpos x
  have hdiv := frey_conductor_dvd_of_odd_bad_support t hn (hs x)
  have hbound := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < (2:ℕ)^8) (Nat.pos_of_ne_zero hn)) hdiv
  have hx : P x := by change 142 ≤ D.adjConductor x; omega
  exact h ⟨x,hx⟩

end
end AbcLFunctions
