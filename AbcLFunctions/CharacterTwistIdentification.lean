import AbcLFunctions.CharacterSeriesOverlap
import AbcLFunctions.CharacterCorrectionIdentification
import AbcLFunctions.IncompleteFromFull
import PrimitiveJacobiTwist

/-! Identify the auxiliary coefficient twist with an actual rational elliptic twist. -/

namespace AbcLFunctions.DirichletSide

open ArithmeticFunction

noncomputable section

/-- A signed squarefree representative for the primitive character's discriminant. -/
def characterTwistParameter {k : ℕ} (ξ : DirichletCharacter ℂ k) : ℤ :=
  DBN.Gen.sgnD ξ.primitiveCharacter * (squarefreePart ξ.conductor : ℤ)

theorem characterTwistParameter_natAbs {k : ℕ} (ξ : DirichletCharacter ℂ k) :
    (characterTwistParameter ξ).natAbs = squarefreePart ξ.conductor := by
  unfold characterTwistParameter DBN.Gen.sgnD
  split <;> simp

theorem characterTwistParameter_natAbs_dvd_level {k : ℕ} [NeZero k]
    (ξ : DirichletCharacter ℂ k) : (characterTwistParameter ξ).natAbs ∣ k := by
  rw [characterTwistParameter_natAbs]
  exact (squarefreePart_dvd _ ξ.conductor_ne_zero).trans ξ.conductor_dvd_level

theorem characterTwistParameter_apply_prime {k : ℕ} [NeZero k]
    (ξ : DirichletCharacter ℂ k) (hξ : ξ.IsQuadratic) {p : ℕ} (hp : p.Prime)
    (hp₂ : p ≠ 2) (hpk : p.Coprime k) :
    ξ (p : ZMod k) = (jacobiSym (characterTwistParameter ξ) p : ℂ) := by
  let q := ξ.conductor
  let _ : NeZero q := ⟨ξ.conductor_ne_zero⟩
  let _ : Fact p.Prime := ⟨hp⟩
  have hpq : p.Coprime q := hpk.coprime_dvd_right ξ.conductor_dvd_level
  have hleg := kronecker_at_odd_primes_of_quadratic_primitive ξ.primitiveCharacter
    ξ.primitiveCharacter_isPrimitive (primitiveCharacter_quadratic ξ hξ)
  have hξp := hleg p hp₂ (hp.coprime_iff_not_dvd.mp hpq)
  have hpkInt : IsCoprime (p : ℤ) (k : ℤ) := by
    rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
  have hχ := ξ.primitiveCharacter_apply_of_isCoprime hpkInt
  push_cast at hχ
  have hq : (q : ℤ) = (squarefreePart q : ℤ) * (squarePart q : ℤ) ^ 2 := by
    exact_mod_cast (squarefreePart_mul_squarePart q ξ.conductor_ne_zero).symm
  have hpd : squarePart q ∣ q := by
    exact (dvd_pow_self (squarePart q) (by decide : 2 ≠ 0)).trans
      ⟨squarefreePart q, by rw [mul_comm, squarefreePart_mul_squarePart q ξ.conductor_ne_zero]⟩
  have hsq : (squarePart q : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hpq.coprime_dvd_right hpd).symm
  rw [← hχ, hξp, jacobiSym.legendreSym.to_jacobiSym]
  change (jacobiSym (DBN.Gen.sgnD ξ.primitiveCharacter * (q : ℤ)) p : ℂ) = _
  rw [hq, ← mul_assoc, jacobiSym.mul_left, jacobiSym.sq_one' hsq, mul_one]
  rfl

/-- The auxiliary character equals the Jacobi symbol throughout the common unramified range. -/
theorem characterTwistParameter_apply {k : ℕ} [NeZero k]
    (ξ : DirichletCharacter ℂ k) (hξ : ξ.IsQuadratic) {n : ℕ}
    (hn : n ≠ 0) (hn₂ : n.Coprime 2) (hnk : n.Coprime k) :
    ξ (n : ZMod k) = (jacobiSym (characterTwistParameter ξ) n : ℂ) := by
  have hprod : ∀ p ∈ n.primeFactorsList, p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero
  have hξn : ξ (n : ZMod k) = (n.primeFactorsList.map fun p : ℕ => ξ (p : ZMod k)).prod := by
    conv_lhs => rw [← Nat.prod_primeFactorsList hn]
    rw [Nat.cast_list_prod, map_list_prod, List.map_map]
    rfl
  have hJn : jacobiSym (characterTwistParameter ξ) n =
      (n.primeFactorsList.map fun p => jacobiSym (characterTwistParameter ξ) p).prod := by
    conv_lhs => rw [← Nat.prod_primeFactorsList hn]
    exact jacobiSym.list_prod_right hprod
  rw [hξn, hJn, Int.cast_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p hp
  have hpd := Nat.dvd_of_mem_primeFactorsList hp
  exact characterTwistParameter_apply_prime ξ hξ (Nat.prime_of_mem_primeFactorsList hp)
    (hn₂.odd_of_right.ne_two_of_dvd_nat hpd) (hnk.coprime_dvd_left hpd)

/-- The `ξ`-weighted incomplete Hasse–Weil coefficients are the coefficients of
the actual twist by the product of the two signed squarefree parameters. -/
theorem character_mul_incompleteTwistCoefficients {I : CurveInvariants} (E : RationalCurve)
    {k : ℕ} [NeZero k] (ξ : DirichletCharacter ℂ k) (hξ : ξ.IsQuadratic)
    (hlevel : ∀ n : ℕ, n.Coprime (2 * I.conductor E) → n.Coprime k)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v)
    {d : ℤ} (hd : d ≠ 0) (hdsq : Squarefree d.natAbs) (hdB : d.natAbs.Coprime (2 * I.conductor E)) :
    (fun n : ℕ => ξ (n : ZMod k)) * (incompleteTwistCoefficients I E d : ℕ → ℂ) =
      (incompleteTwistCoefficients I E (characterTwistParameter ξ * d) : ℕ → ℂ) := by
  let κ := characterTwistParameter ξ
  have hκsq : Squarefree κ.natAbs := by
    rw [characterTwistParameter_natAbs]
    exact squarefree_squarefreePart _
  have hκ : κ ≠ 0 := fun h => hκsq.ne_zero (by simp [h])
  have hprod : Squarefree (κ * d).natAbs := by
    rw [Int.natAbs_mul, Nat.squarefree_mul_iff]
    exact ⟨((hlevel _ hdB).coprime_dvd_right (characterTwistParameter_natAbs_dvd_level ξ)).symm, hκsq, hdsq⟩
  funext n
  rw [Pi.mul_apply]
  by_cases hn : n = 0
  · subst n
    rw [(incompleteTwistCoefficients I E d).map_zero,
      (incompleteTwistCoefficients I E (κ * d)).map_zero, mul_zero]
  simp only [incompleteTwistCoefficients, toArithmeticFunction, coe_mk, ite_eq_right hn]
  by_cases hnB : n.Coprime (2 * I.conductor E)
  · have hdn := rationalLFunction_quadraticTwist_eq_jacobi_mul E hd hdsq
      (dvd_mul_right 2 (I.conductor E)) hnB hgood
    have hκdn := rationalLFunction_quadraticTwist_eq_jacobi_mul E (mul_ne_zero hκ hd) hprod
      (dvd_mul_right 2 (I.conductor E)) hnB hgood
    rw [ite_eq_left hnB, ite_eq_left hnB, twistAt_of_ne_zero E hd, twistAt_of_ne_zero E (mul_ne_zero hκ hd),
      hdn, hκdn, characterTwistParameter_apply ξ hξ hn (Nat.coprime_mul_iff_right.mp hnB).1 (hlevel n hnB),
      jacobiSym.mul_left, Int.cast_mul, Int.cast_mul, Int.cast_mul]
    simp only [κ, div_eq_mul_inv, mul_assoc]
  · rw [ite_eq_right hnB, ite_eq_right hnB, mul_zero]

/-- The analytic function for the elliptic part of a general `ξ` column is the
actual Hasse–Weil continuation of the corresponding rational twist. -/
theorem character_LSeries_eq_rationalIncompleteL {I : CurveInvariants} (E : RationalCurve)
    {k : ℕ} [NeZero k] (ξ : DirichletCharacter ℂ k) (hξ : ξ.IsQuadratic)
    (hlevel : ∀ n : ℕ, n.Coprime (2 * I.conductor E) → n.Coprime k)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v)
    {d : ℤ} (hd : d ≠ 0) (hdsq : Squarefree d.natAbs) (hdB : d.natAbs.Coprime (2 * I.conductor E))
    {s : ℂ} (hs : 2 < s.re) :
    LSeries ((fun n : ℕ => ξ (n : ZMod k)) * (incompleteTwistCoefficients I E d : ℕ → ℂ)) s =
      rationalIncompleteL I E (characterTwistParameter ξ * d) s := by
  rw [character_mul_incompleteTwistCoefficients E ξ hξ hlevel hgood hd hdsq hdB,
    incompleteTwistCoefficients_LSeries, rationalIncompleteL_eq_series I E _ hs]

/-- Both factors of the general auxiliary-character column agree with the
actual quadratic twist and its finite correction on the initial half-plane. -/
theorem characterColumnTerm_eq_actualTwist {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {m k : ℕ} [NeZero k] (ψ : DirichletCharacter ℂ m)
    (ξ : DirichletCharacter ℂ k) (hξ : ξ.IsQuadratic)
    (hlevel : ∀ n : ℕ, n.Coprime (2 * I.conductor E) → n.Coprime k)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v)
    {s : ℂ} (hs : 2 < s.re) (w : ℂ) (r : ℕ) :
    characterColumnTerm P E ψ ξ s w r =
      if r ≠ 0 ∧ r.Coprime (2 * I.conductor E) then
        let d : ℤ := characterTwistParameter ξ * (squarefreePart r : ℤ)
        ψ (r : ZMod m) / (r : ℂ) ^ w *
          (rationalIncompleteL I E d s * P.correction E d (squarePart r) s)
      else 0 := by
  unfold characterColumnTerm
  split_ifs with hr
  · let d : ℤ := squarefreePart r
    let κ := characterTwistParameter ξ
    have hdsq : Squarefree d.natAbs := by
      simpa only [d, Int.natAbs_natCast] using squarefree_squarefreePart r
    have hd : d ≠ 0 := fun h => hdsq.ne_zero (by simp [h])
    have hparts := hr.2
    rw [← squarefreePart_mul_squarePart r hr.1, Nat.coprime_mul_iff_left,
      Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ))] at hparts
    have hdcop : d.natAbs.Coprime (2 * I.conductor E) := by
      simpa only [d, Int.natAbs_natCast] using hparts.1
    have hcop (p : ℕ) (hp : p ∈ (squarePart r).primeFactors) : p.Coprime (2 * I.conductor E) :=
      hparts.2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
    have hroot (p : ℕ) (hp : p ∈ (squarePart r).primeFactors) :
        ξ (p : ZMod k) = (jacobiSym κ p : ℂ) :=
      characterTwistParameter_apply_prime ξ hξ (Nat.prime_of_mem_primeFactors hp)
        (fun he => (Nat.prime_two.coprime_iff_not_dvd.mp (he ▸ hcop p hp)) (dvd_mul_right 2 _))
        (hlevel p (hcop p hp))
    have hunit (p : ℕ) (hp : p ∈ (squarePart r).primeFactors) : ξ (p : ZMod k) ^ 2 = 1 := by
      rw [← ξ.pow_apply' (by decide : (2 : ℕ) ≠ 0), hξ.sq_eq_one,
        MulChar.one_apply ((ZMod.isUnit_iff_coprime p k).mpr (hlevel p (hcop p hp)))]
    change _ * (LSeries (_ * (incompleteTwistCoefficients I E d : ℕ → ℂ)) s *
      LSeries (_ * (sCorrectionCoefficients P E d (squarePart r) : ℕ → ℂ)) s) = _
    rw [character_LSeries_eq_rationalIncompleteL E ξ hξ hlevel hgood hd hdsq hdcop hs,
      characterTwist_sCorrectionCoefficients P E ξ κ d hroot hunit,
      (sCorrectionCoefficients_eval P E (κ * d) (squarePart r) s).2]
  · rfl

end

end AbcLFunctions.DirichletSide
