import AbcLFunctions.GlobalEulerMatch
import AbcLFunctions.TwistPrimeExpansion

open ArithmeticFunction PowerSeries
open scoped BigOperators

namespace AbcLFunctions.DirichletSide

noncomputable section

/-- The two sign characters that occur in the signed squarefree twist. -/
def twistSignSectorCharacter (σ : ℤ) : DirichletCharacter ℂ 4 :=
  if σ = 1 then 1 else ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

theorem twistSignSectorCharacter_isQuadratic (σ : ℤ) :
    (twistSignSectorCharacter σ).IsQuadratic := by
  unfold twistSignSectorCharacter
  split_ifs
  · intro a
    by_cases h : IsUnit a
    · exact Or.inr (Or.inl (MulChar.one_apply h))
    · exact Or.inl (MulChar.map_nonunit 1 h)
  · exact ZMod.isQuadratic_χ₄.comp _

theorem twistSignSectorCharacter_apply {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {p : ℕ}
    (hp : p.Coprime 2) :
    twistSignSectorCharacter σ (p : ZMod 4) = (jacobiSym σ p : ℂ) := by
  have h4 : p.Coprime 4 := Nat.Coprime.mul_right hp hp
  rcases hσ with rfl | rfl
  · rw [twistSignSectorCharacter, ite_eq_left rfl,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h4), jacobiSym.one_left, Int.cast_one]
  · rw [twistSignSectorCharacter, ite_eq_right (by decide : (-1 : ℤ) ≠ 1),
      jacobiSym.at_neg_one hp.odd_of_right]
    rfl

/-- At an argument coprime to its level a quadratic character sees its
squarefree part, as in the numerator of (2.9). -/
theorem quadraticCharacter_apply_squarefreePart {m r : ℕ}
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic) (hr : r ≠ 0) (hrm : r.Coprime m) :
    ψ (r : ZMod m) = ψ (squarefreePart r : ZMod m) := by
  have hdvd : squarePart r ∣ r :=
    (dvd_pow_self (squarePart r) (by decide : (2 : ℕ) ≠ 0)).trans
      ⟨squarefreePart r, by rw [mul_comm, squarefreePart_mul_squarePart r hr]⟩
  have hunit : IsUnit (squarePart r : ZMod m) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hrm.coprime_dvd_left hdvd)
  have hsq : ψ (squarePart r : ZMod m) ^ (2 : ℕ) = 1 := by
    rw [← ψ.pow_apply' (by decide : (2 : ℕ) ≠ 0), hψ.sq_eq_one, MulChar.one_apply hunit]
  conv_lhs => rw [← squarefreePart_mul_squarePart r hr]
  rw [Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hsq, mul_one]

/-- For either sign of the squarefree twist, the actual unitary twist
coefficients convolved with the correction in (2.9) agree with the actual
character and correction coefficients in (2.10). -/
theorem actualTwistColumn_eq_actualRow {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {m : ℕ} (ψ : DirichletCharacter ℂ m) {n r : ℕ}
    (hn : n ≠ 0) (hr : r ≠ 0)
    (hnB : n.Coprime (2 * I.conductor E)) (hrB : r.Coprime (2 * I.conductor E))
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    let d : ℤ := σ * (squarefreePart r : ℤ)
    ψ (r : ZMod m) * (incompleteTwistCoefficients I E d *
      sCorrectionCoefficients P E d (squarePart r)) n =
      twistSignSectorCharacter σ (n : ZMod 4) *
        wRowCoefficients (P.alpha E) (P.beta E) ψ (B := 2 * I.conductor E)
          (rowJacobiCharacter ψ n) n r := by
  let B := 2 * I.conductor E
  let S := n.primeFactors ∪ r.primeFactors
  let d : ℤ := σ * (squarefreePart r : ℤ)
  let ξ := twistSignSectorCharacter σ
  let e (p : ℕ) : ℂ :=
    ξ (p : ZMod 4) * (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ)
  let γ (p : ℕ) : ℂ := jacobiSym d p
  let A := incompleteTwistCoefficients I E d
  have hdabs : d.natAbs = squarefreePart r := by
    rcases hσ with rfl | rfl <;> simp [d]
  have hd : d ≠ 0 := fun h => (squarefree_squarefreePart r).ne_zero (by
    simpa [h] using hdabs.symm)
  have hs : Squarefree d.natAbs := hdabs.symm ▸ squarefree_squarefreePart r
  have hpS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p.Coprime B := by
    rcases Finset.mem_union.mp hp with h | h
    · exact ⟨Nat.prime_of_mem_primeFactors h, hnB.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h)⟩
    · exact ⟨Nat.prime_of_mem_primeFactors h, hrB.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h)⟩
  have hp2 p (hp : p ∈ S) : p.Coprime 2 :=
    (Nat.coprime_mul_iff_right.mp (hpS p hp).2).1
  have he p (hp : p ∈ S) : e p ^ 2 = 1 :=
    columnSign_sq ξ (twistSignSectorCharacter_isQuadratic σ) hr (hpS p hp).1
      (Nat.Coprime.mul_right (hp2 p hp) (hp2 p hp))
  have hγ p (hp : p ∈ S) : γ p = if Even (r.factorization p) then e p else 0 :=
    jacobiSym_twistColumn ξ σ hr (hpS p hp).1 (twistSignSectorCharacter_apply hσ (hp2 p hp))
  have hLocal p (hp : p ∈ S) :
      PowerSeries.mk (fun j => A (p ^ j)) =
        if Even (r.factorization p) then
          BivariateEulerMatch.columnXFactor (e p * P.alpha E p) (e p * P.beta E p) else 1 := by
    obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p (hpS p hp).1
    have hc := (hpS (rationalPlacePrime v) hp).2
    have H := primeExpansion_incompleteTwistCoefficients P E hd hs v hc (hgood v hc)
    change PowerSeries.mk (fun j => A (rationalPlacePrime v ^ j)) =
      BivariateEulerMatch.columnXFactor
        (γ (rationalPlacePrime v) * P.alpha E (rationalPlacePrime v))
        (γ (rationalPlacePrime v) * P.beta E (rationalPlacePrime v)) at H
    rw [H, hγ (rationalPlacePrime v) hp]
    by_cases h : Even (r.factorization (rationalPlacePrime v)) <;> simp [h]
  have hψ : ψ (r : ZMod m) = ∏ p ∈ S, ψ (p : ZMod m) ^ r.factorization p := by
    calc
      _ = ∏ p ∈ r.primeFactors, ψ (p : ZMod m) ^ r.factorization p := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hr]
        simp only [Nat.cast_prod, Nat.cast_pow, map_prod, map_pow]
      _ = _ := by
        apply Finset.prod_subset Finset.subset_union_right
        intro p _ hp
        have hz : r.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
        rw [hz, pow_zero]
  have hColumn := mul_columnCorrection_eq_signed_columns A
    (incompleteTwistCoefficients_isMultiplicative I E d) (P.alpha E) (P.beta E) γ e
    hn hr he hγ hLocal
  change (A * sCorrectionCoefficients P E d (squarePart r)) n = _ at hColumn
  change ψ (r : ZMod m) * (A * sCorrectionCoefficients P E d (squarePart r)) n = _
  rw [hColumn, hψ, ← Finset.prod_mul_distrib]
  refine (Finset.prod_congr rfl (fun p _ => ?_)).trans
    (wRowCoefficients_eq_signed_columns_of_coprime (P.alpha E) (P.beta E) ψ ξ hn hr hnB hrB
      (fun p hp => P.satake_product E p (hpS p hp).1 (hpS p hp).2))
  change ψ (p : ZMod m) ^ r.factorization p *
      (coeff (n.factorization p) (BivariateEulerMatch.columnCoefficients p
        (P.alpha E p) (P.beta E p) (r.factorization p)) * e p ^ n.factorization p) =
    (coeff (n.factorization p) (BivariateEulerMatch.columnCoefficients p
      (P.alpha E p) (P.beta E p) (r.factorization p)) * e p ^ n.factorization p) *
      ψ (p : ZMod m) ^ r.factorization p
  exact mul_comm _ _

end

end AbcLFunctions.DirichletSide
