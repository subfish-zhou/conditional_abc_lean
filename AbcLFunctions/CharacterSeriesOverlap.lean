import AbcLFunctions.SeriesOverlap
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! Summation in either order with an arbitrary auxiliary coefficient character. -/

namespace AbcLFunctions.DirichletSide

open scoped BigOperators LSeries.notation
open ArithmeticFunction

noncomputable section

/-- The column of (2.9) for `ψ,ξ`, with the two coefficient twists written separately.
The first L-series is the Dirichlet twist of the actual incomplete elliptic L-series;
the second is the twist of its finite correction polynomial. -/
def characterColumnTerm {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    {m k : ℕ} (ψ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ k) (s w : ℂ) (r : ℕ) : ℂ :=
  if r ≠ 0 ∧ r.Coprime (2 * I.conductor E) then
    let d : ℤ := squarefreePart r
    let χ : ℕ → ℂ := fun n => ξ (n : ZMod k)
    ψ (r : ZMod m) / (r : ℂ)^w *
      (LSeries (χ * (incompleteTwistCoefficients I E d : ℕ → ℂ)) s *
        LSeries (χ * (sCorrectionCoefficients P E d (squarePart r) : ℕ → ℂ)) s)
  else 0

set_option maxHeartbeats 700000 in
/-- The common-domain identity for all auxiliary characters in the second slot of
Lemma 2.1. The equality to the primitive-twist Fricke continuation is a separate issue. -/
theorem characterColumnSum_eq_wSectorSeries {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {m k : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m)
    (ξ : DirichletCharacter ℂ k) (hgood : ∀ v : RationalEulerPlace,
      (rationalPlacePrime v).Coprime (2 * I.conductor E) → rationalPlaceGoodAt E v)
    {s w : ℂ} (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) :
    (∑' r, characterColumnTerm P E ψ ξ s w r) =
      ∑' n, @wSectorTerm m (m * squarefreePart n)
        ⟨mul_ne_zero (NeZero.ne m) (squarefree_squarefreePart n).ne_zero⟩
        (P.alpha E) (P.beta E) ψ (rowJacobiCharacter ψ n) (2 * I.conductor E).primeFactors
        (if n ≠ 0 ∧ n.Coprime (2 * I.conductor E) then ξ (n : ZMod k) else 0) n s w := by
  let B := 2 * I.conductor E
  have : NeZero B := ⟨mul_ne_zero (by decide) (I.conductor_pos E).ne'⟩
  let q n := m * squarefreePart n
  let hq (n : ℕ) : NeZero (q n) := ⟨mul_ne_zero (NeZero.ne m) (squarefree_squarefreePart n).ne_zero⟩
  let c (n : ℕ) : ℂ := if n ≠ 0 ∧ n.Coprime B then ξ (n : ZMod k) else 0
  let a (r : ℕ) := incompleteTwistCoefficients I E (squarefreePart r)
  let b (r : ℕ) := sCorrectionCoefficients P E (squarefreePart r) (squarePart r)
  let χ : ℕ → ℂ := fun n => ξ (n : ZMod k)
  let H (n r : ℕ) : ℂ := if r ≠ 0 ∧ r.Coprime B then χ n * (ψ (r : ZMod m) * (a r * b r) n) else 0
  have hRow (n r : ℕ) (hr : r ≠ 0) : H n r =
      c n * wRowCoefficients (P.alpha E) (P.beta E) ψ (B := B) (rowJacobiCharacter ψ n) n r := by
    have he := signedCoefficient_eq_row P E ψ (Or.inl (rfl : (1 : ℤ) = 1)) hgood n r hr
    have he' := congrArg (χ n * ·) he
    simp only [one_mul, signedRowWeight, twistSignSectorCharacter, ↓reduceIte] at he'
    by_cases hn : n ≠ 0 ∧ n.Coprime B
    · have hn4 := (Nat.coprime_mul_iff_right.mp hn.2).1
      have h4 : n.Coprime 4 := hn4.mul_right hn4
      have hunit : (1 : DirichletCharacter ℂ 4) (n : ZMod 4) = 1 :=
        MulChar.one_apply ((ZMod.isUnit_iff_coprime n 4).mpr h4)
      simpa only [H,c,χ,B,a,b, mul_ite, mul_zero, ite_eq_left hn, hunit, one_mul] using he'
    · simpa only [H,c,χ,B,a,b, mul_ite, mul_zero, ite_eq_right hn, zero_mul] using he'
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by dsimp only [c]; split; exact ξ.norm_le_one _; simp
  have hSat (n : ℕ) (hn : c n ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) := P.satake_norm E p
    (Nat.prime_of_mem_primeFactors hp) (show p.Coprime B by
      have h : n ≠ 0 ∧ n.Coprime B := by_contra fun h => hn (ite_eq_right h)
      exact h.2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  have hsum := summable_common_row_terms (B := B) (P.alpha E) (P.beta E) ψ q hq
    (rowJacobiCharacter ψ) c hc (by simp [c]) (fun n hn p hp => (hSat n hn p hp).1.le)
    (fun n hn p hp => (hSat n hn p hp).2.le) hs hw
  have heq (n r : ℕ) : LSeries.term (H n) w r = LSeries.term
      (fun j => c n * wRowCoefficients (P.alpha E) (P.beta E) ψ (B := B) (rowJacobiCharacter ψ n) n j) w r :=
    LSeries.term_congr (fun h => hRow n _ h) w r
  refine Eq.trans ?_ (tsum_eq_wSectorSeries (B := B) _ _ ψ q hq (rowJacobiCharacter ψ) c H s
    (by linarith) hRow (hsum.of_norm.congr (fun z => by rw [heq])))
  apply tsum_congr
  intro r
  by_cases hr : r ≠ 0 ∧ r.Coprime B
  · have ha := ξ.LSeriesSummable_mul (incompleteTwistCoefficients_summable I E (squarefreePart r) (by linarith : 4 < s.re))
    have hb := ξ.LSeriesSummable_mul (sCorrectionCoefficients_eval P E (squarefreePart r) (squarePart r) s).1
    have hcol : LSeries (χ * ((a r * b r : ArithmeticFunction ℂ) : ℕ → ℂ)) s =
        LSeries (χ * (a r : ℕ → ℂ)) s * LSeries (χ * (b r : ℕ → ℂ)) s := by
      rw [← ArithmeticFunction.coe_mul, ← ξ.mul_convolution_distrib, LSeries_convolution' ha hb]
    have ht (n : ℕ) : (n : ℂ)^(-s) * LSeries.term (H n) w r =
        (ψ (r : ZMod m) / (r : ℂ)^w) * LSeries.term (χ * ((a r * b r : ArithmeticFunction ℂ) : ℕ → ℂ)) s n := by
      rw [LSeries.term_of_ne_zero hr.1, show H n r = _ from ite_eq_left hr]
      by_cases hn : n = 0
      · simp [hn]
      rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg, Pi.mul_apply]
      ring
    simp only [ht, tsum_mul_left]
    rw [characterColumnTerm, ite_eq_left hr]
    exact congrArg (fun z : ℂ => ψ (r : ZMod m) / (r : ℂ)^w * z) hcol.symm
  · have hzero (n : ℕ) : LSeries.term (H n) w r = 0 := by
      by_cases hz : r = 0
      · simp [hz]
      rw [LSeries.term_of_ne_zero hz, show H n r = 0 from ite_eq_right hr, zero_div]
    simp [characterColumnTerm, B, hr, hzero]

end
end AbcLFunctions.DirichletSide
