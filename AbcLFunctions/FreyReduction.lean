import AbcLFunctions.Arithmetic
import AbcLFunctions.FreyPeriod

/-! Instantiating the arithmetic reduction with the Frey curves. -/

namespace AbcLFunctions

open scoped BigOperators

noncomputable section

/-- Hypothesis 1.1, using the period integral of a least-discriminant integral
model and with the Goldfeld–Szpiro constant uniform in the curve. -/
structure CurveInvariants.Hypothesis11 (I : CurveInvariants) : Prop where
  bsd : ∀ E, I.centralValue E ≠ 0 →
    I.centralValue E =
      (I.shaOrder E : ℝ) * minimalDifferentialPeriod E * I.tamagawaProduct E /
        (I.torsionOrder E : ℝ) ^ 2
  goldfeldSzpiro : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ E,
    I.centralValue E ≠ 0 → (I.shaOrder E : ℝ) ≤ C * (I.conductor E : ℝ) ^ (1 / 2 + ε)

/-- Theorem 4.1 allows any nonzero squarefree twisting parameter. -/
def SquarefreeTwist (d : ℤ) : Prop := d ≠ 0 ∧ Squarefree d.natAbs

/-- Arithmetic data on the Frey family, with the twist taken over `ℚ`. -/
def freyArithmetic (I : CurveInvariants) : FreyArithmeticData AbcTriple ℤ where
  height t := t.c
  conductor t := I.conductor (freyCurve t)
  radical t := t.rad
  twistSize _ d := d.natAbs
  twistConductor t d := I.conductor (twistAt (freyCurve t) d)
  centralValue t d := I.centralValue (twistAt (freyCurve t) d)
  sha t d := I.shaOrder (twistAt (freyCurve t) d)
  period t d := minimalDifferentialPeriod (twistAt (freyCurve t) d)
  tamagawa t d := I.tamagawaProduct (twistAt (freyCurve t) d)
  torsion t d := I.torsionOrder (twistAt (freyCurve t) d)
  discriminant t d := leastIntegralDiscriminant (twistAt (freyCurve t) d)
  admissible _ d := SquarefreeTwist d

/-- Frey curve and minimal model results used in §4.1. -/
structure FreyEstimates (I : CurveInvariants) : Prop where
  conductor : ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
    (I.conductor (freyCurve t) : ℝ) ≤ C * (t.rad : ℝ)
  twistConductor : ∃ C : ℝ, 0 < C ∧ ∀ (t : AbcTriple) (d : ℤ),
    SquarefreeTwist d →
    (I.conductor (twistAt (freyCurve t) d) : ℝ) ≤
      C * (I.conductor (freyCurve t) : ℝ) * (d.natAbs : ℝ) ^ (2 : ℕ)
  tamagawa_local : ∀ (t : AbcTriple) (d : ℤ), SquarefreeTwist d →
    let E := twistAt (freyCurve t) d
    let n := leastIntegralDiscriminant E
    ∃ c : ℕ → ℕ, I.tamagawaProduct E = ∏ p ∈ n.primeFactors, c p ∧
      ∀ p ∈ n.primeFactors, c p ≤ 4 * n.factorization p

theorem FreyEstimates.toArithmetic {I : CurveInvariants} (h : FreyEstimates I) :
    (freyArithmetic I).Estimates where
  height_one_le t := by
    change (1 : ℝ) ≤ (t.c : ℝ)
    exact_mod_cast (show 1 ≤ t.c from t.c_pos)
  conductor_one_le t := by
    change (1 : ℝ) ≤ (I.conductor (freyCurve t) : ℝ)
    exact_mod_cast (show 1 ≤ I.conductor (freyCurve t) from I.conductor_pos _)
  radical_one_le t := by
    change (1 : ℝ) ≤ (t.rad : ℝ)
    exact_mod_cast t.one_le_rad
  size_one_le t d hd := by
    change (1 : ℝ) ≤ (d.natAbs : ℝ)
    exact_mod_cast (show 1 ≤ d.natAbs from Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd.1))
  twistConductor_nonneg := by intro t d _; exact Nat.cast_nonneg _
  sha_nonneg := by intro t d _; exact Nat.cast_nonneg _
  period_nonneg t d _ := minimalDifferentialPeriod_nonneg _
  tamagawa_nonneg := by intro t d _; exact Nat.cast_nonneg _
  torsion_one_le t d _ := by
    change (1 : ℝ) ≤ (I.torsionOrder (twistAt (freyCurve t) d) : ℝ)
    exact_mod_cast (show 1 ≤ I.torsionOrder (twistAt (freyCurve t) d) from I.torsionOrder_pos _)
  discriminant_nonneg := by intro t d _; exact Nat.cast_nonneg _
  conductor_le := h.conductor
  twistConductor_le := h.twistConductor
  period_le := by
    obtain ⟨C, hC, hbound⟩ := minimalDifferentialPeriod_freyTwist_uniform
    exact ⟨C, hC, fun t d hd => hbound t d hd.1 hd.2⟩
  discriminant_le t d hd := leastIntegralDiscriminant_freyTwist_uniform t d hd.1
  tamagawa_le δ hδ := by
    obtain ⟨C, hC, hbound⟩ := tamagawaProduct_le_of_local_bounds hδ
    refine ⟨C, hC, fun t d hd => ?_⟩
    let E := twistAt (freyCurve t) d
    let n := leastIntegralDiscriminant E
    obtain ⟨c, hc, hlocal⟩ := h.tamagawa_local t d hd
    change (I.tamagawaProduct E : ℝ) ≤ C * (n : ℝ) ^ δ
    rw [show I.tamagawaProduct E = ∏ p ∈ n.primeFactors, c p from hc]
    exact hbound n c (leastIntegralDiscriminant_pos E).ne' hlocal

/-- Theorem 4.1 on the actual Frey family. The chosen twists satisfy (4.1) and the BSD formula. -/
theorem theorem4_1 {I : CurveInvariants} (hFrey : FreyEstimates I)
    (hTwists : (freyArithmetic I).TwistBounds 0) :
    AbcConjecture :=
  (freyArithmetic I).theorem_4_1 hFrey.toArithmetic hTwists

/-- Apply rank-zero BSD and Goldfeld–Szpiro to the same twist supplied by the analytic argument. -/
theorem freyTwistBounds_of_smallTwists {I : CurveInvariants}
    (hBSD : I.Hypothesis11) (θ : ℝ)
    (hTwists : ∀ η : ℝ, 0 < η → ∃ D : ℝ, 0 < D ∧ ∃ B : ℝ, 0 < B ∧
      ∀ t, ∃ d, TwistAdmissible (I.conductor (freyCurve t)) d ∧
        (d.natAbs : ℝ) ≤ D * (I.conductor (freyCurve t) : ℝ) ^ (2 * θ + η) ∧
        B * (I.conductor (freyCurve t) : ℝ) ^ (-η) ≤ I.centralValue (twistAt (freyCurve t) d)) :
    (freyArithmetic I).TwistBounds θ := by
  intro η hη
  obtain ⟨D, hD, B, hB, htwist⟩ := hTwists η hη
  obtain ⟨S, hS, hsha⟩ := hBSD.goldfeldSzpiro η hη
  refine ⟨D, B, S, hD, hB, hS, fun t => ?_⟩
  obtain ⟨d, hd, hsize, hvalue⟩ := htwist t
  have hN : (0 : ℝ) < I.conductor (freyCurve t) := by
    exact_mod_cast I.conductor_pos (freyCurve t)
  have hnonzero : I.centralValue (twistAt (freyCurve t) d) ≠ 0 :=
    ((mul_pos hB (Real.rpow_pos_of_pos hN (-η))).trans_le hvalue).ne'
  exact ⟨d, ⟨hd.1, hd.2.1⟩, hsize, hvalue, hsha _ hnonzero, hBSD.bsd _ hnonzero⟩

end
end AbcLFunctions
