import ProjectRidout
import AbcLFunctions.Remark42Height
import FreyTateBridge

namespace AbcLFunctions

/-- The bounded-conductor Frey family is finite for its actual Tate-algorithm
conductor. -/
theorem finite_frey_triples_of_bounded_algorithmicConductor (B : ℝ) :
    {t : AbcTriple | (curveAlgorithmicConductor (freyCurve t) : ℝ) < B}.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let S := (Finset.Icc 2 (2*M)).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  apply (AbcTriple.finite_triples_of_ridout S hS fun α _ τ =>
    AbcTriple.ridoutSolutions_finite_of_multiplaceRoth
      AbcTriple.rationalMultiplaceRoth_unconditional S hS α τ).subset
  intro t ht p hp
  have hN : curveAlgorithmicConductor (freyCurve t) ≤ M := by
    exact_mod_cast (show (curveAlgorithmicConductor (freyCurve t) : ℝ) < B from ht).trans hM |>.le
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hprod := mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
  have hd : p ∣ t.rad := (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hprime hprod).mpr
    (Nat.dvd_of_mem_primeFactors hp)
  have hpN := hd.trans (abcRad_dvd_twice_algorithmicConductor t)
  have hpos := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero (freyCurve t))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le,
    (Nat.le_of_dvd (Nat.mul_pos (by decide) hpos) hpN).trans (Nat.mul_le_mul_left 2 hN)⟩, hprime⟩

/-- Assemble the existing averaged-Sha implication using actual bounded
conductor finiteness, whenever the invariant family has the Frey conductor. -/
theorem remark42_abc_of_average_sha_algorithmicConductor {I : CurveInvariants}
    (hc : ∀ t, I.conductor (freyCurve t) = curveAlgorithmicConductor (freyCurve t))
    (D : DoubleDirichlet I) (M : FirstMomentInputs D)
    (hLin : Hypothesis12 D) (hF : FreyEstimates I)
    (bsd : Remark42BSD I) (hrank : ∀ E, I.centralValue E ≠ 0 → Finite E.val.toAffine.Point)
    {u : ℝ} (hu : 0 < u) (avg : Remark42AverageSha I u)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧
      ∀ t, b*(I.conductor (freyCurve t) : ℝ)^(-δ) ≤ M.residue (freyCurve t)) : AbcConjecture := by
  apply remark42_abc_of_average_sha D M hLin hF bsd hrank hu avg _ lower
  intro B
  simpa only [hc] using finite_frey_triples_of_bounded_algorithmicConductor B

#print axioms finite_frey_triples_of_bounded_algorithmicConductor
#print axioms remark42_abc_of_average_sha_algorithmicConductor
end AbcLFunctions
