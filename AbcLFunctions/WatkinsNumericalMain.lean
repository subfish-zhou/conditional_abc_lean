import AbcLFunctions.WatkinsEulerTransfer
import AbcLFunctions.SmallAdjointTwistSupport
import AbcLFunctions.FreyResidueLower

namespace AbcLFunctions
noncomputable section

/-- The numerical statement of Watkins for the complete Euler product and
the local good-reduction assertion used by Li–Liu–Zhai below its cutoff. -/
structure CurveWatkinsNumericalData (F : TateLevelFrickeForms) (E : RationalCurve) where
  conductor : ℕ
  conductor_le : conductor ≤ (curveAlgorithmicConductor E)^2
  badRoots : ℕ → List ℂ
  degree : ∀ p ∈ (2*curveAlgorithmicConductor E).primeFactors, (badRoots p).length ≤ 3
  root_norm : ∀ p ∈ (2*curveAlgorithmicConductor E).primeFactors, ∀ r ∈ badRoots p, ‖r‖ ≤ 1
  watkins : 142 ≤ conductor → 0.033 / Real.log (conductor : ℝ) ≤ ‖F.restoredAdjointValue E badRoots‖
  small : conductor < 142 → ∀ v : RationalEulerPlace, 142 < rationalPlacePrime v →
    rationalPlacePrime v ∣ curveAlgorithmicConductor E →
      rationalPlaceGoodAt (twistAt E (rationalPlacePrime v : ℤ)) v

/-- The full (3.7) lower bound using prime-by-prime good reduction in the
small-conductor branch. All finite-level constants are uniform in the family. -/
theorem TateLevelFrickeForms.residue_lower_of_watkins_prime_twists
    (F : TateLevelFrickeForms) {ι : Type*} (curve : ι → RationalCurve)
    (D : ∀ i, CurveWatkinsNumericalData F (curve i)) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ i,
      c*(curveAlgorithmicConductor (curve i) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (curve i) := by
  let U := {i : ι // 142 ≤ (D i).conductor}
  have hl := F.residue_lower_of_watkins_numerical (ι := U) (fun i => curve i.val)
    (fun i => (D i.val).badRoots) (fun i => (D i.val).conductor)
    (fun i => (D i.val).conductor_le) (fun i => (D i.val).degree)
    (fun i => (D i.val).root_norm) (fun i => (D i.val).watkins)
    ⟨1,zero_lt_one,fun i hi => False.elim ((Nat.not_lt.mpr i.property) hi)⟩
  intro δ hδ
  let B := 2^8*3^5*(Nat.factorial 142)^2
  obtain ⟨a,ha,hl'⟩ := hl δ hδ
  obtain ⟨b,hb,hs⟩ := F.residue_lower_of_bounded_twist B hδ
  refine ⟨min a b,lt_min ha hb,fun i => ?_⟩
  by_cases hi : 142 ≤ (D i).conductor
  · exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans (hl' ⟨i,hi⟩)
  have hsmall := (D i).small (Nat.lt_of_not_ge hi)
  obtain ⟨hfree,hdiv⟩ := largeBadPrimeTwist_squarefree_dvd (curve i)
  have hbounded := largeBadPrimeTwist_conductor_dvd (curve i) fun v hp hv =>
    (largeBadPrimeTwist_goodAt_iff_prime_twist (curve i) v hp hv).mpr (hsmall v hp hv)
  apply (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
  apply hs (curve i) (largeBadPrimeTwist (curve i) : ℤ) (Int.natCast_ne_zero.mpr hfree.ne_zero)
  · simpa only [Int.natAbs_natCast] using hfree
  · simpa only [Int.natAbs_natCast] using hdiv.trans (dvd_mul_left _ 2)
  · exact Nat.le_of_dvd (show 0 < B by dsimp [B]; positivity) hbounded

/-- Theorem 3.1 on all rational elliptic curves from the stated numerical
Watkins input, the local prime twist assertion and Hypothesis 1.2. -/
theorem theorem3_1_of_watkins_prime_twists (F : TateLevelFrickeForms)
    (D : ∀ E : RationalCurve, CurveWatkinsNumericalData F E)
    (hLin : Hypothesis12 F.paperDoubleDirichlet) :
    HasUniformTwistBounds curveAlgorithmicConductor
      (fun E d => F.bsdInvariants.centralValue (twistAt E d)) := by
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  have h := F.residue_lower_of_watkins_prime_twists id D
  have hN (E : RationalCurve) : F.bsdInvariants.conductor E = curveAlgorithmicConductor E := rfl
  simpa only [HasUniformTwistBounds, id_eq, hN, mul_zero, zero_add] using
    theorem3_1_for_family_with_loss_of_residue_lower M id h (θ := 0) hLin

/-- For Theorem 1.3 the same numerical inputs suffice on the nonintegral-j
Frey family alone, with the paper's two conjectural hypotheses. -/
theorem theorem1_3_of_watkins_prime_twists (F : TateLevelFrickeForms)
    (D : ∀ t : {t : AbcTriple // ¬IsIntegral ℤ (freyJ t)}, CurveWatkinsNumericalData F (freyCurve t.val))
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  apply theorem1_3_of_incompleteAdjoint_lower F _ hBSD hLin
  intro δ hδ
  obtain ⟨c,hc,h⟩ := F.residue_lower_of_watkins_prime_twists (fun t : {t : AbcTriple // ¬IsIntegral ℤ (freyJ t)} => freyCurve t.val) D δ hδ
  exact ⟨c,hc,fun t ht => h ⟨t,ht⟩⟩

end
end AbcLFunctions
