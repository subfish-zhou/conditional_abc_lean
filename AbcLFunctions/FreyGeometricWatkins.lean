import AbcLFunctions.FreySymmetricSquareRamification
import AbcLFunctions.WatkinsEulerTransfer

namespace AbcLFunctions
noncomputable section

/-- The support of the actual geometric representation bounds the Tate level.
In particular Q < 142 forces N ≤ 36096 in the Frey family. -/
theorem frey_conductor_dvd_of_geometric_unramified_outside (t : AbcTriple)
    {Q : ℕ} (hQ : Q ≠ 0) (haway : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ p ∣ Q →
      FreyTateSymmetricSquareUnramified t p) :
    curveAlgorithmicConductor (freyCurve t) ∣ 2^8 * Q :=
  frey_conductor_dvd_of_odd_bad_support t hQ
    (frey_odd_bad_prime_dvd_of_unramified_outside t Q haway)

/-- Numerical data for the complete symmetric-square Euler product. The
level compatibility refers to the degree-two action on the actual Tate module. -/
structure FreyWatkinsEulerData (F : TateLevelFrickeForms) (t : AbcTriple) where
  conductor : ℕ
  conductor_pos : 0 < conductor
  conductor_le : conductor ≤ (curveAlgorithmicConductor (freyCurve t))^2
  unramified : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ¬ p ∣ conductor →
    FreyTateSymmetricSquareUnramified t p
  badRoots : ℕ → List ℂ
  degree : ∀ p ∈ (2*curveAlgorithmicConductor (freyCurve t)).primeFactors, (badRoots p).length ≤ 3
  root_norm : ∀ p ∈ (2*curveAlgorithmicConductor (freyCurve t)).primeFactors,
    ∀ r ∈ badRoots p, ‖r‖ ≤ 1
  watkins : 142 ≤ conductor → 0.033 / Real.log (conductor : ℝ) ≤
    ‖F.restoredAdjointValue (freyCurve t) badRoots‖

/-- Above a fixed elliptic level the actual ramification forces the Watkins
large-conductor case. This uses no small-conductor value or twisting input. -/
theorem TateLevelFrickeForms.frey_residue_lower_of_geometric_watkins
    (F : TateLevelFrickeForms)
    (D : ∀ t : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}, FreyWatkinsEulerData F t.val) :
    F.EventualFreyResidueLower := by
  let T := {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}
  let U := {t : T // 142 ≤ (D t).conductor}
  have h := F.residue_lower_of_watkins_numerical (ι := U) (fun t => freyCurve t.val.val)
    (fun t => (D t.val).badRoots) (fun t => (D t.val).conductor)
    (fun t => (D t.val).conductor_le) (fun t => (D t.val).degree)
    (fun t => (D t.val).root_norm) (fun t => (D t.val).watkins)
    ⟨1, zero_lt_one, fun t ht => False.elim ((Nat.not_lt_of_ge t.property) ht)⟩
  intro δ hδ
  obtain ⟨c,hc,hl⟩ := h δ hδ
  refine ⟨36096,c,hc,fun t hj hN => ?_⟩
  let s : T := ⟨t,hj⟩
  have hdiv := frey_conductor_dvd_of_geometric_unramified_outside t
    (D s).conductor_pos.ne' (D s).unramified
  have hle := Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < (2:ℕ)^8) (D s).conductor_pos) hdiv
  have hlarge : 142 ≤ (D s).conductor := by omega
  exact hl ⟨s,hlarge⟩

/-- Theorem 1.3 with the small-conductor branch obtained from the geometric
Tate module. The complete Euler data and its large-conductor estimate are explicit. -/
theorem theorem1_3_of_geometric_watkins (F : TateLevelFrickeForms)
    (D : ∀ t : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}, FreyWatkinsEulerData F t.val)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture :=
  theorem1_3_of_eventual_incompleteAdjoint_lower F
    (F.frey_residue_lower_of_geometric_watkins D) hBSD hLin

end
end AbcLFunctions
