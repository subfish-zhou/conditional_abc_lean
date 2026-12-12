import AbcLFunctions.BoundedConductorResidue
import TauCeti.NumberTheory.ModularForms.SturmBound

/-! Bounded-conductor residues from the attached cusp forms alone. -/
namespace AbcLFunctions
open Set UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm
noncomputable section

private def sturmLimit (n : ℕ) :=
  ((2 : ℤ) * (Nat.card (𝒮ℒ ⧸ (Gamma0 n : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ) : ℤ)).toNat / 12

private def formAtLevel (F : TateLevelFrickeForms) (E : RationalCurve) {n : ℕ}
    (hn : curveAlgorithmicConductor E = n) : Gamma0WeightTwo n := hn ▸ F.form E

private theorem formAtLevel_coeff (F : TateLevelFrickeForms) (E : RationalCurve) {n : ℕ}
    (hn : curveAlgorithmicConductor E = n) (i : ℕ) :
    (qExpansion 1 (formAtLevel F E hn)).coeff i = (E.val.LFunction i : ℂ) := by
  subst n
  exact F.coeff_eq E i

private theorem same_residue_of_sturm_coefficients (F : TateLevelFrickeForms) {n : ℕ} [NeZero n]
    {E G : RationalCurve} (hE : curveAlgorithmicConductor E = n) (hG : curveAlgorithmicConductor G = n)
    (hc : ∀ i ≤ sturmLimit n, E.val.LFunction i = G.val.LFunction i) :
    F.incompleteAdjointResidue E = F.incompleteAdjointResidue G := by
  let f := formAtLevel F E hE
  let g := formAtLevel F G hG
  have heq : (f : ModularForm (Gamma0 n) 2) = (g : ModularForm (Gamma0 n) 2) := by
    apply TauCeti.ModularForm.eq_of_sturm_bound
    intro i hi
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0]
    change (qExpansion 1 (formAtLevel F E hE)).coeff i = (qExpansion 1 (formAtLevel F G hG)).coeff i
    rw [formAtLevel_coeff, formAtLevel_coeff, hc i hi]
  have hf : f = g := CuspForm.ext fun z =>
    congrArg (fun h : ModularForm (Gamma0 n) 2 => h z) heq
  apply F.incompleteAdjointResidue_congr (hE.trans hG.symm)
  intro p _ _
  rw [← formAtLevel_coeff F E hE, ← formAtLevel_coeff F G hG]
  exact congrArg (fun h : Gamma0WeightTwo n => (qExpansion 1 h).coeff p) hf

private def sturmWord (B : ℕ) (E : RationalCurve) :
    Fin (B+1) → Finset.Icc (-((B : ℤ)^3)) ((B : ℤ)^3) := fun i => by
  refine ⟨E.val.LFunction i.val, Finset.mem_Icc.mpr ?_⟩
  by_cases hi : i.val = 0
  · simp [hi]
  · have h := norm_rationalLFunction_le_cube E hi
    rw [Complex.norm_intCast] at h
    have hb : (i.val : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
    have h' : |(E.val.LFunction i.val : ℝ)| ≤ (B : ℝ)^3 :=
      h.trans (pow_le_pow_left₀ (by positivity) hb _)
    exact_mod_cast abs_le.mp h'

private theorem sturm_residue_lower_level (F : TateLevelFrickeForms) (n : ℕ) [NeZero n] :
    ∃ b : ℝ, 0 < b ∧ ∀ E, curveAlgorithmicConductor E = n → b ≤ F.incompleteAdjointResidue E := by
  classical
  let B := sturmLimit n
  let Word := Fin (B+1) → Finset.Icc (-((B : ℤ)^3)) ((B : ℤ)^3)
  let represents (w : Word) (E : RationalCurve) := curveAlgorithmicConductor E = n ∧ sturmWord B E = w
  let value (w : Word) := if h : ∃ E, represents w E then F.incompleteAdjointResidue h.choose else 1
  let values := insert (1 : ℝ) (Finset.univ.image value)
  have hne : values.Nonempty := Finset.insert_nonempty ..
  have hpos (x : ℝ) (hx : x ∈ values) : 0 < x := by
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact zero_lt_one
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h
      dsimp only [value]
      split
      · exact F.incompleteAdjointResidue_pos _
      · exact zero_lt_one
  refine ⟨values.min' hne, hpos _ (values.min'_mem hne), fun E he => ?_⟩
  let w := sturmWord B E
  have hex : ∃ G, represents w G := ⟨E, he, rfl⟩
  have hval : value w = F.incompleteAdjointResidue E := by
    rw [show value w = F.incompleteAdjointResidue hex.choose by simp only [value, dite_eq_left hex]]
    apply same_residue_of_sturm_coefficients F hex.choose_spec.1 he
    intro i hi
    exact congrArg Subtype.val (congrFun hex.choose_spec.2 ⟨i, Nat.lt_succ_of_le hi⟩)
  rw [← hval]
  exact values.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩))

/-- Finitely many initial integral coefficients distinguish the attached forms at each
level. This gives a common positive lower bound for every curve of conductor at most B. -/
theorem TateLevelFrickeForms.residue_lower_bounded_by_sturm (F : TateLevelFrickeForms) (B : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∀ E, curveAlgorithmicConductor E ≤ B → b ≤ F.incompleteAdjointResidue E := by
  induction B with
  | zero =>
    exact ⟨1, zero_lt_one, fun E h => (curveAlgorithmicConductor_ne_zero E (Nat.le_zero.mp h)).elim⟩
  | succ n ih =>
    obtain ⟨b, hb, hsmall⟩ := ih
    obtain ⟨c, hc, hlevel⟩ := sturm_residue_lower_level F (n+1)
    refine ⟨min b c, lt_min hb hc, fun E h => ?_⟩
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact (min_le_left b c).trans (hsmall E (Nat.le_of_lt_succ h))
    · exact (min_le_right b c).trans (hlevel E h)

/-- The Frey-family lower estimate is only needed above a threshold depending on δ. -/
theorem theorem1_3_of_eventual_incompleteAdjoint_lower (F : TateLevelFrickeForms) :
    (∀ δ : ℝ, 0 < δ → ∃ (B : ℕ) (c : ℝ), 0 < c ∧ ∀ t : AbcTriple,
      ¬ IsIntegral ℤ (freyJ t) → B < curveAlgorithmicConductor (freyCurve t) →
      c * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t)) →
    F.Hypothesis11 → Hypothesis12 F.paperDoubleDirichlet → AbcConjecture := by
  intro large
  apply theorem1_3_of_incompleteAdjoint_lower F
  intro δ hδ
  obtain ⟨B, c, hc, hlarge⟩ := large δ hδ
  obtain ⟨b, hb, hsmall⟩ := F.residue_lower_bounded_by_sturm B
  refine ⟨min b c, lt_min hb hc, fun t ht => ?_⟩
  let N := curveAlgorithmicConductor (freyCurve t)
  change min b c * (N : ℝ)^(-δ) ≤ _
  have hN : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero (freyCurve t))
  by_cases h : N ≤ B
  · exact (mul_le_of_le_one_right (lt_min hb hc).le
      (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hδ.le))).trans
        ((min_le_left b c).trans (hsmall _ h))
  · exact (mul_le_mul_of_nonneg_right (min_le_right b c) (by positivity)).trans
      (hlarge t ht (lt_of_not_ge h))

end
end AbcLFunctions
