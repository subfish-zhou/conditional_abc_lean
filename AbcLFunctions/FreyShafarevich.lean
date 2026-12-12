import AbcLFunctions.Remark42SUnits
import Mathlib.Algebra.Polynomial.Roots

/-! The finite fibres of the Frey j-map link the bounded-conductor step of
Remark 4.2 to Shafarevich finiteness, also used in Lemma 3.3. -/
namespace AbcLFunctions
open Polynomial WeierstrassCurve
noncomputable section

private def freyRatio (t : AbcTriple) : ℚ :=
  ⟨t.a, t.c, t.c_pos.ne', by simpa using t.coprime_ac⟩

private theorem freyRatio_injective : Function.Injective freyRatio := by
  intro t u h
  have ha : (t.a : ℤ) = u.a := congrArg Rat.num h
  have hc : t.c = u.c := congrArg Rat.den h
  have he := t.add_eq
  have he' := u.add_eq
  have hb : t.b = u.b := by omega
  cases t
  cases u
  simp_all

private def freyJPolynomial (J : ℚ) : ℚ[X] :=
  C 256 * (1-X+X^2)^3 - C J * X^2 * (1-X)^2

private theorem freyJPolynomial_ne_zero (J : ℚ) : freyJPolynomial J ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval (0 : ℚ)) h
  norm_num [freyJPolynomial] at this

private theorem freyRatio_isRoot (t : AbcTriple) :
    (freyJPolynomial (freyJ t)).IsRoot (freyRatio t) := by
  let _ := (freyCurve t).property
  have hratio : freyRatio t = (t.a : ℚ)/t.c := (freyRatio t).num_div_den.symm
  have ha : (0 : ℚ) < t.a := by exact_mod_cast t.a_pos
  have hb : (0 : ℚ) < t.b := by exact_mod_cast t.b_pos
  rw [Polynomial.IsRoot, freyJPolynomial, hratio]
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_one]
  unfold freyJ
  rw [j_eq]
  change 256 * _ - ((freyModel t.a t.b).Δ⁻¹ * (freyModel t.a t.b).c₄^3) * _ * _ = 0
  rw [freyModel_discriminant, ← t.add_eq]
  push_cast
  simp only [freyModel, c₄, b₂, b₄]
  have hab : (t.a : ℚ) + t.b ≠ 0 := (add_pos ha hb).ne'
  field_simp [ha.ne', hb.ne', hab]
  ring

/-- Each rational j-invariant is represented by finitely many primitive positive Frey triples. -/
theorem freyJ_finite_fiber (J : ℚ) : {t : AbcTriple | freyJ t = J}.Finite := by
  apply Set.Finite.of_injOn (f := freyRatio)
    (t := {x | (freyJPolynomial J).IsRoot x}) _ freyRatio_injective.injOn
    (Polynomial.finite_setOfPred_isRoot (freyJPolynomial_ne_zero J))
  intro t ht
  exact (show freyJ t = J from ht) ▸ freyRatio_isRoot t

/-- The needed consequence of Shafarevich finiteness for curves over the rationals:
only finitely many j-invariants occur with good reduction outside a fixed finite set. -/
def ShafarevichFiniteJ : Prop :=
  ∀ S : Finset ℕ, {j : ℚ | ∃ E : RationalCurve,
    (∀ v : RationalEulerPlace, rationalPlacePrime v ∉ S → rationalPlaceGoodAt E v) ∧
    (letI := E.property; E.val.j = j)}.Finite

/-- Shafarevich's theorem in its usual form gives a finite list of
rational isomorphism class representatives outside a finite bad set. -/
theorem shafarevichFiniteJ_of_representatives
    (h : ∀ S : Finset ℕ, ∃ R : Finset RationalCurve, ∀ E : RationalCurve,
      (∀ v : RationalEulerPlace, rationalPlacePrime v ∉ S → rationalPlaceGoodAt E v) →
      ∃ E' ∈ R, ∃ C : VariableChange ℚ, C • E.val = E'.val) : ShafarevichFiniteJ := by
  intro S
  obtain ⟨R,hR⟩ := h S
  let j (E : RationalCurve) : ℚ := letI := E.property; E.val.j
  apply (R.finite_toSet.image j).subset
  rintro J ⟨E, hgood, rfl⟩
  obtain ⟨E',hE',C,hC⟩ := hR E hgood
  refine ⟨E',hE',?_⟩
  let _ := E.property
  simp [j, ← hC]

theorem remark42_bounded_conductor_of_shafarevich (F : TateLevelFrickeForms)
    (h : ShafarevichFiniteJ) : Remark42BoundedConductor F.bsdInvariants := by
  intro B
  obtain ⟨M,hM⟩ := exists_nat_gt B
  let S := Finset.range (M+1)
  apply ((h S).biUnion (fun j _ => freyJ_finite_fiber j)).subset
  intro t ht
  apply Set.mem_iUnion₂.mpr
  refine ⟨freyJ t, ⟨freyCurve t, ?_, rfl⟩, rfl⟩
  intro v hv
  apply (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor _ _).mpr
  intro hd
  apply hv
  have hN : curveAlgorithmicConductor (freyCurve t) ≤ M := by
    exact_mod_cast ((show (curveAlgorithmicConductor (freyCurve t) : ℝ) < B from ht).trans hM).le
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd
    (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) hd).trans hN))

end
end AbcLFunctions
