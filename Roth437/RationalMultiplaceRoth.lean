module
public import TauCeti.NumberTheory.DiophantineApproximation.Roth.NumberField
public section

namespace AbcLFunctions.AbcTriple
open NumberField Height

/-- This declaration has the same type and body as the pinned project's
`AbcTriple.RationalMultiplaceRoth` and uses the upstream toolchain. -/
@[expose] def RationalMultiplaceRoth : Prop :=
  ∀ (Sinf : Finset (InfinitePlace ℚ)) (Sfin : Finset (FinitePlace ℚ))
    (a : AbsoluteValue ℚ ℝ → ℚ) {κ : ℝ}, 2 < κ →
    {q : ℚ | (∏ v ∈ Sinf, min 1 (v.val (q - a v.val)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (v.val (q - a v.val)) ≤ mulHeight₁ q ^ (-κ)}.Finite

theorem rationalMultiplaceRoth_unconditional : RationalMultiplaceRoth := by
  intro Si Sf a κ hκ
  have self (v : AbsoluteValue ℚ ℝ) : v.LiesOver v := ⟨by ext x; rfl⟩
  simpa only [id_eq, Algebra.algebraMap_self_apply] using
    (NumberField.finite_setOf_prod_min_one_le (K := ℚ) (F := ℚ) Si Sf id
      (fun v _ => self v.val) (fun v _ => self v.val) a hκ)

#print axioms rationalMultiplaceRoth_unconditional
end AbcLFunctions.AbcTriple
