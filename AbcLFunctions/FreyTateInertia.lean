import AbcLFunctions.PadicCyclotomicGap
import AbcLFunctions.FreyTateModule

namespace AbcLFunctions
open WeierstrassCurve.Affine
noncomputable section

open Classical in
/-- At every odd prime of bad reduction the absolute inertia subgroup moves
a vector of the geometric two-adic Tate module of the Frey curve modulo sign. -/
theorem frey_twoAdicTate_inertia_nonscalar (t : AbcTriple) (p : ℕ) [Fact p.Prime]
    (hp₂ : p ≠ 2) (hbad : p ∣ t.a*t.b*t.c) :
    ∃ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p)
      (s : twoAdicTateModule ((freyCurve t).val.baseChange (PadicAlgCl p)).toAffine.Point),
      padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p] ∧
      twoAdicTateMap (Point.map g.toAlgHom) s ≠ s ∧
      twoAdicTateMap (Point.map g.toAlgHom) s ≠ -s := by
  let U := padicTameRootsField p
  have hgap : ∃ b : ℝ, 0 ≤ b ∧ b < 1 ∧ ∀ x ∈ U, ‖x‖ < 1 → ‖x‖ ≤ b :=
    ⟨(p:ℝ)⁻¹,by positivity,inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt),
      fun _ hx => padic_tame_roots_field_norm_gap p hx⟩
  obtain ⟨g,s,hg,h₁,h₂⟩ := frey_twoAdicTate_galois_nonscalar t p hp₂ hbad U hgap
  refine ⟨g,s,padic_inertia_of_fixes_tame_roots p g ?_,h₁,h₂⟩
  intro m ζ hm hpm hζ
  exact (IntermediateField.mem_fixingSubgroup_iff U g).mp hg ζ
    (IntermediateField.subset_adjoin _ _ ⟨m,hm,hpm,hζ⟩)

end
end AbcLFunctions
