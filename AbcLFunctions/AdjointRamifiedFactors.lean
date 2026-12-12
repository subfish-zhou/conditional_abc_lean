import AbcLFunctions.ActualAdjointEulerProduct

/-! Local data at the omitted primes for a normalized adjoint Euler product. -/

namespace AbcLFunctions

/-- The possible ramified factors and the good factor at an omitted prime. -/
structure AdjointRamifiedFactors (I : CurveInvariants) (E : RationalCurve) where
  root : ℕ → List ℂ
  local_cases : ∀ p, p.Prime → ¬p.Coprime (2 * I.conductor E) →
    root p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ root p = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ root p = [1, α ^ 2, β ^ 2]

namespace AdjointRamifiedFactors

variable {I : CurveInvariants} {E : RationalCurve} (A : AdjointRamifiedFactors I E)

private theorem cases_norm {R : List ℂ}
    (h : R = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ R = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ R = [1, α^2, β^2]) :
    ∀ r ∈ R, ‖r‖ ≤ 1 := by
  intro r hr
  rcases h with he | ⟨a,ha,he⟩ | ⟨α,β,hab,hα,he⟩
  · simp [he] at hr
  · rw [he, List.mem_singleton] at hr
    simpa only [hr, Complex.norm_real, Real.norm_eq_abs] using ha
  · have hβ : ‖β‖ = 1 := by simpa only [norm_mul,hα,one_mul,norm_one] using congrArg norm hab
    rw [he] at hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [norm_pow,hα,hβ]

theorem bad_norm (p : ℕ) (hp : p.Prime) (h : ¬p.Coprime (2*I.conductor E)) :
    ∀ r ∈ A.root p, ‖r‖ ≤ 1 := cases_norm (A.local_cases p hp h)

theorem actual_cases (p : ℕ) (hp : p.Prime) :
    let R := actualAdjointRoots (I := I) E A.root p
    R = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ R = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ R = [1, α^2, β^2] := by
  by_cases h : p.Coprime (2*I.conductor E)
  · exact Or.inr (Or.inr ⟨_, _, I.dirichletInputs.satake_product E p hp h,
      (I.dirichletInputs.satake_norm E p hp h).1, actualAdjointRoots_at_unomitted E A.root h⟩)
  · simpa only [actualAdjointRoots, ite_eq_right h] using A.local_cases p hp h

theorem degree_le (p : ℕ) (hp : p.Prime) :
    (actualAdjointRoots (I := I) E A.root p).length ≤ 3 := by
  rcases A.actual_cases p hp with h | ⟨_,_,h⟩ | ⟨_,_,_,_,h⟩ <;> rw [h] <;> norm_num

theorem root_norm (p : ℕ) (hp : p.Prime) :
    ∀ r ∈ actualAdjointRoots (I := I) E A.root p, ‖r‖ ≤ 1 := cases_norm (A.actual_cases p hp)

end AdjointRamifiedFactors
end AbcLFunctions
