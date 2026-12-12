import AbcLFunctions.DirichletSector
import TauCeti.NumberTheory.DirichletCharacter.Conductor

/-! The primitive Dirichlet character at the product of coprime conductors. -/

namespace AbcLFunctions.DirichletSide

open DirichletCharacter

noncomputable section

variable {m n : ℕ}

/-- Lift two characters to the product level and multiply them. -/
def crtProduct (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n) :
    DirichletCharacter ℂ (m * n) :=
  changeLevel (dvd_mul_right m n) χ₁ * changeLevel (dvd_mul_left n m) χ₂

/-- Primitivity holds when the two factor levels are coprime. -/
theorem crtProduct_isPrimitive [NeZero m] [NeZero n]
    (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    (h₁ : χ₁.IsPrimitive) (h₂ : χ₂.IsPrimitive) (hcop : m.Coprime n) :
    (crtProduct χ₁ χ₂).IsPrimitive := by
  rw [isPrimitive_def, crtProduct, TauCeti.conductor_mul_eq_mul_of_coprime]
  · rw [conductor_changeLevel, conductor_changeLevel, show χ₁.conductor = m from h₁,
      show χ₂.conductor = n from h₂]
  · rw [conductor_changeLevel, conductor_changeLevel, show χ₁.conductor = m from h₁,
      show χ₂.conductor = n from h₂]
    exact hcop

theorem crtProduct_quadratic (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    (h₁ : χ₁.IsQuadratic) (h₂ : χ₂.IsQuadratic) :
    (crtProduct χ₁ χ₂).IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one, crtProduct, mul_pow, ← map_pow, ← map_pow,
    h₁.sq_eq_one, h₂.sq_eq_one, map_one, map_one, one_mul]

theorem crtProduct_intCast (χ₁ : DirichletCharacter ℂ m) (χ₂ : DirichletCharacter ℂ n)
    (a : ℤ) (ha : IsCoprime a (m * n : ℕ)) :
    crtProduct χ₁ χ₂ (a : ZMod (m * n)) = χ₁ (a : ZMod m) * χ₂ (a : ZMod n) := by
  rw [crtProduct, MulChar.mul_apply, changeLevel_eq_cast_of_dvd' χ₁ _ ha,
    changeLevel_eq_cast_of_dvd' χ₂ _ ha]

/-- The (w)-summand transformation using actual primitive factor characters
at levels (Q) and (n_0). The product conductor and primitivity are derived. -/
theorem wSectorTerm_reflect_crt
    {Q n m : ℕ} [NeZero Q] (hn : n ≠ 0) (hcop : n.Coprime m)
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic)
    (ψ₀ : DirichletCharacter ℂ Q) (hψ₀ : ψ₀.IsPrimitive) (hψ₀q : ψ₀.IsQuadratic)
    (η₀ : DirichletCharacter ℂ (squarefreePart n))
    (hη₀ : η₀.IsPrimitive) (hη₀q : η₀.IsQuadratic) (hQn : Q.Coprime (squarefreePart n))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℂ) (s : ℂ) {w : ℂ}
    (hw₀ : 0 < w.re) (hw₁ : w.re < 1) :
    letI : NeZero (squarefreePart n) := ⟨(squarefree_squarefreePart n).ne_zero⟩
    wSectorTerm α β ψ (crtProduct ψ₀ η₀) S c n s w =
      reflectionMultiplier (crtProduct ψ₀ η₀) S Q w *
        wSectorTerm α β ψ (crtProduct ψ₀ η₀) S c n (s + w - 1 / 2) (1 - w) := by
  let _ : NeZero (squarefreePart n) := ⟨(squarefree_squarefreePart n).ne_zero⟩
  exact wSectorTerm_reflect α β ψ hψ (crtProduct ψ₀ η₀)
    (crtProduct_isPrimitive ψ₀ η₀ hψ₀ hη₀ hQn) (crtProduct_quadratic ψ₀ η₀ hψ₀q hη₀q)
    S hS c hn hcop rfl s hw₀ hw₁

end

end AbcLFunctions.DirichletSide

#print axioms TauCeti.conductor_mul_eq_mul_of_coprime
#print axioms AbcLFunctions.DirichletSide.wSectorTerm_reflect_crt
