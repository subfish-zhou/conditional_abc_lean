import AbcLFunctions.Curves
import Mathlib.NumberTheory.ModularForms.LFunction

/-! The arithmetic modularity premise supplies an entire elliptic L-function using
Mathlib's L-function of a weight-two cusp form. -/

open Complex UpperHalfPlane CongruenceSubgroup

namespace AbcLFunctions

set_option maxHeartbeats 1200000 in
/-- When the q-expansion coefficients of a cusp form on `Γ₀(N)` agree with
the elliptic Euler-product coefficients, the cusp-form L-function continues
the elliptic Dirichlet series. The strict width of the cusp at infinity is one. -/
theorem cuspForm_L_eq_elliptic_series (E : RationalCurve) (N : ℕ) [NeZero N]
    (f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (hmatch : ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.val.LFunction n : ℂ)) :
    Differentiable ℂ (ModularForm.L (by decide : (0 : ℤ) < 2) f) ∧
      ∀ s : ℂ, 2 < s.re → ModularForm.L (by decide : (0 : ℤ) < 2) f s = E.val.LSeries s := by
  let Γ : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  have hw : Γ.strictWidthInfty = 1 := CongruenceSubgroup.strictWidthInfty_Gamma0 N
  have hk : (0 : ℤ) < 2 := by decide
  refine ⟨CuspForm.differentiable_L hk f, fun s hs => ?_⟩
  have hh : (2 : ℝ) / 2 + 1 < s.re := by linarith
  have hsum := CuspForm.hasSum_L (Γ := Γ) (k := 2) (F := CuspForm Γ 2) hk f (s := s)
    (by simpa only [Int.cast_ofNat] using hh)
  rw [hw] at hsum
  simp only [Complex.ofReal_one, one_cpow, one_mul, hmatch] at hsum
  rw [← hsum.tsum_eq]
  unfold WeierstrassCurve.LSeries LSeries
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · simp [LSeries.term_of_ne_zero hn]

/-- Modularity in coefficient form supplies the existential entire continuation. -/
theorem exists_entire_elliptic_L_of_modularity (E : RationalCurve)
    (N : ℕ) [NeZero N]
    (hmodular : ∃ f : CuspForm (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2,
      ∀ n : ℕ, (qExpansion 1 f).coeff n = (E.val.LFunction n : ℂ)) :
    ∃ L : ℂ → ℂ, Differentiable ℂ L ∧ ∀ s, 2 < s.re → L s = E.val.LSeries s := by
  obtain ⟨f, hf⟩ := hmodular
  exact ⟨ModularForm.L (by decide : (0 : ℤ) < 2) f, cuspForm_L_eq_elliptic_series E N f hf⟩

end AbcLFunctions
