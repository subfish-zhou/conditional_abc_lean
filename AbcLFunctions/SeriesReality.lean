import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.Tactic

/-! Conjugation and uniqueness for L-series with real coefficients. -/

open Filter Set
open scoped Topology ComplexConjugate

namespace AbcLFunctions

theorem lSeries_conj_real (a : ℕ → ℝ) (s : ℂ) :
    conj (LSeries (fun n => (a n : ℂ)) (conj s)) =
      LSeries (fun n => (a n : ℂ)) s := by
  simp only [LSeries, RCLike.conj_tsum]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · subst n
    simp
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, Complex.conj_ofReal]
    have hnarg : (n : ℂ).arg ≠ Real.pi := by
      rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
      exact Real.pi_ne_zero.symm
    rw [← Complex.conj_cpow _ _ hnarg]
    simp

/-- Entire functions with the same values on a right half-plane are equal everywhere. -/
theorem entire_eq_of_eq_rightHalfPlane {F G : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hG : Differentiable ℂ G) (B : ℝ) (heq : ∀ s : ℂ, B < s.re → F s = G s) : F = G := by
  let U := {s : ℂ | B < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hb : (((B + 1 : ℝ) : ℂ)) ∈ U := by
    change B < (((B + 1 : ℝ) : ℂ)).re
    simp
  have hevent : F =ᶠ[𝓝 (((B + 1 : ℝ) : ℂ))] G := by
    filter_upwards [hU.mem_nhds hb] with x hx
    exact heq x hx
  have hFa : AnalyticOnNhd ℂ F univ := fun x _ => hF.analyticAt x
  exact hFa.eq_of_eventuallyEq (fun x _ => hG.analyticAt x) hevent

/-- Conjugation symmetry on a right half-plane extends to any entire continuation. -/
theorem entire_conj_of_eq_rightHalfPlane {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (B : ℝ) (heq : ∀ s : ℂ, B < s.re → conj (F (conj s)) = F s) (s : ℂ) :
    conj (F (conj s)) = F s := by
  let G : ℂ → ℂ := conj ∘ F ∘ conj
  have hG : Differentiable ℂ G := fun z => differentiableAt_conj_conj_iff.mpr (hF (conj z))
  exact congrFun (entire_eq_of_eq_rightHalfPlane hG hF B heq) s

/-- An entire function satisfying the L-series identity with real coefficients is real
at every real argument, including values outside the domain of absolute convergence. -/
theorem entire_lSeries_real {F : ℂ → ℂ} (hF : Differentiable ℂ F) (a : ℕ → ℝ) (B c : ℝ)
    (hseries : ∀ s : ℂ, B < s.re → F s = LSeries (fun n => (a n : ℂ)) (s + c))
    (x : ℝ) : (F (x : ℂ)).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  have hs := entire_conj_of_eq_rightHalfPlane hF B (fun s hz => by
    have hzc : B < (conj s).re := by simpa using hz
    rw [hseries _ hzc, hseries _ hz]
    have hconj : conj s + (c : ℂ) = conj (s + (c : ℂ)) := by
      rw [map_add, Complex.conj_ofReal]
    rw [hconj, lSeries_conj_real]) (x : ℂ)
  simpa only [Complex.conj_ofReal] using hs

end AbcLFunctions
