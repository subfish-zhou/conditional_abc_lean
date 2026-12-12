import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! A concrete, normalized smoothing function for the first moment in §3.3. -/

open MeasureTheory Set
open scoped ContDiff

namespace AbcLFunctions

noncomputable section

private def momentBump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- A nonnegative smooth cutoff supported strictly inside `(1,2)`, of total mass one. -/
def momentCutoff : ℝ → ℝ := momentBump.normed volume

theorem momentCutoff_nonneg (x : ℝ) : 0 ≤ momentCutoff x :=
  momentBump.nonneg_normed x

theorem momentCutoff_smooth : ContDiff ℝ ∞ momentCutoff :=
  momentBump.contDiff_normed

theorem momentCutoff_support (x : ℝ) (hx : x ∉ Ioo (1 : ℝ) 2) : momentCutoff x = 0 := by
  by_contra hne
  have hxball : x ∈ Function.support (momentBump.normed volume) := hne
  rw [momentBump.support_normed_eq] at hxball
  have hxabs : |x - 3 / 2| < (1 / 4 : ℝ) := by
    simpa only [Metric.mem_ball, Real.dist_eq, momentBump] using hxball
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hxabs
  exact hx ⟨by linarith, by linarith⟩

theorem momentCutoff_integral : (∫ x in Ioi (0 : ℝ), momentCutoff x) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact momentBump.integral_normed
  · intro x hx
    exact momentCutoff_support x (fun h => hx (lt_trans (show (0 : ℝ) < 1 by norm_num) h.1))

end
end AbcLFunctions
