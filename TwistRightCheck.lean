import AbcLFunctions.InitialConvergence

namespace AbcLFunctions
open ArithmeticFunction DirichletSide Filter Set Complex
open scoped Topology

/-- The incomplete elliptic twists are uniformly bounded in every closed
half-plane strictly to the right of one. The constant depends only on its
distance from the line of absolute convergence. -/
theorem norm_incompleteL_le_of_one_lt {I : CurveInvariants} (P : DirichletInputs I)
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : RationalCurve),
      (∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
        rationalPlaceGoodAt E v) → ∀ (s : ℂ), σ ≤ s.re →
      ∀ d, TwistAdmissible (I.conductor E) d → ‖P.incompleteL E d s‖ ≤ C := by
  let δ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A, hA, hdiv⟩ := cardDivisors_le_rpow hδ
  let u : ℕ → ℝ := fun n => A * (n : ℝ) ^ (δ - σ)
  have hu : Summable u := (Real.summable_nat_rpow.mpr (by dsimp [δ]; linarith : δ - σ < -1)).mul_left A
  refine ⟨∑' n, u n, tsum_nonneg (fun _ => by dsimp [u]; positivity), ?_⟩
  intro E hgood s hs d hd
  let a := incompleteTwistCoefficients I E d
  have hcoeff (n : ℕ) : ‖a n‖ ≤ A * (n : ℝ)^δ :=
    (norm_incompleteTwistCoefficients_le_divisorCard P E hd hgood n).trans (hdiv n)
  have hconv := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow
    (f := fun n => a n) (x := δ) ⟨A, fun n _ => hcoeff n⟩
  let U := {z : ℂ | δ + 1 < z.re}
  have han : AnalyticOnNhd ℂ (LSeries (fun n => a n)) U := by
    intro z hz
    exact LSeries_analyticOnNhd _ _ (hconv.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  let x : ℝ := max (δ+1) 2 + 1
  have hx : (x : ℂ) ∈ U := by
    change δ+1 < max (δ+1) 2 + 1
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hx₂ : 2 < (x : ℂ).re := (le_max_right _ _).trans_lt (lt_add_one _)
  have near : P.incompleteL E d =ᶠ[𝓝 (x : ℂ)] LSeries (fun n => a n) := by
    have hopen : IsOpen {z : ℂ | (2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (x : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} from hx₂)] with z hz
    exact (P.incompleteL_eq_series E d z hd hz).trans (incompleteTwistCoefficients_LSeries I E d z).symm
  have heq : EqOn (P.incompleteL E d) (LSeries fun n => a n) U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ => (P.incompleteL_entire E d hd).analyticAt z) han
      (convex_halfSpace_re_gt (δ+1)).isPreconnected hx near
  rw [heq (show s ∈ U by change δ+1 < s.re; dsimp [δ]; linarith)]
  have hnorm (n : ℕ) : ‖LSeries.term (fun n => a n) s n‖ ≤ u n := by
    apply (LSeries.norm_term_le_of_re_le_re _ (s := (σ : ℂ)) (by simpa using hs) n).trans
    by_cases hn : n = 0
    · subst n
      simp [u]
      positivity
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re]
    exact (div_le_div_of_nonneg_right (hcoeff n) (by positivity)).trans_eq
      (by dsimp [u]; rw [mul_div_assoc, ← Real.rpow_sub hp])
  have habs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm hu
  exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hnorm hu)

end AbcLFunctions
