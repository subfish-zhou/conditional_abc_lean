import AbcLFunctions.HalfIntegralComparison
import PaperLib.NumberTheory.ModularForms.HalfIntegral.Basic
import Mathlib.NumberTheory.LSeries.SumCoeff

namespace AbcLFunctions.RankinSelberg
open PaperLib.HalfIntegralModular Filter Asymptotics
noncomputable section

/-- The Goldfeld–Szpiro Dirichlet series of a given weight 3/2 cusp form,
with the exponent used in §3.4. -/
def cuspFormRankinSeries {N : ℕ} (g : HalfIntegralCuspForm N 1) (w : ℂ) : ℂ :=
  LSeries (fun n => ((‖g.coeff n‖^2 : ℝ) : ℂ)) (w + 1/2)

/-- For fixed g the series converges absolutely on Re(w) > 1. The constant
in the mean-square coefficient estimate may depend on g. -/
theorem cuspFormRankinSeries_summable {N : ℕ} (hN : 1 ≤ N)
    (g : HalfIntegralCuspForm N 1) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (fun n => ((‖g.coeff n‖^2 : ℝ) : ℂ)) (w + 1/2) := by
  obtain ⟨C, _, hC⟩ := g.exists_sum_sq_coeff_bound hN
  apply LSeriesSummable_of_sum_norm_bigO (r := (1:ℝ) + 1/2) _ (by norm_num)
  · norm_num [Complex.add_re] at *
    linarith
  · apply isBigO_iff.mpr
    refine ⟨C, Eventually.of_forall fun M => ?_⟩
    have hn : 0 ≤ ∑ n ∈ Finset.Icc 1 M, ‖g.coeff n‖^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hb (n : ℕ) : ‖((‖g.coeff n‖^2 : ℝ) : ℂ)‖ = ‖g.coeff n‖^2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖g.coeff n‖))]
    simp only [hb, Real.norm_eq_abs,
      abs_of_nonneg hn, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)]
    simpa only [Nat.cast_one] using hC M

/-- Away from the level, the Fourier-coefficient action of T(p²) in weight 3/2. -/
def weightThreeHalvesHeckeCoefficient {N : ℕ} (g : HalfIntegralCuspForm N 1)
    (p n : ℕ) : ℂ :=
  g.coeff (p^2*n) + (jacobiSym (-(n:ℤ)) p : ℂ) * g.coeff n +
    (if p^2 ∣ n then (p:ℂ) * g.coeff (n/p^2) else 0)

/-- The negative-discriminant comparison in §3.4 for the Fourier expansion
of an actual cusp form satisfying the paper's two hypotheses on its class. -/
theorem cuspForm_negative_waldspurger_weight (F : TateLevelFrickeForms) (E : RationalCurve)
    {N a : ℕ} (g : HalfIntegralCuspForm N 1) (ha : Squarefree a) {c : ℝ}
    (hT : ∀ p, p.Prime → p.Coprime (2*curveAlgorithmicConductor E) → ∀ n,
      weightThreeHalvesHeckeCoefficient g p n =
        (Real.sqrt p : ℂ) * (F.paperDoubleDirichlet.inputs.alpha E p +
          F.paperDoubleDirichlet.inputs.beta E p) * g.coeff n)
    (hW : ‖g.coeff (negativeTwistDiscriminantAbs a)‖^2 / Real.sqrt (negativeTwistDiscriminantAbs a) =
      c * F.bsdInvariants.centralValue (twistAt E (-(a:ℤ))))
    (m : ℕ) (hm : m ≠ 0) (hc : m.Coprime (2*curveAlgorithmicConductor E)) :
    let D := negativeTwistDiscriminantAbs a
    ‖g.coeff (D*m^2)‖^2 / Real.sqrt (D*m^2 : ℕ) =
      c * F.bsdInvariants.centralValue (twistAt E (-(a:ℤ))) *
        lastSquareWeight F.paperDoubleDirichlet.inputs E (-(a:ℤ)) m :=
  negative_twist_waldspurger_weight F.paperDoubleDirichlet.inputs E ha g.coeff hT hW m hm hc

/-- For a positive twist the form belongs to the minus-one twist of E. -/
theorem cuspForm_positive_waldspurger_weight (F : TateLevelFrickeForms) (E : RationalCurve)
    {N a : ℕ} (g : HalfIntegralCuspForm N 1) (ha : Squarefree a) {c : ℝ}
    (hT : let W := twistAt E (-1)
      ∀ p, p.Prime → p.Coprime (2*curveAlgorithmicConductor W) → ∀ n,
        weightThreeHalvesHeckeCoefficient g p n =
          (Real.sqrt p : ℂ) * (F.paperDoubleDirichlet.inputs.alpha W p +
            F.paperDoubleDirichlet.inputs.beta W p) * g.coeff n)
    (hW : ‖g.coeff (negativeTwistDiscriminantAbs a)‖^2 / Real.sqrt (negativeTwistDiscriminantAbs a) =
      c * F.bsdInvariants.centralValue (twistAt E (a:ℤ)))
    (m : ℕ) (hm : m ≠ 0) (hc : m.Coprime (2*curveAlgorithmicConductor E)) :
    let D := negativeTwistDiscriminantAbs a
    ‖g.coeff (D*m^2)‖^2 / Real.sqrt (D*m^2 : ℕ) =
      c * F.bsdInvariants.centralValue (twistAt E (a:ℤ)) *
        lastSquareWeight F.paperDoubleDirichlet.inputs E (a:ℤ) m :=
  positive_twist_waldspurger_weight F E ha g.coeff hT hW m hm hc

end
end AbcLFunctions.RankinSelberg
