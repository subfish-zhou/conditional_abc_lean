import AbcLFunctions.FreyPaperMain
import AbcLFunctions.WatkinsStripGrowth

/-! Frey-family symmetric powers with growth on a fixed vertical strip. -/
namespace AbcLFunctions
noncomputable section

structure FourthStripInput (I : CurveInvariants) (E : RationalCurve) (Q Q₄ : ℕ)
    (L : ℂ → ℂ) (roots : ℕ → List ℂ) where
  conductor_pos : 0 < Q₄
  omittedRoots : ℕ → List ℂ
  omitted : ∀ p, Nat.Prime p → ¬p.Coprime (2 * I.conductor E) →
    (omittedRoots p).length ≤ 5 ∧ (∀ a ∈ omittedRoots p, ‖a‖ ≤ 1) ∧
    WatkinsAuxiliaryLocalData (roots p) (omittedRoots p)
  fourth : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ fourth {z : ℂ | 0 < z.re}
  agrees : ∃ B : ℝ, ∀ z : ℂ, B < z.re → fourth z = ∏' p : Nat.Primes,
    symmetricSquareEulerFactor (actualFourthPowerRoots I E omittedRoots) p z
  reflection : ∀ z : ℂ, 0 < z.re → z.re < 1 →
    watkinsRegularizedRight Q Q₄ L fourth z = watkinsRegularizedRight Q Q₄ L fourth (1-z)
  strip : WatkinsStripBound fourth

abbrev FreyFourthStripInput {F : TateLevelFrickeForms} {t : AbcTriple} (A : FreyAdjointReflection F t) :=
  FourthPowerAtConductor (fun Q₄ => FourthStripInput F.bsdInvariants (freyCurve t) A.artin.conductor Q₄
    A.symmetricSquare.adjointData.L A.symmetricSquare.adjointData.root) A.artin.localAction

def FreyFourthStripInput.toFourthPower {F : TateLevelFrickeForms} {t : AbcTriple}
    {A : FreyAdjointReflection F t} (H : FreyFourthStripInput A) : FreyFourthPowerInput A :=
  ⟨H.conductor, .ofFourthStrip A.symmetricSquare H.analytic.conductor_pos H.analytic.omittedRoots
    H.analytic.omitted H.analytic.fourth H.analytic.analytic H.analytic.agrees H.analytic.reflection
    H.analytic.strip, H.two_ne_zero, H.quartic_exponent⟩

local instance (E : RationalCurve) : NeZero (curveAlgorithmicConductor E) :=
  ⟨curveAlgorithmicConductor_ne_zero E⟩

theorem theorem1_3_of_frey_symmetric_powers_strip
    (hMod : ∀ E : RationalCurve, ∃ f : HeckeRing.GL2.Newform (curveAlgorithmicConductor E) 2,
      f.χ = 1 ∧ ∀ p, p.Prime → ¬ p^2 ∣ curveAlgorithmicConductor E →
        (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ)) :
    let F := TateLevelFrickeForms.ofNewformsAtPrimes (newformsAtAllPrimesOfNonadditive hMod)
    ∀ A : ∀ t : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)}, FreyAdjointReflection F t.val,
      (∀ t, 142 ≤ (A t).artin.conductor → FreyFourthStripInput (A t)) →
      F.Hypothesis11 → Hypothesis12 F.paperDoubleDirichlet → AbcConjecture := by
  intro F A H
  exact theorem1_3_of_frey_symmetric_powers hMod A (fun t ht => (H t ht).toFourthPower)

end
end AbcLFunctions
