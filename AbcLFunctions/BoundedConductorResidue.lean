import AbcLFunctions.FreyResidueLower

/-! The incomplete adjoint residue is determined by the level and the prime coefficients outside 2N. -/

namespace AbcLFunctions
open Set Filter
open scoped Topology
noncomputable section

private theorem incompleteFactor_congr (F : TateLevelFrickeForms) {E G : RationalCurve}
    (hN : curveAlgorithmicConductor E = curveAlgorithmicConductor G)
    (htr : ∀ p : ℕ, p.Prime → p.Coprime (2 * curveAlgorithmicConductor E) →
      (E.val.LFunction p : ℂ) = (G.val.LFunction p : ℂ))
    (p : Nat.Primes) (s : ℂ) :
    symmetricSquareEulerFactor (actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])) p s =
      symmetricSquareEulerFactor (actualAdjointRoots (I := F.bsdInvariants) G (fun _ => [])) p s := by
  let P := F.bsdInvariants.dirichletInputs
  have hn : F.bsdInvariants.conductor E = F.bsdInvariants.conductor G := hN
  by_cases he : (p : ℕ).Coprime (2 * F.bsdInvariants.conductor E)
  · have hg := hn ▸ he
    have hroot : (Real.sqrt (p : ℕ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos)).ne'
    have hsum := mul_left_cancel₀ hroot ((P.satake_trace E p p.property he).trans
      ((htr p p.property he).trans (P.satake_trace G p p.property hg).symm))
    have e := P.satake_product E p p.property he
    have g := P.satake_product G p p.property hg
    have hz : (P.alpha E p - P.alpha G p) * (P.alpha E p - P.beta G p) = 0 := by
      linear_combination P.alpha E p * hsum - e + g
    unfold symmetricSquareEulerFactor
    rw [actualAdjointRoots_at_unomitted E _ he, actualAdjointRoots_at_unomitted G _ hg]
    change (([1, P.alpha E p ^ 2, P.beta E p ^ 2] : List ℂ).map _).prod = _
    rcases mul_eq_zero.mp hz with ha | ha
    · have hb : P.beta E p = P.beta G p := by linear_combination hsum - ha
      rw [sub_eq_zero.mp ha, hb]
    · have hb : P.beta E p = P.alpha G p := by linear_combination hsum - ha
      rw [sub_eq_zero.mp ha, hb]
      simp [P, mul_comm]
  · have hg : ¬ (p : ℕ).Coprime (2 * F.bsdInvariants.conductor G) := hn ▸ he
    simp [symmetricSquareEulerFactor, actualAdjointRoots, he, hg]

/-- Equal conductor and equal traces outside 2N give the same residue in (3.7). -/
theorem TateLevelFrickeForms.incompleteAdjointResidue_congr (F : TateLevelFrickeForms)
    {E G : RationalCurve} (hN : curveAlgorithmicConductor E = curveAlgorithmicConductor G)
    (htr : ∀ p : ℕ, p.Prime → p.Coprime (2 * curveAlgorithmicConductor E) →
      (E.val.LFunction p : ℂ) = (G.val.LFunction p : ℂ)) :
    F.incompleteAdjointResidue E = F.incompleteAdjointResidue G := by
  have hr (s : ℂ) (hs : 1 < s.re) : F.incompleteAdjoint E s = F.incompleteAdjoint G s := by
    rw [← (F.incompleteAdjoint_hasProd E hs).tprod_eq, ← (F.incompleteAdjoint_hasProd G hs).tprod_eq]
    exact tprod_congr fun p => incompleteFactor_congr F hN htr p s
  have hnear : F.incompleteAdjoint E =ᶠ[𝓝 (2 : ℂ)] F.incompleteAdjoint G := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1 : ℝ)) continuous_const
      Complex.continuous_re).mem_nhds (x := (2 : ℂ)) (by norm_num)] with s hs
    exact hr s hs
  have hall := (F.incompleteAdjoint_analytic E).eqOn_of_preconnected_of_eventuallyEq
    (F.incompleteAdjoint_analytic G) (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
    (show 0 < (2 : ℂ).re by norm_num) hnear
  have hc : F.bsdInvariants.conductor E = F.bsdInvariants.conductor G := hN
  simp only [TateLevelFrickeForms.incompleteAdjointResidue, hc,
    hall (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num)]

end
end AbcLFunctions
