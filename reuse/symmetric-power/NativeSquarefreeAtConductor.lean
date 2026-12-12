import NativeSquarefreeFourth
import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries

open Complex Set HeckeRing.GL2 UpperHalfPlane
noncomputable section

/-- Express the squarefree-level result entirely in the arithmetic of the
curve and the Euler factors, independently of the native newform carrier. -/
theorem nativeSquarefreeFourthAtConductor :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      let N := Ideal.absNorm (E.algorithmicConductor ℤ)
      Squarefree N → ∀ a b : ℕ → ℂ,
      (∀ p : ℕ, p.Prime → p.Coprime (2*N) →
        (Real.sqrt p:ℂ)*(a p+b p) = (E.LFunction p:ℂ) ∧ a p*b p=1) →
      ∃ (R : ℕ → List ℂ) (G : ℂ → ℂ),
        (∀ p, p.Prime → (R p).length ≤ 5) ∧
        (∀ p, p.Prime → ∀ r ∈ R p, ‖r‖ ≤ 1) ∧
        (∀ p : Nat.Primes, (p:ℕ).Coprime (2*N) → ∀ u : ℂ,
          ((R p).map fun r => (1-r*u)⁻¹).prod =
          (([1,(a p)^2,(b p)^2,((a p)^2)^2,((b p)^2)^2]:List ℂ).map fun r => (1-r*u)⁻¹).prod) ∧
        (∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
          ((R p).map fun r => (1-r*(p:ℂ)^(-s))⁻¹).prod) (G s)) ∧
        ∀ x ∈ Ioc (1:ℝ) 2, -(logDeriv G (x:ℂ)).re ≤ K+2*Real.log N := by
  obtain ⟨K,hK,H⟩ := squarefreeNewform_fourth_data
  refine ⟨K,hK,fun E _ hN a b hg => ?_⟩
  obtain ⟨_,f,hχ,hq⟩ := WeierstrassCurve.isModular_at_conductor E
  apply H _ hN f hχ a b
  intro p hp hc
  rw [hq p]
  exact hg p hp hc

#print axioms nativeSquarefreeFourthAtConductor
end
