import AbcLFunctions.ContinuationGrowth
import SeveralComplexVariables.TubeDomain.Bochner

open Filter Set
open scoped Topology

namespace AbcLFunctions.Continuation

/-- The verified upstream Bochner theorem in the centered coordinates of Lemma 2.1. -/
theorem bochnerTubeConvexification (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] : TubeConvexification E := by
  apply tubeConvexification_of_finTwo
  intro A hOpen hConnected f hf
  exact SeveralComplexVariables.exists_extension_tubeDomain_convexHull_fin hOpen hConnected hf

/-- The growth-preserving continuation with the verified Bochner theorem
instantiated in both the vector and scalar cases. -/
theorem bochner_exists_entire_with_growth_of_initial_tubes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsConnected U)
    {f : ℂ × ℂ → E} (hf : AnalyticOnNhd ℂ f (tube U))
    (hGrowth : TubePolynomialGrowth f U)
    {B : ℝ} (hB : 0 ≤ B) (hlarge : ∀ p : ℝ × ℝ, B < p.1 → B < p.2 → p ∈ U)
    {M : Reflection → ℂ → (E →L[ℂ] E)}
    (hM : ∀ r, AnalyticOnNhd ℂ (M r) {u | u.re < 3 / 4})
    (hMGrowth : ∀ r, TubePolynomialGrowth (fun w => M r (r.coordinate w)) r.allowed)
    (z : Reflection → ℂ × ℂ)
    (hz : ∀ r, z r ∈ tube U ∧ r.onTube (z r) ∈ tube U ∧ (r.coordinate (z r)).re < 3 / 4)
    (hFE : ∀ r, f =ᶠ[𝓝 (z r)] fun w => M r (r.coordinate w) (f (r.onTube w))) :
    ∃ H, AnalyticOnNhd ℂ H univ ∧ EqOn H f (tube U) ∧ TubePolynomialGrowth H univ :=
  exists_entire_with_growth_of_initial_tubes (bochnerTubeConvexification E)
    (bochnerTubeConvexification ℂ) hU hUc hf hGrowth hB hlarge hM hMGrowth z hz hFE

end AbcLFunctions.Continuation

#print axioms SeveralComplexVariables.exists_extension_tubeDomain_convexHull_fin
#print axioms AbcLFunctions.Continuation.bochnerTubeConvexification
#print axioms AbcLFunctions.Continuation.exists_entire_of_reflection_germs
#print axioms AbcLFunctions.Continuation.bochner_exists_entire_with_growth_of_initial_tubes
