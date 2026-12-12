import AbcLFunctions.FreyGoodTateInertia
import AbcLFunctions.FreyGeometricWatkins

/-! The actual odd tame conductor in the Watkins cutoff for Theorem 1.3. -/

namespace AbcLFunctions
noncomputable section
open Classical

/-- Complete the odd tame part of the symmetric-square Artin conductor by a
dyadic exponent and the odd Swan exponents at the primes of bad reduction. -/
def freyAdjointConductorWithSwan (t : AbcTriple) (dyadic : ℕ) (swan : ℕ → ℕ) : ℕ :=
  2^dyadic * freyOddBadTameConductor t *
    ∏ p ∈ (t.a*t.b*t.c).primeFactors.erase 2, p^(swan p)

private theorem swanProduct_pos (t : AbcTriple) (swan : ℕ → ℕ) :
    0 < ∏ p ∈ (t.a*t.b*t.c).primeFactors.erase 2, p^(swan p) :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.prime_of_mem_primeFactors
    (Finset.mem_erase.mp hp).2).pos _

private theorem completed_tame_pos (t : AbcTriple) (dyadic : ℕ) (swan : ℕ → ℕ) :
    0 < freyAdjointConductorWithSwan t dyadic swan :=
  Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (freyOddBadTameConductor_pos t))
    (swanProduct_pos t swan)

/-- Every odd prime outside the assembled conductor has trivial inertia
on the actual symmetric square, for any nonnegative Swan exponents. -/
theorem frey_unramified_outside_completed_tame (t : AbcTriple) (dyadic : ℕ)
    (swan : ℕ → ℕ) (p : ℕ) [Fact p.Prime] (hp₂ : p ≠ 2)
    (hp : ¬p ∣ freyAdjointConductorWithSwan t dyadic swan) :
    FreyTateSymmetricSquareUnramified t p := by
  apply frey_symmetricSquare_unramified_of_good t p hp₂
  intro hbad
  have h := frey_odd_bad_prime_dvd_tameConductor t p Fact.out hp₂ hbad
  exact hp (h.trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _)))

/-- This upper bound for the elliptic level holds for every choice of the
remaining nonnegative exponents. -/
theorem frey_conductor_le_completed_tame (t : AbcTriple) (dyadic : ℕ) (swan : ℕ → ℕ) :
    curveAlgorithmicConductor (freyCurve t) ≤ 256 * freyAdjointConductorWithSwan t dyadic swan := by
  apply Nat.le_of_dvd (Nat.mul_pos (by decide) (completed_tame_pos t dyadic swan))
  apply (frey_conductor_dvd_two_pow_mul_oddBadTameConductor t).trans
  exact Nat.mul_dvd_mul_left 256 ((dvd_mul_left _ _).trans (dvd_mul_right _ _))

/-- Theorem 1.3 using the complete Euler product and the local Artin
decomposition. Its odd tame term is constructed from the geometric points.
The remaining exponents, Euler roots, conductor upper bound and the Watkins
large-conductor estimate must refer to the same product. -/
theorem theorem1_3_of_watkins_artin_factors (F : TateLevelFrickeForms)
    (dyadic : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} → ℕ)
    (swan : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} → ℕ → ℕ)
    (bad : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} → ℕ → List ℂ)
    (hQ : ∀ t, freyAdjointConductorWithSwan t.val (dyadic t) (swan t) ≤
      (curveAlgorithmicConductor (freyCurve t.val))^2)
    (hd : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors →
      (bad t p).length ≤ 3)
    (hn : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors →
      ∀ r ∈ bad t p, ‖r‖ ≤ 1)
    (hW : ∀ t, let Q := freyAdjointConductorWithSwan t.val (dyadic t) (swan t)
      142 ≤ Q → 0.033 / Real.log (Q:ℝ) ≤ ‖F.restoredAdjointValue (freyCurve t.val) (bad t)‖)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  apply theorem1_3_of_geometric_watkins F _ hBSD hLin
  intro t
  exact ⟨_, completed_tame_pos t.val (dyadic t) (swan t), hQ t,
    frey_unramified_outside_completed_tame t.val (dyadic t) (swan t),
    bad t, hd t, hn t, hW t⟩

end
end AbcLFunctions
