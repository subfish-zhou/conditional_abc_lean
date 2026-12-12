import AbcLFunctions.FreyReflectionConductor
import AbcLFunctions.FreyReflectionRoot
import AbcLFunctions.FreyRamifiedEuler

namespace AbcLFunctions
open DirichletSide
open scoped BigOperators Classical
noncomputable section

variable (F : TateLevelFrickeForms) (t : AbcTriple)
local notation "E" => freyCurve t
local notation "G" => CurveResidueClasses F.bsdInvariants E
local notation "D" => F.paperReflectionClasses E

local instance : Fintype (ProjectionChar G) :=
  @AddChar.instFintype (Additive G) ℂ inferInstance inferInstance (Finite.of_fintype G)

/-- The full elliptic multiplier is independent of the component at every odd
prime at which the auxiliary character ramifies. -/
theorem frey_reflection_entry_primeComponent (s : ℂ) (ξ : ProjectionChar G)
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hr : p ∣ (squareClassDirichletCharacter ξ).conductor)
    {h : G} (hh : h ∈ primeComponentClasses _ p) (C : G) :
    (D).entry s ξ (h*C) = (D).entry s ξ C := by
  let χ := squareClassDirichletCharacter ξ
  let rep := characterAuxiliaryTwistRepresentative (I := F.bsdInvariants) E χ
  have level := frey_paperReflectionClasses_conductor_eq_of_modEq F t ξ (h*C) C
    (representative_natAbs_modEq_eight_of_primeComponent E hp ho hh C)
  have sign := frey_character_eigenvalue_primeComponent F t χ hp ho hr hh C
  have euler := frey_character_omitted_eq_of_primeComponent (I := F.bsdInvariants) t χ hp ho hr hh C
  unfold EllipticReflectionClassData.entry rationalIncompleteReflectionFactor
  change (((D).conductor ξ (h*C) : ℂ) ^ _ * (-F.eigenvalue (twistAt E (rep (h*C)))) * _ *
    (rationalOmittedPolynomialProduct (twistAt E (rep (h*C))) _ _ /
     rationalOmittedPolynomialProduct (twistAt E (rep (h*C))) _ _)) = _
  rw [level, sign, euler]
  rfl

/-- The class Fourier coefficient in (4.2) vanishes as soon as the two
characters have a common odd ramification prime. -/
theorem frey_reflection_fourier_eq_zero (s : ℂ) (ξ χ : ProjectionChar G)
    {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hr : p ∣ (squareClassDirichletCharacter ξ).conductor)
    (hrχ : p ∣ (squareClassDirichletCharacter χ).conductor) :
    ∑ C : G, (D).entry s ξ C * χ (Additive.ofMul C) = 0 := by
  have hn := mt (primeComponent_trivial_iff hp χ).mp (not_not.mpr hrχ)
  push Not at hn
  obtain ⟨h, hh, hχ⟩ := hn
  exact reflection_fourier_sum_eq_zero _ χ h (frey_reflection_entry_primeComponent F t s ξ hp ho hr hh) hχ

/-- Simultaneous cancellation at all odd ramification primes in the middle
matrix of the three-reflection identity of §4.2. -/
theorem frey_sReflectionMatrix_eq_sum_disjoint_odd (s : ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) (ψ ξ : ProjectionChar G) :
    sReflectionMatrix ((D).entry s) u ψ ξ = (Fintype.card G : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.filter (fun χ : ProjectionChar G =>
        ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ (squareClassDirichletCharacter ξ).conductor →
            ¬p ∣ (squareClassDirichletCharacter χ).conductor),
        (∑ C : G, (D).entry s ξ C * χ (Additive.ofMul C)) * u (ψ+χ) ξ := by
  rw [sReflectionMatrix, wReflectionMatrix, Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  congr 1
  apply (Finset.sum_subset (Finset.filter_subset ..) ?_).symm
  intro χ _ hn
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hn
  obtain ⟨p,hp,ho,hr,hrχ⟩ := hn
  rw [frey_reflection_fourier_eq_zero F t s ξ χ hp ho hr hrχ, zero_mul]

end
end AbcLFunctions
