import AbcLFunctions.FreyReflectionCancellation

namespace AbcLFunctions.DirichletSide
open scoped BigOperators Classical
noncomputable section

local instance {m : ℕ} [Fintype (UnitSquareClass m)] :
    Fintype (ProjectionChar (UnitSquareClass m)) :=
  @AddChar.instFintype (Additive (UnitSquareClass m)) ℂ inferInstance inferInstance
    (Finite.of_fintype (UnitSquareClass m))

/-- The square classes obtained by varying only the component at p. -/
def primeComponentClasses (m p : ℕ) : Subgroup (UnitSquareClass m) :=
  (ZMod.unitsMap (Nat.ordCompl_dvd m p)).ker.map (unitSquareClassMap m)

/-- For the actual square-class character, triviality on the p-component is
equivalent to the primitive conductor being prime to p. -/
theorem primeComponent_trivial_iff {m p : ℕ} [NeZero m] (hp : p.Prime)
    (χ : ProjectionChar (UnitSquareClass m)) :
    (∀ h ∈ primeComponentClasses m p, χ (Additive.ofMul h) = 1) ↔
      ¬ p ∣ (squareClassDirichletCharacter χ).conductor := by
  let ψ := squareClassDirichletCharacter χ
  let d := m / p^m.factorization p
  have hd : d ∣ m := Nat.ordCompl_dvd m p
  have hker : (∀ h ∈ primeComponentClasses m p, χ (Additive.ofMul h) = 1) ↔
      (ZMod.unitsMap hd).ker ≤ ψ.toUnitHom.ker := by
    constructor
    · intro h u hu
      apply Units.ext
      change ψ (u : ZMod m) = 1
      rw [squareClassDirichletCharacter_apply_coe]
      exact h _ ⟨u,hu,rfl⟩
    · rintro h _ ⟨u,hu,rfl⟩
      rw [← squareClassDirichletCharacter_apply_coe]
      exact congrArg Units.val (show ψ.toUnitHom u = 1 from h hu)
  rw [hker, ← DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  change ψ.FactorsThrough d ↔ ¬ p ∣ ψ.conductor
  rw [← DirichletCharacter.mem_conductorSet_iff,
    DirichletCharacter.mem_conductorSet_iff_conductor_dvd ψ hd]
  exact ⟨fun h hpc => hp.coprime_iff_not_dvd.mp (Nat.coprime_ordCompl hp (NeZero.ne m))
      (hpc.trans h), Nat.dvd_ordCompl_of_dvd_not_dvd ψ.conductor_dvd_level⟩

/-- Fourier cancellation in the elliptic reflection row, indexed by the
primitive conductors of the surviving Dirichlet characters. -/
theorem sReflectionMatrix_eq_sum_unramified {m p : ℕ} [NeZero m]
    [Fintype (UnitSquareClass m)] (hp : p.Prime)
    (A : ProjectionChar (UnitSquareClass m) → UnitSquareClass m → ℂ)
    (u : ProjectionChar (UnitSquareClass m) → ProjectionChar (UnitSquareClass m) → ℂ)
    (ψ ξ : ProjectionChar (UnitSquareClass m))
    (hA : ∀ h ∈ primeComponentClasses m p, ∀ C, A ξ (h*C) = A ξ C) :
    sReflectionMatrix A u ψ ξ = (Fintype.card (UnitSquareClass m) : ℂ)⁻¹ *
      ∑ χ ∈ Finset.univ.filter (fun χ : ProjectionChar (UnitSquareClass m) =>
        ¬ p ∣ (squareClassDirichletCharacter χ).conductor),
        (∑ C : UnitSquareClass m, A ξ C * χ (Additive.ofMul C)) * u (ψ+χ) ξ := by
  rw [sReflectionMatrix_eq_sum_trivial_on A u ψ ξ _ hA]
  simp_rw [primeComponent_trivial_iff hp]

end
end AbcLFunctions.DirichletSide
