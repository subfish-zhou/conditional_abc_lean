import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.TateModule
import TauCeti.AlgebraicGeometry.EllipticCurve.TateModule.GoodReduction
import TauCeti.NumberTheory.LocalField.Tame.Quotient
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.FieldTheory.Separable.PrimeDegree
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Piecewise
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.GroupWithZero.Units.Fintype

open TauCeti ValuativeRel
open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {K : Type*} [Field K]

/-- An automorphism acts trivially on a twist precisely when its action on the
original Tate module is scalar multiplication by the quadratic character. -/
theorem twist_tate_trivial_iff_character (W : WeierstrassCurve K)
    (L M : Type*) [Field L] [Field M] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M]
    [DecidableEq M] (ℓ : ℕ) [Fact ℓ.Prime] (σ : M ≃ₐ[K] M) :
    (W.quadraticTwist L).tateModuleGaloisRepresentation ℓ σ = 1 ↔
      ∀ y, W.tateModuleGaloisRepresentation ℓ σ y =
        (Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) : ℤ) • y := by
  let e := W.quadraticTwistTateModuleEquiv L M ℓ
  let χ := Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L)
  have hχ := Int.units_eq_one_or χ
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx := W.quadraticTwistTateModuleEquiv_galois L M ℓ σ x
    rw [h] at hx
    change e x = (χ : ℤ) • W.tateModuleGaloisRepresentation ℓ σ (e x) at hx
    change W.tateModuleGaloisRepresentation ℓ σ (e x) = (χ : ℤ) • e x
    rcases hχ with hχ | hχ
    · simpa [hχ] using hx.symm
    · simpa [hχ] using (congrArg Neg.neg hx).symm
  · intro h
    apply LinearMap.ext
    intro x
    apply e.injective
    have hx := W.quadraticTwistTateModuleEquiv_galois L M ℓ σ x
    rw [h] at hx
    change e ((W.quadraticTwist L).tateModuleGaloisRepresentation ℓ σ x) =
      (χ : ℤ) • (χ : ℤ) • e x at hx
    rcases hχ with hχ | hχ <;> simpa [hχ] using hx

/- A change of Weierstrass coordinates over the ground field intertwines the
actions on torsion at every level, hence also on the Tate module. -/
private theorem tate_trivial_coordinate_change_iff (W : WeierstrassCurve K)
    (C : VariableChange K) (M : Type*) [Field M] [Algebra K M] [DecidableEq M]
    (ℓ : ℕ) [Fact ℓ.Prime] (σ : M ≃ₐ[K] M) :
    (C • W).tateModuleGaloisRepresentation ℓ σ = 1 ↔
      W.tateModuleGaloisRepresentation ℓ σ = 1 := by
  let e := TateModule.mapLinearEquiv (p := ℓ) (W.pointEquivVariableChange M C)
  have commute (x) : e ((C • W).tateModuleGaloisRepresentation ℓ σ x) =
      W.tateModuleGaloisRepresentation ℓ σ (e x) := by
    apply TateModule.ext
    intro n
    apply Subtype.ext
    simp [e]
  constructor
  · intro h
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa [h] using (commute x).symm
  · intro h
    apply LinearMap.ext
    intro x
    apply e.injective
    simpa [h] using commute x

/-- The minimal model of the quadratic twist has good reduction if and only if
the actual inertia action on the original Tate module is the twisting character.
The given equation and its raw twist can both be nonminimal. -/
theorem minimal_twist_good_iff_inertia_character
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    [DecidableEq (AlgebraicClosure K)] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0) :
    ((W.quadraticTwist L).minimal 𝒪[K]).HasGoodReduction 𝒪[K] ↔
      ∀ σ ∈ inertiaSubgroup K, ∀ y, W.tateModuleGaloisRepresentation ℓ σ y =
        (Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) : ℤ) • y := by
  rw [hasGoodReduction_iff_forall_mem_inertiaSubgroup_tateModuleGaloisRepresentation_eq_one _ hℓ]
  apply forall_congr'
  intro σ
  apply forall_congr'
  intro _
  exact (tate_trivial_coordinate_change_iff (W.quadraticTwist L) _
    (AlgebraicClosure K) ℓ σ).trans (W.twist_tate_trivial_iff_character L (AlgebraicClosure K) ℓ σ)

end WeierstrassCurve

namespace WeierstrassCurve

/-- The extension twist attached to a square root of `d` is isomorphic over the
ground field to the literal Weierstrass equation obtained by completing the
square and twisting the cubic. -/
theorem exists_smul_twist_eq_completedSquare
    {K L : Type*} [Field K] [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L]
    [Algebra.IsSeparable K L] (W : WeierstrassCurve K) (h2 : (2 : K) ≠ 0)
    {x : L} {d : K} (hx : x ∉ Set.range (algebraMap K L)) (hsq : x ^ 2 = algebraMap K L d) :
    ∃ C : VariableChange K, C • W.quadraticTwist L =
      ⟨0, d * (W.b₂ / 4), 0, d ^ 2 * (W.b₄ / 2), d ^ 3 * (W.b₆ / 4)⟩ := by
  have h2L : (2 : L) ≠ 0 := by
    rw [← map_ofNat (algebraMap K L) 2]
    exact (map_ne_zero (algebraMap K L)).2 h2
  have hhalf : x / 2 ∉ Set.range (algebraMap K L) := by
    rintro ⟨k, hk⟩
    exact hx ⟨k * 2, by rw [map_mul, map_ofNat, hk, div_mul_cancel₀ _ h2L]⟩
  have hsq' : (x / 2) ^ 2 = algebraMap K L (d / 4) := by rw [div_pow, hsq, map_div₀, map_ofNat]; norm_num
  obtain ⟨C, hC⟩ := W.exists_smul_quadraticTwist_eq hhalf
  refine ⟨C, ?_⟩
  rw [hC, Algebra.IsQuadraticExtension.trace_eq_zero_of_sq_eq hhalf hsq',
    Algebra.IsQuadraticExtension.norm_eq_neg_of_sq_eq hhalf hsq']
  have h4 : (4 : K) ≠ 0 := by simpa [show (4 : K) = 2 ^ 2 by ring] using pow_ne_zero 2 h2
  ext <;> simp [quadraticTwistOf, b₂, b₄, b₆] <;> field_simp <;> ring

/-- Good reduction of the concrete `d`-twist equation is detected by the
quadratic character of the actual square-root extension. -/
theorem completedSquare_good_iff_inertia_character
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    [DecidableEq (AlgebraicClosure K)] {x : L} {d : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hsq : x ^ 2 = algebraMap K L d)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0) :
    ((⟨0, d * (W.b₂ / 4), 0, d ^ 2 * (W.b₄ / 2), d ^ 3 * (W.b₆ / 4)⟩ :
      WeierstrassCurve K).minimal 𝒪[K]).HasGoodReduction 𝒪[K] ↔
      ∀ σ ∈ inertiaSubgroup K, ∀ y, W.tateModuleGaloisRepresentation ℓ σ y =
        (Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) : ℤ) • y := by
  obtain ⟨C, hC⟩ := W.exists_smul_twist_eq_completedSquare h2 hx hsq
  rw [← hC, hasGoodReduction_minimal_smul_iff]
  exact W.minimal_twist_good_iff_inertia_character L ℓ hℓ

end WeierstrassCurve

namespace TauCeti

/-- A ramified quadratic extension gives a genuinely nontrivial character on
the inertia subgroup. -/
theorem exists_inertia_quadraticCharacter_ne_one_iff
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L] :
    (∃ σ ∈ inertiaSubgroup K,
      Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) ≠ 1) ↔
      ¬ IsUnramified K L := by
  classical
  rw [← inertiaSubgroup_le_fixingSubgroup_iff L]
  have fixed (σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
      Algebra.IsQuadraticExtension.quadraticCharacter K L (σ.restrictNormal L) = 1 ↔
        σ ∈ L.fixingSubgroup := by
    rw [Algebra.IsQuadraticExtension.quadraticCharacter_eq_one_iff,
      AlgEquiv.restrictNormal_eq_one_iff, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · rintro ⟨σ, hσ, hχ⟩ h
    exact hχ ((fixed σ).2 (h hσ))
  · intro h
    by_contra! hfix
    exact h (fun σ hσ ↦ (fixed σ).1 (hfix σ hσ))

end TauCeti

namespace TauCeti

/-- In odd residue characteristic, every pair of nontrivial continuous
quadratic characters of the absolute inertia group coincide. Characters need
only be defined on inertia. -/
theorem inertia_quadraticCharacter_unique
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (hp : Nat.Coprime 2 (ringChar 𝓀[K])) (χ ψ : inertiaSubgroup K →* ℤˣ)
    (hcχ : Continuous χ) (hcψ : Continuous ψ) (hnχ : χ ≠ 1) (hnψ : ψ ≠ 1) :
    χ = ψ := by
  classical
  let ι := Subgroup.inclusion (wildInertiaSubgroup_le_inertiaSubgroup K)
  have hwild (f : inertiaSubgroup K →* ℤˣ) (hf : Continuous f)
      (w : wildInertiaSubgroup K) : f (ι w) = 1 := by
    have hc : Continuous ι := continuous_subtypeVal.subtype_mk _
    have hk : (f.comp ι).ker = ⊤ :=
      (isProP_wildInertiaSubgroup K (ringChar 𝓀[K])).ker_eq_top_of_coprime_card
        (hf.comp hc) (by simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using hp)
    exact (show w ∈ (f.comp ι).ker from hk ▸ Subgroup.mem_top w)
  obtain ⟨τ, hτ⟩ := exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top K
  have determine (f g : inertiaSubgroup K →* ℤˣ) (hf : Continuous f) (hg : Continuous g)
      (ht : f τ = g τ) : f = g := by
    have : CompactSpace (inertiaSubgroup K) :=
      isCompact_iff_compactSpace.1 (isClosed_inertiaSubgroup K).isCompact
    let S := (Subgroup.zpowers τ).topologicalClosure
    have hS : S.map (inertiaTameCharacter K).toMonoidHom = ⊤ := by
      rw [show S = _ from rfl, MonoidHom.map_topologicalClosure _
        (inertiaTameCharacter K).continuous _ (Subgroup.zpowers τ).isClosed_topologicalClosure.isCompact,
        MonoidHom.map_zpowers]
      exact hτ
    have heq : S ≤ f.eqLocus g :=
      Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.mpr ht) (isClosed_eq hf hg)
    apply MonoidHom.ext
    intro σ
    obtain ⟨c, hc, hct⟩ : inertiaTameCharacter K σ ∈ S.map (inertiaTameCharacter K).toMonoidHom :=
      hS ▸ Subgroup.mem_top _
    have hw : c⁻¹ * σ ∈ (wildInertiaSubgroup K).subgroupOf (inertiaSubgroup K) := by
      rw [← ker_inertiaTameCharacter, MonoidHom.mem_ker, map_mul, map_inv]
      exact inv_mul_eq_one.2 hct
    let w : wildInertiaSubgroup K := ⟨_, hw⟩
    have hw' : ι w = c⁻¹ * σ := rfl
    have hf' := hwild f hf w
    have hg' := hwild g hg w
    rw [hw', map_mul, map_inv, inv_mul_eq_one] at hf' hg'
    exact hf'.symm.trans ((heq hc).trans hg')
  have minus (f : inertiaSubgroup K →* ℤˣ) (hf : Continuous f) (hn : f ≠ 1) :
      f τ = -1 := (Int.units_eq_one_or _).resolve_left (fun h ↦ hn
        (determine f 1 hf continuous_const h))
  exact determine χ ψ hcχ hcψ ((minus χ hcχ hnχ).trans (minus ψ hcψ hnψ).symm)

end TauCeti

namespace WeierstrassCurve

/-- At an odd place of bad reduction with scalar quadratic inertia, twisting
by any ramified square-root extension gives good reduction of the explicit
twist. Both the restriction to inertia and the reduction test are geometric. -/
theorem completedSquare_good_of_scalar_inertia
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (hp : Nat.Coprime 2 (ringChar 𝓀[K]))
    (L : IntermediateField K (AlgebraicClosure K))
    [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
    [DecidableEq (AlgebraicClosure K)] {x : L} {d : K}
    (hx : x ∉ Set.range (algebraMap K L)) (hsq : x ^ 2 = algebraMap K L d)
    (hram : ¬ IsUnramified K L) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0)
    (hbad : ¬ (W.minimal 𝒪[K]).HasGoodReduction 𝒪[K])
    (χ : inertiaSubgroup K →* ℤˣ) (hcχ : Continuous χ)
    (hscalar : ∀ σ : inertiaSubgroup K, ∀ y, W.tateModuleGaloisRepresentation ℓ σ.val y =
      (χ σ : ℤ) • y) :
    ((⟨0, d * (W.b₂ / 4), 0, d ^ 2 * (W.b₄ / 2), d ^ 3 * (W.b₆ / 4)⟩ :
      WeierstrassCurve K).minimal 𝒪[K]).HasGoodReduction 𝒪[K] := by
  let ψ : inertiaSubgroup K →* ℤˣ :=
    (Algebra.IsQuadraticExtension.quadraticCharacter K L).comp
      ((AlgEquiv.restrictNormalHom L).comp (inertiaSubgroup K).subtype)
  have hres : Continuous (AlgEquiv.restrictNormalHom L :
      Field.absoluteGaloisGroup K →* (L ≃ₐ[K] L)) := InfiniteGalois.restrictNormalHom_continuous L
  have hfin : Continuous (Algebra.IsQuadraticExtension.quadraticCharacter K L) :=
    continuous_of_discreteTopology
  have hcψ : Continuous ψ :=
    hfin.comp (hres.comp (continuous_subtypeVal : Continuous (inertiaSubgroup K).subtype))
  obtain ⟨σ, hσ, he⟩ := (TauCeti.exists_inertia_quadraticCharacter_ne_one_iff L).2 hram
  have hnψ : ψ ≠ 1 := by
    intro h
    apply he
    change ψ ⟨σ, hσ⟩ = 1
    rw [h]
    rfl
  have hnχ : χ ≠ 1 := by
    intro h
    apply hbad
    apply hasGoodReduction_of_forall_mem_inertiaSubgroup_tateModuleGaloisRepresentation_eq_one _ hℓ
    intro τ hτ
    apply (tate_trivial_coordinate_change_iff W _ (AlgebraicClosure K) ℓ τ).2
    apply LinearMap.ext
    intro y
    simpa [h] using hscalar ⟨τ, hτ⟩ y
  have heq := TauCeti.inertia_quadraticCharacter_unique hp χ ψ hcχ hcψ hnχ hnψ
  apply (W.completedSquare_good_iff_inertia_character h2 L hx hsq ℓ hℓ).2
  intro τ hτ y
  change W.tateModuleGaloisRepresentation ℓ τ y = (ψ ⟨τ, hτ⟩ : ℤ) • y
  rw [← heq]
  exact hscalar ⟨τ, hτ⟩ y

end WeierstrassCurve

namespace TauCeti

/-- A square root of a uniformizer forces ramification, by parity of the
normalized valuation. -/
theorem not_isUnramified_of_square_uniformizer
    {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    [Algebra K L] [ValuativeExtension K L] {π : 𝒪[K]} (hπ : Irreducible π)
    {x : L} (hx : x ^ 2 = algebraMap K L (π : K)) : ¬ IsUnramified K L := by
  intro hu
  have hπ' : (π : K) ≠ 0 := fun h ↦ hπ.ne_zero (Subtype.ext h)
  let u : Kˣ := Units.mk0 (π : K) hπ'
  have hx' : x ≠ 0 := by
    intro h
    exact hπ' ((map_eq_zero (algebraMap K L)).1 (by simpa [h] using hx.symm))
  let v : Lˣ := Units.mk0 x hx'
  have he : v ^ 2 = Units.map (algebraMap K L : K →* L) u := Units.ext hx
  have hv := congrArg (fun z : Lˣ ↦ (normalizedValuation L z).toAdd) he
  rw [map_pow, toAdd_pow,
    (isUnramified_iff_normalizedValuation_algebraMap K L).1 hu u] at hv
  have hu' : normalizedValuation K u = Multiplicative.ofAdd (1 : ℤ) := normalizedValuation_irreducible hπ
  rw [hu', toAdd_ofAdd, nsmul_eq_mul] at hv
  omega

end TauCeti

namespace WeierstrassCurve

/-- At an odd place of bad reduction where inertia acts on the Tate module
through a continuous character with values in the signs, the twist by the
uniformizer has good reduction. -/
theorem uniformizer_completedSquare_good_of_scalar_inertia
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (hp : Nat.Coprime 2 (ringChar 𝓀[K])) {π : 𝒪[K]} (hπ : Irreducible π)
    [DecidableEq (AlgebraicClosure K)] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0)
    (hbad : ¬ (W.minimal 𝒪[K]).HasGoodReduction 𝒪[K])
    (χ : inertiaSubgroup K →* ℤˣ) (hcχ : Continuous χ)
    (hscalar : ∀ σ : inertiaSubgroup K, ∀ y, W.tateModuleGaloisRepresentation ℓ σ.val y =
      (χ σ : ℤ) • y) :
    ((⟨0, (π : K) * (W.b₂ / 4), 0, (π : K) ^ 2 * (W.b₄ / 2), (π : K) ^ 3 * (W.b₆ / 4)⟩ :
      WeierstrassCurve K).minimal 𝒪[K]).HasGoodReduction 𝒪[K] := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (π : K))
    (by decide : 0 < 2)
  have haK : a ∉ (⊥ : IntermediateField K (AlgebraicClosure K)) := by
    intro h
    obtain ⟨b, rfl⟩ := IntermediateField.mem_bot.mp h
    rw [← map_pow] at ha
    have hb := (algebraMap K (AlgebraicClosure K)).injective ha
    exact (TauCeti.not_isUnramified_of_square_uniformizer (K := K) (L := K) hπ hb)
      ((TauCeti.isUnramified_iff_normalizedValuation_algebraMap K K).2 fun _ ↦ rfl)
  let L := IntermediateField.adjoin K {a}
  have hfin : Module.finrank K L = 2 :=
    IntermediateField.finrank_adjoin_simple_eq_two_of_notMem_bot ha haK
  let : Algebra.IsQuadraticExtension K L := ⟨hfin⟩
  have := Algebra.isSeparable_of_finrank_eq_two h2 hfin
  let := algebraicExtensionValuativeRel K L
  let := algebraicExtensionNormedFieldTopology K L
  have := finiteExtension_isNonarchimedeanLocalField K L
  have := algebraicExtension_valuativeExtension K L
  let x : L := ⟨a, IntermediateField.subset_adjoin K _ (Set.mem_singleton a)⟩
  have hx : x ∉ Set.range (algebraMap K L) := by
    rintro ⟨b, hb⟩
    exact haK (IntermediateField.mem_bot.mpr ⟨b, congrArg Subtype.val hb⟩)
  have hs : x ^ 2 = algebraMap K L (π : K) := Subtype.ext ha
  exact W.completedSquare_good_of_scalar_inertia h2 hp L hx hs
    (TauCeti.not_isUnramified_of_square_uniformizer hπ hs) ℓ hℓ hbad χ hcχ hscalar

end WeierstrassCurve

namespace WeierstrassCurve

/-- A continuous representation whose values are the two scalar signs
determines a continuous sign character. -/
theorem exists_continuous_character_of_sign_action
    {G R V : Type*} [Group G] [TopologicalSpace G] [Ring R] [AddCommGroup V]
    [Module R V] [TopologicalSpace V] [T2Space V] (ρ : Representation R G V)
    (hc : ∀ x : V, Continuous fun g ↦ ρ g x) (hs : ∀ g, ρ g = 1 ∨ ρ g = -1) :
    ∃ χ : G →* ℤˣ, Continuous χ ∧ ∀ g x, ρ g x = (χ g : ℤ) • x := by
  classical
  by_cases he : (1 : Module.End R V) = -1
  · refine ⟨1, continuous_const, fun g x ↦ ?_⟩
    rcases hs g with h | h <;> simp [h, ← he]
  obtain ⟨x, hx⟩ : ∃ x : V, x ≠ -x := by
    by_contra! h
    exact he (LinearMap.ext fun x ↦ by simpa using h x)
  let χ : G →* ℤˣ :=
    { toFun := fun g ↦ if ρ g = 1 then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro g h
        rcases hs g with hg | hg <;> rcases hs h with hh | hh <;>
          simp [map_mul, hg, hh, Ne.symm he] }
  have hpos (g : G) : (ρ g = 1) ↔ ρ g x = x := by
    rcases hs g with hg | hg
    · simp [hg]
    · simpa [hg, Ne.symm he] using Ne.symm hx
  have hneg (g : G) : (ρ g ≠ 1) ↔ ρ g x = -x := by
    rcases hs g with hg | hg <;> simp [hg, Ne.symm he, hx]
  have hcl : IsClopen {g : G | ρ g = 1} := by
    constructor
    · simpa only [hpos] using (isClosed_eq (hc x) continuous_const : IsClosed {g | ρ g x = x})
    · rw [← isClosed_compl_iff]
      change IsClosed {g : G | ¬ ρ g = 1}
      simpa only [hneg] using (isClosed_eq (hc x) continuous_const : IsClosed {g | ρ g x = -x})
  refine ⟨χ, ?_, fun g x ↦ ?_⟩
  · apply Continuous.if _ continuous_const continuous_const
    simp [hcl.frontier_eq]
  · rcases hs g with hg | hg <;> simp [χ, hg, Ne.symm he]

/-- At an odd place of bad reduction, if every inertia element acts on the
actual Tate module by either scalar sign, twisting by the uniformizer restores
good reduction of the completed-square equation. -/
theorem uniformizer_completedSquare_good_of_inertia_signs
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (hp : Nat.Coprime 2 (ringChar 𝓀[K])) {π : 𝒪[K]} (hπ : Irreducible π)
    [DecidableEq (AlgebraicClosure K)] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0)
    (hbad : ¬ (W.minimal 𝒪[K]).HasGoodReduction 𝒪[K])
    (hs : ∀ σ ∈ inertiaSubgroup K, W.tateModuleGaloisRepresentation ℓ σ = 1 ∨
      W.tateModuleGaloisRepresentation ℓ σ = -1) :
    ((⟨0, (π : K) * (W.b₂ / 4), 0, (π : K) ^ 2 * (W.b₄ / 2), (π : K) ^ 3 * (W.b₆ / 4)⟩ :
      WeierstrassCurve K).minimal 𝒪[K]).HasGoodReduction 𝒪[K] := by
  let ρ := (W.tateModuleGaloisRepresentation (K := AlgebraicClosure K) ℓ).comp
    (inertiaSubgroup K).subtype
  have hcG (x : TateModule ℓ (W⁄(AlgebraicClosure K)).toAffine.Point) :
      Continuous fun σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K ↦
        W.tateModuleGaloisRepresentation ℓ σ x := by
    let f := fun q : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ×
      TateModule ℓ (W⁄(AlgebraicClosure K)).toAffine.Point ↦ W.tateModuleGaloisRepresentation ℓ q.1 q.2
    have hf : Continuous f := W.continuous_tateModuleGaloisRepresentation_apply ℓ
    let g := fun σ : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K ↦ (σ, x)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    change Continuous (f ∘ g)
    exact hf.comp hg
  have hc (x) : Continuous fun σ ↦ ρ σ x := by
    change Continuous ((fun σ : Field.absoluteGaloisGroup K ↦ W.tateModuleGaloisRepresentation ℓ σ x) ∘
      (inertiaSubgroup K).subtype)
    exact (hcG x).comp (continuous_subtypeVal : Continuous (inertiaSubgroup K).subtype)
  obtain ⟨χ, hcχ, hχ⟩ := exists_continuous_character_of_sign_action ρ hc (fun σ ↦ hs _ σ.property)
  exact W.uniformizer_completedSquare_good_of_scalar_inertia h2 hp hπ ℓ hℓ hbad χ hcχ hχ

end WeierstrassCurve

namespace WeierstrassCurve

/-- The symmetric-square matrix in the coordinates `x², xy, y²`. -/
def binarySymmetricSquare {K : Type*} [CommRing K]
    (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  !![M 0 0 ^ 2, 2 * M 0 0 * M 0 1, M 0 1 ^ 2;
     M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, M 0 1 * M 1 1;
     M 1 0 ^ 2, 2 * M 1 0 * M 1 1, M 1 1 ^ 2]

/-- The symmetric square over an integral domain detects a scalar sign. -/
private theorem sign_of_symmetricSquare_eq_one {K : Type*} [CommRing K] [IsDomain K]
    {M : Matrix (Fin 2) (Fin 2) K} (h : binarySymmetricSquare M = 1) : M = 1 ∨ M = -1 := by
  have ha : M 0 0 ^ 2 = 1 := by
    simpa [binarySymmetricSquare, Matrix.one_apply] using congrFun (congrFun h 0) 0
  have hb : M 0 1 = 0 := by
    have h' : M 0 1 ^ 2 = 0 := by
      simpa [binarySymmetricSquare, Matrix.one_apply] using congrFun (congrFun h 0) 2
    exact eq_zero_of_pow_eq_zero h'
  have hc : M 1 0 = 0 := by
    have h' : M 1 0 ^ 2 = 0 := by
      simpa [binarySymmetricSquare, Matrix.one_apply] using congrFun (congrFun h 2) 0
    exact eq_zero_of_pow_eq_zero h'
  have had : M 0 0 * M 1 1 = 1 := by
    simpa [binarySymmetricSquare, Matrix.one_apply, hb] using congrFun (congrFun h 1) 1
  have ha0 : M 0 0 ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by norm_num : 2 ≠ 0)] at ha
    exact zero_ne_one ha
  have hd : M 1 1 = M 0 0 := by
    apply mul_left_cancel₀ ha0
    rw [← pow_two, ha, had]
  have ha' : M 0 0 ^ 2 = (1 : K) ^ 2 := by simpa only [one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha' with hA | hA
  · left
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, hd, hb, hc]
  · right
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hA, hd, hb, hc]

/-- A two-element integral basis of the actual Tate module over the algebraic closure. -/
noncomputable def tateModuleBasisAtPlace
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq (AlgebraicClosure K)]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0) :
    Module.Basis (Fin 2) ℤ_[ℓ] (TateModule ℓ (W⁄(AlgebraicClosure K)).toAffine.Point) := by
  obtain rfl : ‹DecidableEq (AlgebraicClosure K)› = fun a b ↦ Classical.propDecidable (a = b) :=
    Subsingleton.elim _ _
  classical
  have hK : (ℓ : K) ≠ 0 := natCast_ne_zero_of_residueField_natCast_ne_zero hℓ
  have hM : (ℓ : AlgebraicClosure K) ≠ 0 := by
    rw [← map_natCast (algebraMap K (AlgebraicClosure K)) ℓ]
    exact (map_ne_zero _).2 hK
  have := (W⁄(AlgebraicClosure K)).free_tateModule hM
  have := (W⁄(AlgebraicClosure K)).finite_tateModule hM
  exact Module.finBasisOfFinrankEq _ _ ((W⁄(AlgebraicClosure K)).finrank_tateModule hM)

/-- Triviality of the symmetric square of the *actual* Tate action on inertia
at an odd place of bad reduction gives good reduction after twisting the
completed-square equation by the uniformizer. -/
theorem uniformizer_completedSquare_good_of_symmetricSquare_inertia
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (hp : Nat.Coprime 2 (ringChar 𝓀[K])) {π : 𝒪[K]} (hπ : Irreducible π)
    [DecidableEq (AlgebraicClosure K)] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0)
    (hbad : ¬ (W.minimal 𝒪[K]).HasGoodReduction 𝒪[K])
    (hs : ∀ σ ∈ inertiaSubgroup K, binarySymmetricSquare
      (LinearMap.toMatrixAlgEquiv (W.tateModuleBasisAtPlace ℓ hℓ)
        (W.tateModuleGaloisRepresentation ℓ σ)) = 1) :
    ((⟨0, (π : K) * (W.b₂ / 4), 0, (π : K) ^ 2 * (W.b₄ / 2), (π : K) ^ 3 * (W.b₆ / 4)⟩ :
      WeierstrassCurve K).minimal 𝒪[K]).HasGoodReduction 𝒪[K] := by
  apply W.uniformizer_completedSquare_good_of_inertia_signs h2 hp hπ ℓ hℓ hbad
  intro σ hσ
  let e := LinearMap.toMatrixAlgEquiv (W.tateModuleBasisAtPlace ℓ hℓ)
  rcases sign_of_symmetricSquare_eq_one (hs σ hσ) with h | h
  · left
    apply e.injective
    simpa only [map_one] using h
  · right
    apply e.injective
    simpa only [map_neg, map_one] using h

/-- Scalar extension to `ℚ_ℓ` of a family of integral three-dimensional
actions, followed by the intersection of their fixed spaces. -/
noncomputable def symmetricSquareFixedSpace {I : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    (A : I → Matrix (Fin 3) (Fin 3) ℤ_[ℓ]) : Submodule ℚ_[ℓ] (Fin 3 → ℚ_[ℓ]) :=
  ⨅ i, LinearMap.ker (((A i).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toLin' - 1)

private theorem eq_one_of_tame_defect_zero {I : Type*} {ℓ : ℕ} [Fact ℓ.Prime]
    (A : I → Matrix (Fin 3) (Fin 3) ℤ_[ℓ])
    (h : 3 - Module.finrank ℚ_[ℓ] (symmetricSquareFixedSpace A) = 0) (i : I) : A i = 1 := by
  have htop : symmetricSquareFixedSpace A = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [Module.finrank_fin_fun]
    have hle := (symmetricSquareFixedSpace A).finrank_le
    rw [Module.finrank_fin_fun] at hle
    omega
  have hlin : ((A i).map (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toLin' = (1 : Module.End ℚ_[ℓ] _) := by
    apply LinearMap.ext
    intro v
    have hv : v ∈ symmetricSquareFixedSpace A := htop ▸ Submodule.mem_top
    have := ((Submodule.mem_iInf _).mp hv) i
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp this)
  have heq : (A i).map (algebraMap ℤ_[ℓ] ℚ_[ℓ]) = (1 : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) := by
    apply Matrix.toLin'.injective
    rw [hlin]
    exact Matrix.mulVecLin_one.symm
  apply Matrix.ext
  intro j k
  apply Subtype.coe_injective
  have he := congrFun (congrFun heq j) k
  by_cases hj : j = k <;> simpa [Matrix.map_apply, Matrix.one_apply, hj] using he

/-- The tame summand of the adjoint Artin conductor, the codimension of
the actual inertia invariants on the rational symmetric-square Tate module. -/
noncomputable def symmetricSquareTameConductorExponent
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] [DecidableEq (AlgebraicClosure K)]
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0) : ℕ :=
  3 - Module.finrank ℚ_[ℓ] (symmetricSquareFixedSpace (fun σ : inertiaSubgroup K ↦
    binarySymmetricSquare (LinearMap.toMatrixAlgEquiv (W.tateModuleBasisAtPlace ℓ hℓ)
      (W.tateModuleGaloisRepresentation ℓ σ.val))))

/-- Vanishing of the tame part alone gives good reduction after a uniformizer
twist at an odd bad place. -/
theorem uniformizer_completedSquare_good_of_tame_conductor_zero
    {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (h2 : (2 : K) ≠ 0)
    (hp : Nat.Coprime 2 (ringChar 𝓀[K])) {π : 𝒪[K]} (hπ : Irreducible π)
    [DecidableEq (AlgebraicClosure K)] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : 𝓀[K]) ≠ 0)
    (hbad : ¬ (W.minimal 𝒪[K]).HasGoodReduction 𝒪[K])
    (hcond : W.symmetricSquareTameConductorExponent ℓ hℓ = 0) :
    ((⟨0, (π : K) * (W.b₂ / 4), 0, (π : K) ^ 2 * (W.b₄ / 2), (π : K) ^ 3 * (W.b₆ / 4)⟩ :
      WeierstrassCurve K).minimal 𝒪[K]).HasGoodReduction 𝒪[K] := by
  apply W.uniformizer_completedSquare_good_of_symmetricSquare_inertia h2 hp hπ ℓ hℓ hbad
  intro σ hσ
  exact eq_one_of_tame_defect_zero _ hcond (⟨σ, hσ⟩ : inertiaSubgroup K)

end WeierstrassCurve
