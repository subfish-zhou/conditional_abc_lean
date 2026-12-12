import AbcLFunctions.Curves
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Torsion
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.LocallyConstant.Basic

/-! The rational torsion and Tate–Shafarevich groups occurring in BSD. -/

namespace AbcLFunctions

noncomputable section

open scoped Classical

/-- The subgroup of finite-order rational points. -/
def rationalTorsionGroup (E : RationalCurve) : AddSubgroup E.val.toAffine.Point :=
  AddCommGroup.torsion E.val.toAffine.Point

/-- The cardinality of the actual rational torsion subgroup. -/
def rationalTorsionOrder (E : RationalCurve) : ℕ := Nat.card (rationalTorsionGroup E)

open WeierstrassCurve.Affine

private abbrev ClosurePoints (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K] :=
  (E.val.toAffine.baseChange (AlgebraicClosure K)).Point

private abbrev asAlgEquiv {K : Type} [Field K] (g : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := g

private def pointGalois (E : RationalCurve) {K : Type} [Field K] [Algebra ℚ K]
    (g : Field.absoluteGaloisGroup K) : ClosurePoints E K →+ ClosurePoints E K :=
  Point.map ((asAlgEquiv g).toAlgHom.restrictScalars ℚ)

private theorem pointGalois_mul (E : RationalCurve) {K : Type} [Field K] [Algebra ℚ K]
    (g h : Field.absoluteGaloisGroup K) (P : ClosurePoints E K) :
    pointGalois E (g * h) P = pointGalois E g (pointGalois E h P) := by
  unfold pointGalois
  rw [Point.map_map]
  rfl

private def globalCoboundary (E : RationalCurve) (P : ClosurePoints E ℚ)
    (g : Field.absoluteGaloisGroup ℚ) : ClosurePoints E ℚ := pointGalois E g P - P

private theorem closureEmbedding_tower (K : Type) [Field K] [Algebra ℚ K]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    (letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := j.toAlgebra
     letI : DistribSMul ℚ K := (Algebra.toModule : Module ℚ K).toDistribMulAction.toDistribSMul
     IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K)) :=
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := j.toAlgebra
  letI : DistribSMul ℚ K := (Algebra.toModule : Module ℚ K).toDistribMulAction.toDistribSMul
  by
    constructor
    intro x y z
    change j (x • y) * z = x • (j y * z)
    rw [Algebra.smul_def, map_mul, j.commutes, mul_assoc]
    rw [IsScalarTower.algebraMap_apply ℚ K (AlgebraicClosure K), ← Algebra.smul_def]
    let t := @AlgebraicClosure.instIsScalarTower K _ ℚ K _ _ _ (Algebra.id K) _ (by infer_instance)
    simpa only [one_smul, ← Algebra.algebraMap_eq_smul_one] using
      @IsScalarTower.smul_assoc ℚ K (AlgebraicClosure K) _ _ _ t x (1 : K) (j y * z)

private def restrictGaloisAlong (K : Type) [Field K] [Algebra ℚ K]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K) :
    Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ := by
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := j.toAlgebra
  letI : DistribSMul ℚ K := (Algebra.toModule : Module ℚ K).toDistribMulAction.toDistribSMul
  letI : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) := closureEmbedding_tower K j
  exact Field.absoluteGaloisGroup.mapOfAlgebra ℚ K

private theorem pointGalois_locallyConstant (E : RationalCurve) (P : ClosurePoints E ℚ) :
    IsLocallyConstant (fun g => pointGalois E g P) := by
  cases P with
  | zero => exact IsLocallyConstant.of_constant _ (fun _ _ => rfl)
  | some x y h =>
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro s
    let near (v : AlgebraicClosure ℚ) : Set (Field.absoluteGaloisGroup ℚ) :=
      (fun t : Field.absoluteGaloisGroup ℚ => asAlgEquiv (s⁻¹ * t)) ⁻¹'
        (MulAction.stabilizer (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) v : Set (_ ≃ₐ[ℚ] _))
    have hleft : Continuous (fun t : Field.absoluteGaloisGroup ℚ => asAlgEquiv (s⁻¹ * t)) :=
      continuous_const.mul continuous_id
    have hnear (v : AlgebraicClosure ℚ) : ∀ᶠ t in nhds s, t ∈ near v :=
      ((stabilizer_isOpen_of_isIntegral v).preimage hleft).mem_nhds
        (by simp; rfl)
    filter_upwards [hnear x, hnear y] with t htx hty
    have hfix (v : AlgebraicClosure ℚ) (hv : t ∈ near v) : asAlgEquiv t v = asAlgEquiv s v := by
      change asAlgEquiv (s⁻¹ * t) v = v at hv
      have hcomp := congrArg (asAlgEquiv s) hv
      change asAlgEquiv (s * (s⁻¹ * t)) v = asAlgEquiv s v at hcomp
      simpa only [mul_inv_cancel_left] using hcomp
    simp only [pointGalois, Point.map_some, Point.some.injEq]
    exact ⟨hfix x htx, hfix y hty⟩

private def LocalCoboundaryAlong (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (f : Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ) : Prop :=
  ∃ P : ClosurePoints E K, ∀ g : Field.absoluteGaloisGroup K,
    Point.map j (f (restrictGaloisAlong K j g)) = pointGalois E g P - P

set_option backward.isDefEq.respectTransparency false in
private theorem restrictGaloisAlong_commutes (K : Type) [Field K] [Algebra ℚ K]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (g : Field.absoluteGaloisGroup K) (x : AlgebraicClosure ℚ) :
    j (asAlgEquiv (restrictGaloisAlong K j g) x) = asAlgEquiv g (j x) :=
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := j.toAlgebra
  letI : DistribSMul ℚ K := (Algebra.toModule : Module ℚ K).toDistribMulAction.toDistribSMul
  letI : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) := closureEmbedding_tower K j
  AlgEquiv.restrictNormal_commutes ((asAlgEquiv g).restrictScalars ℚ) (AlgebraicClosure ℚ) x

private theorem closurePointMapAlong_commutes (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K]
    (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    (g : Field.absoluteGaloisGroup K) (P : ClosurePoints E ℚ) :
    Point.map j (pointGalois E (restrictGaloisAlong K j g) P) =
      pointGalois E g (Point.map j P) := by
  unfold pointGalois
  rw [Point.map_map, Point.map_map]
  apply congrArg (fun f => Point.map f P)
  ext x
  exact restrictGaloisAlong_commutes K j g x

set_option backward.isDefEq.respectTransparency false in
private theorem localCoboundaryAlong_transfer (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K]
    (j j' : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    {f : Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ}
    (hf : ∀ g h, f (g * h) = f g + pointGalois E g (f h))
    (hj : LocalCoboundaryAlong E K j f) : LocalCoboundaryAlong E K j' f :=
  letI : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) := j.toAlgebra
  letI : DistribSMul ℚ K := (Algebra.toModule : Module ℚ K).toDistribMulAction.toDistribSMul
  letI : IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) := closureEmbedding_tower K j
  by
    let a : Field.absoluteGaloisGroup ℚ :=
      Normal.algHomEquivAut ℚ (AlgebraicClosure K) (AlgebraicClosure ℚ) j'
    have ha : j.comp (asAlgEquiv a).toAlgHom = j' :=
      (Normal.algHomEquivAut ℚ (AlgebraicClosure K) (AlgebraicClosure ℚ)).symm_apply_apply j'
    obtain ⟨P, hP⟩ := hj
    refine ⟨P + Point.map j (f a), fun g => ?_⟩
    let r := restrictGaloisAlong K j g
    let r' := restrictGaloisAlong K j' g
    have hconj : r * a = a * r' := by
      change asAlgEquiv (r * a) = asAlgEquiv (a * r')
      ext x
      apply j.injective
      change j (asAlgEquiv r (asAlgEquiv a x)) = j (asAlgEquiv a (asAlgEquiv r' x))
      have hjx (v : AlgebraicClosure ℚ) : j (asAlgEquiv a v) = j' v := DFunLike.congr_fun ha v
      rw [restrictGaloisAlong_commutes, hjx, hjx, restrictGaloisAlong_commutes]
    have hcocycle := congrArg f hconj
    rw [hf, hf] at hcocycle
    have hvalue : pointGalois E a (f r') = f r + pointGalois E r (f a) - f a := by
      apply eq_sub_of_add_eq
      rw [add_comm]
      exact hcocycle.symm
    change Point.map j' (f r') = pointGalois E g (P + Point.map j (f a)) -
      (P + Point.map j (f a))
    rw [← ha]
    change Point.map (j.comp ((asAlgEquiv a).toAlgHom.restrictScalars ℚ)) (f r') = _
    rw [← Point.map_map, ← pointGalois, hvalue, map_sub, map_add]
    rw [closurePointMapAlong_commutes (E := E) K j g (f a), hP, map_add]
    abel


private def LocalCoboundary (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K]
    (f : Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ) : Prop :=
  ∀ j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K, LocalCoboundaryAlong E K j f

private theorem localCoboundary_iff_at_embedding (E : RationalCurve)
    (K : Type) [Field K] [Algebra ℚ K] (j : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K)
    {f : Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ}
    (hf : ∀ g h, f (g * h) = f g + pointGalois E g (f h)) :
    LocalCoboundary E K f ↔ LocalCoboundaryAlong E K j f :=
  ⟨fun h => h j, fun h j' => localCoboundaryAlong_transfer E K j j' hf h⟩

private def LocallyTrivialCocycle (E : RationalCurve)
    (f : Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ) : Prop :=
  IsLocallyConstant f ∧ (∀ g h, f (g * h) = f g + pointGalois E g (f h)) ∧
    LocalCoboundary E ℝ f ∧ ∀ (p : ℕ) [Fact p.Prime], LocalCoboundary E ℚ_[p] f

private theorem globalCoboundary_locallyTrivial (E : RationalCurve) (P : ClosurePoints E ℚ) :
    LocallyTrivialCocycle E (globalCoboundary E P) := by
  have hlocal (K : Type) [Field K] [Algebra ℚ K] :
      LocalCoboundary E K (globalCoboundary E P) := by
    intro j
    refine ⟨Point.map j P, fun g => ?_⟩
    rw [globalCoboundary, map_sub, closurePointMapAlong_commutes]
  refine ⟨(pointGalois_locallyConstant E P).comp (· - P), ?_, hlocal ℝ, fun p _ => hlocal ℚ_[p]⟩
  intro g h
  simp only [globalCoboundary, pointGalois_mul, map_sub]
  abel

private theorem LocalCoboundary.zero (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K] :
    LocalCoboundary E K 0 := fun _ => ⟨0, fun _ => by simp⟩

private theorem LocalCoboundary.add (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K]
    {f g : Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ}
    (hf : LocalCoboundary E K f) (hg : LocalCoboundary E K g) : LocalCoboundary E K (f + g) := by
  intro j
  obtain ⟨P, hP⟩ := hf j
  obtain ⟨Q, hQ⟩ := hg j
  refine ⟨P + Q, fun s => ?_⟩
  simp only [Pi.add_apply, map_add, hP, hQ]
  abel

private theorem LocalCoboundary.neg (E : RationalCurve) (K : Type) [Field K] [Algebra ℚ K]
    {f : Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ}
    (hf : LocalCoboundary E K f) : LocalCoboundary E K (-f) := by
  intro j
  obtain ⟨P, hP⟩ := hf j
  refine ⟨-P, fun s => ?_⟩
  simp only [Pi.neg_apply, map_neg, hP]
  abel

private def rationalShaCocycles (E : RationalCurve) :
    AddSubgroup (Field.absoluteGaloisGroup ℚ → ClosurePoints E ℚ) where
  carrier := {f | LocallyTrivialCocycle E f}
  zero_mem' := ⟨IsLocallyConstant.of_constant _ (fun _ _ => rfl), fun _ _ => by simp,
    LocalCoboundary.zero E ℝ, fun p _ => LocalCoboundary.zero E ℚ_[p]⟩
  add_mem' := by
    intro f g hf hg
    obtain ⟨hfc, hfm, hfR, hfp⟩ := hf
    obtain ⟨hgc, hgm, hgR, hgp⟩ := hg
    refine ⟨?_, ?_, hfR.add E ℝ hgR, fun p _ => (hfp p).add E ℚ_[p] (hgp p)⟩
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro s
      filter_upwards [hfc.eventually_eq s, hgc.eventually_eq s] with t ht ht'
      simp only [Pi.add_apply, ht, ht']
    · intro s t
      simp only [Pi.add_apply, hfm, hgm, map_add]
      abel
  neg_mem' := by
    intro f hf
    obtain ⟨hfc, hfm, hfR, hfp⟩ := hf
    refine ⟨hfc.comp (fun x => -x), ?_, hfR.neg E ℝ, fun p _ => (hfp p).neg E ℚ_[p]⟩
    intro s t
    simp only [Pi.neg_apply, hfm, neg_add_rev, map_neg]
    abel

private def globalCoboundaryHom (E : RationalCurve) :
    ClosurePoints E ℚ →+ rationalShaCocycles E where
  toFun P := ⟨globalCoboundary E P, globalCoboundary_locallyTrivial E P⟩
  map_zero' := by
    apply Subtype.ext
    funext g
    simp [globalCoboundary]
  map_add' P Q := by
    apply Subtype.ext
    funext g
    change globalCoboundary E (P + Q) g = globalCoboundary E P g + globalCoboundary E Q g
    simp only [globalCoboundary, map_add]
    abel

private def rationalShaCoboundaries (E : RationalCurve) : AddSubgroup (rationalShaCocycles E) :=
  (globalCoboundaryHom E).range

/-- The actual Tate–Shafarevich group over ℚ, as continuous global cocycles
that are coboundaries at the real place and all p-adic places, modulo global
coboundaries. The use of `IsLocallyConstant` gives the discrete coefficient topology.
At each place the test is equivalent to testing along any one embedding of algebraic closures. -/
def rationalShaGroup (E : RationalCurve) : Type := rationalShaCocycles E ⧸ rationalShaCoboundaries E

instance (E : RationalCurve) : AddCommGroup (rationalShaGroup E) :=
  inferInstanceAs (AddCommGroup (rationalShaCocycles E ⧸ rationalShaCoboundaries E))

/-- The natural cardinal of the actual Tate–Shafarevich group. At infinite
cardinality `Nat.card` is zero, so finiteness must follow at a nonzero BSD value. -/
def rationalShaOrder (E : RationalCurve) : ℕ := Nat.card (rationalShaGroup E)

theorem rationalTorsionGroup_finite_of_order_ne_zero (E : RationalCurve)
    (h : rationalTorsionOrder E ≠ 0) : Finite (rationalTorsionGroup E) :=
  Nat.finite_of_card_ne_zero h

theorem rationalShaGroup_finite_of_order_ne_zero (E : RationalCurve)
    (h : rationalShaOrder E ≠ 0) : Finite (rationalShaGroup E) :=
  Nat.finite_of_card_ne_zero h

end

end AbcLFunctions




