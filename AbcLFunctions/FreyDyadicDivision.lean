import AbcLFunctions.FreyWildInertia
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Torsion.Structure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

namespace AbcLFunctions
open WeierstrassCurve WeierstrassCurve.Affine
open Classical
noncomputable section
variable (t : AbcTriple)
private abbrev K := PadicAlgCl 2
private abbrev W := (freyCurve t).val
private abbrev A := freyGeometricPoints t 2
private abbrev T (n : ℕ) := AddSubgroup.torsionBy (A t) (3^n : ℤ)

section Relative
variable (F : Type) [Field F] [CharZero F] [Algebra F K]
private abbrev G := K ≃ₐ[F] K
private def coordinates (n : ℕ) : Set K :=
  Set.range (fun P : T t n => P.val.xCoord) ∪ Set.range (fun P : T t n => P.val.yCoord)

/-- Coordinates of all geometric three-power torsion over the chosen dyadic base. -/
def freyDyadicThreePowerField (n : ℕ) : IntermediateField F K :=
  IntermediateField.adjoin F (coordinates t n)

private instance torsionFinite (n : ℕ) : Finite (T t n) := by
  have : (W t).IsElliptic := (freyCurve t).property
  apply Nat.finite_of_card_ne_zero
  rw [show Nat.card (T t n) = (3^n:ℤ).natAbs^2 from
    ((W t).baseChange K).natCard_torsionBy (n := 3^n) (by simp)]
  positivity

instance freyDyadicThreePowerField_finite [Algebra.IsAlgebraic F K] (n : ℕ) :
    FiniteDimensional F (freyDyadicThreePowerField t F n) := by
  have : (coordinates t n).Finite := (Set.finite_range _).union (Set.finite_range _)
  let := this.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private def action (n : ℕ) : G F →* Multiplicative (AddAut (T t n)) :=
  ((W t).torsionGaloisAction (K := K) (3^n)).comp (AlgEquiv.restrictScalarsHom ℚ)

private theorem action_apply (n : ℕ) (g : G F) (P : T t n) :
    (Multiplicative.toAdd (action t F n g) P).val = Point.map g.toAlgHom P.val := by
  change (Multiplicative.toAdd ((W t).torsionGaloisAction _ (g.restrictScalars ℚ)) P).val = _
  rw [torsionGaloisAction_apply_coe,pointGaloisAction_apply]
  cases P.val <;> rfl

private theorem action_ker_iff (n : ℕ) (g : G F) :
    g ∈ (action t F n).ker ↔ ∀ P : T t n, Point.map g.toAlgHom P.val = P.val := by
  change action t F n g = 1 ↔ _
  refine ⟨fun h P => ?_,fun h => ?_⟩
  · rw [← action_apply t F n g P,h]
    rfl
  · apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro P
    exact Subtype.ext ((action_apply t F n g P).trans (h P))

private theorem fixing (n : ℕ) :
    (freyDyadicThreePowerField t F n).fixingSubgroup = (action t F n).ker := by
  ext g
  rw [action_ker_iff,IntermediateField.mem_fixingSubgroup_iff]
  change (∀ x ∈ IntermediateField.adjoin F (coordinates t n), g • x = x) ↔ _
  rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
  constructor
  · intro h P
    exact (Point.map_eq_self_iff _ _).mpr ⟨h _ (Or.inl ⟨P,rfl⟩),h _ (Or.inr ⟨P,rfl⟩)⟩
  · rintro h _ (⟨P,rfl⟩ | ⟨P,rfl⟩)
    · exact ((Point.map_eq_self_iff _ _).mp (h P)).1
    · exact ((Point.map_eq_self_iff _ _).mp (h P)).2

instance freyDyadicThreePowerField_isGalois [IsGalois F K] (n : ℕ) :
    IsGalois F (freyDyadicThreePowerField t F n) := by
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  rw [fixing]
  infer_instance
end Relative

/-- The field of definition of the nine geometric three-torsion points over
Q₂ has degree dividing the order of GL₂(F₃). -/
theorem freyDyadicThreeDivision_degree_dvd :
    Module.finrank ℚ_[2] (freyDyadicThreePowerField t ℚ_[2] 1) ∣ 48 := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,fixing,Subgroup.index_ker]
  apply (action t ℚ_[2] 1).range.card_subgroup_dvd_card.trans
  apply dvd_of_eq
  let V := AddSubgroup.torsionBy (A t) (3:ℤ)
  let : Module (ZMod 3) V := TauCeti.Isogeny.pointTorsionModule ((W t).baseChange K).toAffine 3
  change Nat.card (Multiplicative (AddAut V)) = 48
  have : (W t).IsElliptic := (freyCurve t).property
  obtain ⟨b⟩ := ((W t).baseChange K).nonempty_basis_torsionBy 3 (by norm_num)
  let e : AddAut V ≃ (V ≃ₗ[ZMod 3] V) :=
    { toFun := fun a => { a with map_smul' := ZMod.map_smul a }
      invFun := fun a => a.toAddEquiv
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let M := Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)
  let c : M ≃ (V ≃ₗ[ZMod 3] V) :=
    ((Matrix.GeneralLinearGroup.toLin' b).trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)).toEquiv
  rw [Nat.card_congr ((Multiplicative.toAdd.trans e).trans c.symm),Matrix.card_GL_field]
  decide

private abbrev L := freyDyadicThreePowerField t ℚ_[2] 1

private theorem fixes_three (g : G (L t)) (P : A t) (hP : (3:ℕ) • P = 0) :
    Point.map g.toAlgHom P = P := by
  let Q : T t 1 := ⟨P,(Submodule.mem_torsionBy_iff _ _).mpr (by exact_mod_cast hP)⟩
  apply (Point.map_eq_self_iff _ _).mpr
  have hfix (z : K) (hz : z ∈ coordinates t 1) : g z = z :=
    g.commutes (⟨z,IntermediateField.subset_adjoin _ _ hz⟩ : L t)
  exact ⟨hfix _ (Or.inl ⟨Q,rfl⟩),hfix _ (Or.inr ⟨Q,rfl⟩)⟩

private theorem cube_map (g : G (L t)) (P : A t) :
    Point.map (g^3).toAlgHom P =
      Point.map g.toAlgHom (Point.map g.toAlgHom (Point.map g.toAlgHom P)) := by
  cases P <;> rfl

private theorem power_fixed (g : G (L t)) (n : ℕ) (P : A t) (hP : (3^n:ℕ) • P = 0) :
    Point.map (g^(3^n:ℕ)).toAlgHom P = P := by
  induction n generalizing P with
  | zero =>
    have := (by simpa using hP : P = 0)
    simp [this]
  | succ n ih =>
    let u := g^(3^n:ℕ)
    let f : A t →+ A t := Point.map u.toAlgHom
    have htriple : f (3 • P) = 3 • P := ih _ (by simpa [pow_succ,mul_smul] using hP)
    let d := f P-P
    have hd : (3:ℕ) • d = 0 := by dsimp [d]; rw [nsmul_sub,←map_nsmul,htriple,sub_self]
    have hfix : f d = d := fixes_three t u d hd
    have he : f P = d+P := by dsimp [d]; abel
    have he₂ : f (f P) = d+(d+P) := by
      calc f (f P) = f (d+P) := congrArg f he
           _ = d+(d+P) := by rw [map_add,hfix,he]
    rw [pow_succ,pow_mul,cube_map]
    change f (f (f P)) = P
    calc
      _ = f (d+(d+P)) := congrArg f he₂
      _ = d+(d+(d+P)) := by rw [map_add,map_add,hfix,he]
      _ = (3:ℕ) • d+P := by abel
      _ = P := by rw [hd,zero_add]

/-- Above the degree-at-most-48 field Q₂(E[3]), all further three-power
division fields have three-power degree. -/
theorem freyDyadicThreePower_relative_degree (n : ℕ) :
    ∃ k : ℕ, Module.finrank (L t) (freyDyadicThreePowerField t (L t) n) = 3^k := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,fixing,Subgroup.index_ker]
  let : Finite (AddAut (T t n)) :=
    Finite.of_injective (fun f : AddAut (T t n) => (f : T t n → T t n)) DFunLike.coe_injective
  apply IsPGroup.iff_card.mp
  apply isPGroup_iff_pow_pow_eq_one.mpr
  rintro ⟨_,g,rfl⟩
  refine ⟨n,Subtype.ext ?_⟩
  change (action t (L t) n g)^(3^n:ℕ) = 1
  rw [←map_pow]
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro P
  apply Subtype.ext
  rw [action_apply]
  apply power_fixed
  exact_mod_cast (Submodule.mem_torsionBy_iff _ _).mp P.property

/-- Absolute wild inertia over the finite intermediate base F, using the
restriction of the canonical valuation of the algebraic closure. -/
def dyadicRelativeWildInertia (F : IntermediateField ℚ_[2] K) : Subgroup (G F) :=
  ⨅ (M : IntermediateField F K) (_ : FiniteDimensional F M) (_ : IsGalois F M)
    (_ : ¬2 ∣ Nat.card (((padicAlgClIntegers 2).comap M.val.toRingHom).inertiaSubgroup F)),
      M.fixingSubgroup

/-- After adjoining E[3] the relative absolute wild inertia fixes all
geometric three-power torsion of the Frey curve, at the dyadic place. -/
theorem freyDyadicThreePower_wild_fixed (g : G (L t)) (hg : g ∈ dyadicRelativeWildInertia (L t))
    (n : ℕ) (P : A t) (hP : (3^n:ℕ) • P = 0) : Point.map g.toAlgHom P = P := by
  let M := freyDyadicThreePowerField t (L t) n
  let B := (padicAlgClIntegers 2).comap M.val.toRingHom
  have h : Nat.card (B.inertiaSubgroup (L t)) ∣ Module.finrank (L t) M := by
    rw [←IsGalois.card_aut_eq_finrank]
    exact (B.inertiaSubgroup (L t)).card_subgroup_dvd_card.trans (B.decompositionSubgroup (L t)).card_subgroup_dvd_card
  obtain ⟨k,hk⟩ := freyDyadicThreePower_relative_degree t n
  have ht : ¬2 ∣ Nat.card (B.inertiaSubgroup (L t)) := fun h2 => by
    have h3 : 2 ∣ 3^k := hk ▸ h2.trans h
    exact (by decide : ¬2 ∣ 3) (Nat.prime_two.dvd_of_dvd_pow h3)
  simp only [dyadicRelativeWildInertia,Subgroup.mem_iInf] at hg
  have hf := hg M inferInstance inferInstance ht
  rw [show M = freyDyadicThreePowerField t (L t) n from rfl,fixing,action_ker_iff] at hf
  exact hf ⟨P,(Submodule.mem_torsionBy_iff _ _).mpr (by exact_mod_cast hP)⟩

end
end AbcLFunctions
