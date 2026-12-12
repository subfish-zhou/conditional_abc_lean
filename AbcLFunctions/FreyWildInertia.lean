import AbcLFunctions.FreyGoodTateInertia
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.PGroup

namespace AbcLFunctions
open WeierstrassCurve WeierstrassCurve.Affine
open Classical
noncomputable section

variable (t : AbcTriple) (p : ℕ) [Fact p.Prime]

private abbrev W := (freyCurve t).val
private abbrev E := ((W t).baseChange (PadicAlgCl p)).toAffine
private abbrev G := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
private abbrev T (n : ℕ) := AddSubgroup.torsionBy (E t p).Point (2^n : ℤ)

/-- All three nonzero two-torsion points have rational coordinates. -/
theorem frey_two_torsion_fixed (g : G p) (P : (E t p).Point) (hP : 2 • P = 0) :
    Point.map g.toAlgHom P = P := by
  cases P with
  | zero => exact map_zero _
  | some x y h =>
    have hy := (Point.some_add_self_eq_zero_iff h).mp (by simpa only [two_nsmul] using hP)
    have hy' : (2:PadicAlgCl p)*y=0 := by
      simpa [E,W,freyCurve,freyModel,WeierstrassCurve.baseChange,evalEval_polynomialY] using hy
    have hzero := (mul_eq_zero.mp hy').resolve_left (by norm_num)
    have he := (equation_iff ..).mp h.1
    simp [E,W,freyCurve,freyModel,WeierstrassCurve.baseChange,hzero] at he
    have hf : x*(x-t.a)*(x+t.b) = 0 := by linear_combination -he
    apply (Point.map_eq_self_iff ..).mpr
    simp only [Point.xCoord_some,Point.yCoord_some,AlgEquiv.coe_toAlgHom,hzero,map_zero,and_true]
    rcases mul_eq_zero.mp hf with h' | h'
    · rcases mul_eq_zero.mp h' with hx | hx
      · simp [hx]
      · simp [sub_eq_zero.mp hx]
    · simp [eq_neg_of_add_eq_zero_left h']

private theorem map_square (g : G p) (P : (E t p).Point) :
    Point.map (g^2).toAlgHom P = Point.map g.toAlgHom (Point.map g.toAlgHom P) := by
  cases P <;> rfl

/-- On the geometric two-power torsion the image of every Galois element
has order dividing a power of two. -/
theorem frey_twoPower_galois_power_fixed (g : G p) (n : ℕ) (P : (E t p).Point)
    (hP : (2^n:ℕ) • P = 0) : Point.map (g^(2^n:ℕ)).toAlgHom P = P := by
  induction n generalizing P with
  | zero =>
    have := (by simpa using hP : P = 0)
    simp [this]
  | succ n ih =>
    let u := g^(2^n:ℕ)
    let f : (E t p).Point →+ (E t p).Point := Point.map u.toAlgHom
    have hdouble : f (2 • P) = 2 • P := ih _ (by simpa [pow_succ,mul_smul] using hP)
    have hd : (2:ℕ) • (f P-P) = 0 := by rw [nsmul_sub,←map_nsmul,hdouble,sub_self]
    have hfix : f (f P-P) = f P-P := frey_two_torsion_fixed t p u _ hd
    rw [map_sub] at hfix
    rw [pow_succ,pow_mul,map_square]
    change f (f P) = P
    rw [two_nsmul] at hd
    calc
      f (f P) = (f (f P)-f P)+f P := by abel
      _ = (f P-P)+f P := by rw [hfix]
      _ = ((f P-P)+(f P-P))+P := by abel
      _ = P := by rw [hd,zero_add]

private def torsionAction (n : ℕ) : G p →* Multiplicative (AddAut (T t p n)) :=
  ((W t).torsionGaloisAction (K := PadicAlgCl p) (2^n)).comp (AlgEquiv.restrictScalarsHom ℚ)

private theorem torsionAction_apply (n : ℕ) (g : G p) (P : T t p n) :
    (Multiplicative.toAdd (torsionAction t p n g) P).val = Point.map g.toAlgHom P.val := by
  change (Multiplicative.toAdd ((W t).torsionGaloisAction _ (g.restrictScalars ℚ)) P).val = _
  rw [torsionGaloisAction_apply_coe,pointGaloisAction_apply]
  cases P.val <;> rfl

private theorem torsionAction_range_two (n : ℕ) : IsPGroup 2 (torsionAction t p n).range := by
  apply isPGroup_iff_pow_pow_eq_one.mpr
  rintro ⟨_,g,rfl⟩
  refine ⟨n,Subtype.ext ?_⟩
  change (torsionAction t p n g)^(2^n:ℕ) = 1
  rw [←map_pow]
  apply Multiplicative.toAdd.injective
  apply AddEquiv.ext
  intro P
  apply Subtype.ext
  rw [torsionAction_apply]
  apply frey_twoPower_galois_power_fixed
  exact_mod_cast (Submodule.mem_torsionBy_iff _ _).mp P.property

private instance torsionFinite (n : ℕ) : Finite (T t p n) := by
  have : (W t).IsElliptic := (freyCurve t).property
  apply Nat.finite_of_card_ne_zero
  rw [show Nat.card (T t p n) = (2^n : ℤ).natAbs^2 from
    ((W t).baseChange (PadicAlgCl p)).natCard_torsionBy (n := 2^n) (by simp)]
  positivity

private def torsionCoordinates (n : ℕ) : Set (PadicAlgCl p) :=
  Set.range (fun P : T t p n => P.val.xCoord) ∪ Set.range (fun P : T t p n => P.val.yCoord)

/-- The field generated over the local field by all geometric two-power division
coordinates at level n. -/
def freyTwoPowerDivisionField (n : ℕ) : IntermediateField ℚ_[p] (PadicAlgCl p) :=
  IntermediateField.adjoin ℚ_[p] (torsionCoordinates t p n)

instance freyTwoPowerDivisionField_finite (n : ℕ) :
    FiniteDimensional ℚ_[p] (freyTwoPowerDivisionField t p n) := by
  have : (torsionCoordinates t p n).Finite := (Set.finite_range _).union (Set.finite_range _)
  let := this.to_subtype
  exact IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x

private theorem torsion_ker_iff (n : ℕ) (g : G p) :
    g ∈ (torsionAction t p n).ker ↔ ∀ P : T t p n, Point.map g.toAlgHom P.val = P.val := by
  change torsionAction t p n g = 1 ↔ _
  refine ⟨fun h P => ?_,fun h => ?_⟩
  · rw [← torsionAction_apply t p n g P,h]
    rfl
  · apply Multiplicative.toAdd.injective
    apply AddEquiv.ext
    intro P
    exact Subtype.ext ((torsionAction_apply t p n g P).trans (h P))

private theorem divisionField_fixing (n : ℕ) :
    (freyTwoPowerDivisionField t p n).fixingSubgroup = (torsionAction t p n).ker := by
  ext g
  rw [torsion_ker_iff,IntermediateField.mem_fixingSubgroup_iff]
  change (∀ x ∈ IntermediateField.adjoin ℚ_[p] (torsionCoordinates t p n), g • x = x) ↔ _
  rw [IntermediateField.forall_mem_adjoin_smul_eq_self_iff]
  constructor
  · intro h P
    exact (Point.map_eq_self_iff _ _).mpr ⟨h _ (Or.inl ⟨P,rfl⟩),h _ (Or.inr ⟨P,rfl⟩)⟩
  · rintro h _ (⟨P,rfl⟩ | ⟨P,rfl⟩)
    · exact ((Point.map_eq_self_iff _ _).mp (h P)).1
    · exact ((Point.map_eq_self_iff _ _).mp (h P)).2

instance freyTwoPowerDivisionField_isGalois (n : ℕ) :
    IsGalois ℚ_[p] (freyTwoPowerDivisionField t p n) := by
  apply (InfiniteGalois.normal_iff_isGalois _).mp
  rw [divisionField_fixing]
  infer_instance

theorem freyTwoPowerDivisionField_degree (n : ℕ) :
    ∃ k : ℕ, Module.finrank ℚ_[p] (freyTwoPowerDivisionField t p n) = 2^k := by
  rw [IntermediateField.finrank_eq_fixingSubgroup_index,divisionField_fixing,Subgroup.index_ker]
  let : Finite (AddAut (T t p n)) :=
    Finite.of_injective (fun f : AddAut (T t p n) => (f : T t p n → T t p n)) DFunLike.coe_injective
  exact IsPGroup.iff_card.mp (torsionAction_range_two t p n)

/-- Inertia in a finite intermediate extension, computed with the restriction
of the canonical valuation on the algebraic closure. -/
abbrev padicIntermediateIntegers (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :=
  (padicAlgClIntegers p).comap L.val.toRingHom

/-- The absolute wild inertia group of the local field, defined as the subgroup
fixing every finite Galois tame extension. For finite Galois extensions of a
local field, tameness means inertia has order prime to the residue characteristic. -/
def padicWildInertia : Subgroup (G p) :=
  ⨅ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] L)
    (_ : IsGalois ℚ_[p] L) (_ : ¬p ∣ Nat.card ((padicIntermediateIntegers p L).inertiaSubgroup ℚ_[p])),
      L.fixingSubgroup

theorem freyTwoPowerDivisionField_tame (hp₂ : p ≠ 2) (n : ℕ) :
    ¬p ∣ Nat.card ((padicIntermediateIntegers p (freyTwoPowerDivisionField t p n)).inertiaSubgroup ℚ_[p]) := by
  let L := freyTwoPowerDivisionField t p n
  let A := padicIntermediateIntegers p L
  have h : Nat.card (A.inertiaSubgroup ℚ_[p]) ∣ Module.finrank ℚ_[p] L := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact (A.inertiaSubgroup ℚ_[p]).card_subgroup_dvd_card.trans (A.decompositionSubgroup ℚ_[p]).card_subgroup_dvd_card
  obtain ⟨k,hk⟩ := freyTwoPowerDivisionField_degree t p n
  have hp := (Fact.out : p.Prime)
  intro hdiv
  have hp₂' : p ∣ 2^k := hk ▸ hdiv.trans h
  exact hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hp₂'))

/-- Wild inertia acts trivially at every level of two-power torsion at odd p,
including the primes of multiplicative reduction. -/
theorem frey_twoPower_torsion_fixed_by_wild (hp₂ : p ≠ 2) (g : G p) (hg : g ∈ padicWildInertia p)
    (n : ℕ) (P : (E t p).Point) (hP : (2^n:ℕ) • P = 0) : Point.map g.toAlgHom P = P := by
  simp only [padicWildInertia,Subgroup.mem_iInf] at hg
  have h := hg (freyTwoPowerDivisionField t p n) inferInstance inferInstance (freyTwoPowerDivisionField_tame t p hp₂ n)
  rw [divisionField_fixing,torsion_ker_iff] at h
  apply h ⟨P,(Submodule.mem_torsionBy_iff _ _).mpr (by exact_mod_cast hP)⟩

/-- Absolute wild inertia fixes the integral two-adic Tate module at odd p. -/
theorem frey_twoAdicTate_wild_trivial (hp₂ : p ≠ 2) (g : G p) (hg : g ∈ padicWildInertia p) :
    twoAdicTateLinearMap (Point.map g.toAlgHom : freyGeometricPoints t p →+ freyGeometricPoints t p) = LinearMap.id := by
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  exact funext (fun j => frey_twoPower_torsion_fixed_by_wild t p hp₂ g hg j (s.val j)
    (twoAdicTateModule_killed s j))

/-- Absolute wild inertia fixes the rational symmetric square at every odd p. -/
theorem frey_symmetricSquare_wild_trivial (hp₂ : p ≠ 2) (g : G p) (hg : g ∈ padicWildInertia p)
    (v : twoAdicTateSymmetricSquare (freyGeometricPoints t p)) :
    twoAdicTateSymmetricMap (Point.map g.toAlgHom) v.val = v.val := by
  simp [twoAdicTateSymmetricMap,frey_twoAdicTate_wild_trivial t p hp₂ g hg,LinearMap.baseChange_id]

end
end AbcLFunctions
