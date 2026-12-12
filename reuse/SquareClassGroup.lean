import AbcLFunctions.DirichletReflectionMatrix

/-! The finite group of unit square classes, and its Dirichlet characters. -/

namespace AbcLFunctions.DirichletSide

noncomputable section

/-- Squares form a subgroup of the units of the residue ring. -/
def unitSquareSubgroup (m : ℕ) : Subgroup (ZMod m)ˣ :=
  (powMonoidHom (α := (ZMod m)ˣ) 2).range

abbrev UnitSquareClass (m : ℕ) :=
  (ZMod m)ˣ ⧸ unitSquareSubgroup m

local instance (m : ℕ) [NeZero m] : Fintype (UnitSquareClass m) :=
  Fintype.ofFinite _

def unitSquareClassMap (m : ℕ) : (ZMod m)ˣ →* UnitSquareClass m :=
  QuotientGroup.mk' (unitSquareSubgroup m)

theorem unitSquareClass_sq (m : ℕ) (c : UnitSquareClass m) : c ^ (2 : ℕ) = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (unitSquareSubgroup m) c
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

/-- Natural numbers prime to the modulus map to their unit square classes. -/
def natUnitSquareClass {m : ℕ} (n : ℕ) (hn : n.Coprime m) : UnitSquareClass m :=
  unitSquareClassMap m (ZMod.unitOfCoprime n hn)

theorem natUnitSquareClass_eq_exists {m n n' : ℕ} [NeZero m]
    (hn : n.Coprime m) (hn' : n'.Coprime m)
    (h : natUnitSquareClass n hn = natUnitSquareClass n' hn') :
    ∃ t, t.Coprime m ∧ n' ≡ n * t ^ 2 [MOD m] := by
  obtain ⟨u, ⟨v, rfl⟩, hv⟩ := (QuotientGroup.mk'_eq_mk' (N := unitSquareSubgroup m)).mp h
  let t := (v : ZMod m).val
  have ht : (t : ZMod m) = v := ZMod.natCast_zmod_val _
  refine ⟨t, (ZMod.isUnit_iff_coprime t m).mp (ht.symm ▸ v.isUnit), ?_⟩
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [ht]
  have he := congrArg (fun v : (ZMod m)ˣ => (v : ZMod m)) hv
  change ((ZMod.unitOfCoprime n hn * v ^ 2 : (ZMod m)ˣ) : ZMod m) =
    (ZMod.unitOfCoprime n' hn' : ZMod m) at he
  simpa only [pow_two, Units.val_mul, ZMod.coe_unitOfCoprime] using he.symm

def squareClassDirichletCharacter {m : ℕ} (ψ : ProjectionChar (UnitSquareClass m)) :
    DirichletCharacter ℂ m :=
  MulChar.ofUnitHom
    ({ toFun := fun u => ψ (Additive.ofMul (unitSquareClassMap m u))
       map_one' := by rw [map_one]; exact ψ.map_zero_eq_one
       map_mul' := fun u v => by
         rw [map_mul]
         exact ψ.map_add_eq_mul _ _ } :
       (ZMod m)ˣ →* ℂ).toHomUnits

theorem squareClassDirichletCharacter_apply_coe {m : ℕ}
    (ψ : ProjectionChar (UnitSquareClass m)) (u : (ZMod m)ˣ) :
    squareClassDirichletCharacter ψ (u : ZMod m) = ψ (Additive.ofMul (unitSquareClassMap m u)) := by
  rw [squareClassDirichletCharacter, MulChar.ofUnitHom_coe]
  rfl

theorem squareClassDirichletCharacter_isQuadratic {m : ℕ}
    (ψ : ProjectionChar (UnitSquareClass m)) :
    (squareClassDirichletCharacter ψ).IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one]
  ext u
  rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, squareClassDirichletCharacter_apply_coe]
  rw [← ψ.map_nsmul_eq_pow]
  change ψ (Additive.ofMul (unitSquareClassMap m u ^ 2)) = 1
  rw [unitSquareClass_sq]
  exact ψ.map_zero_eq_one

end

end AbcLFunctions.DirichletSide

#print axioms AbcLFunctions.DirichletSide.natUnitSquareClass_eq_exists
#print axioms AbcLFunctions.DirichletSide.squareClassDirichletCharacter_isQuadratic
