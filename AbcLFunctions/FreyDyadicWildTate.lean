import AbcLFunctions.FreyDyadicWildAction
import AbcLFunctions.PrimeAdicTate

namespace AbcLFunctions
open Classical WeierstrassCurve.Affine
open scoped TensorProduct Pointwise
noncomputable section

variable (t : AbcTriple)
private abbrev K := PadicAlgCl 2
private abbrev L := freyDyadicThreePowerField t ℚ_[2] 1
private abbrev T := primeAdicTateModule 3 (freyGeometricPoints t 2)

/-- Restriction of absolute wild inertia to the actual three-division field. -/
def freyDyadicWildRestriction :
    padicWildInertia 2 →* (L t ≃ₐ[ℚ_[2]] L t) :=
  (AlgEquiv.restrictNormalHom (L t)).comp (padicWildInertia 2).subtype

/-- The integral Tate action of absolute wild inertia, with no finite-level
choices. It acts on each coordinate of the inverse limit. -/
def freyDyadicWildTateAction : Representation ℤ_[3] (padicWildInertia 2) (T t) where
  toFun g := primeAdicTateLinearMap (Point.map g.val.toAlgHom)
  map_one' := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext j
    change Point.map (1 : K ≃ₐ[ℚ_[2]] K).toAlgHom (s.val j) = s.val j
    cases s.val j <;> rfl
  map_mul' g h := by
    apply LinearMap.ext
    intro s
    apply Subtype.ext
    funext j
    change Point.map (g.val*h.val).toAlgHom (s.val j) =
      Point.map g.val.toAlgHom (Point.map h.val.toAlgHom (s.val j))
    cases s.val j <;> rfl

private theorem kernel_le : (freyDyadicWildRestriction t).ker ≤ (freyDyadicWildTateAction t).ker := by
  intro g hg
  have h : g.val ∈ (L t).fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker]
    exact hg
  apply LinearMap.ext
  intro s
  apply Subtype.ext
  funext j
  exact freyDyadicThreePower_absolute_wild_kernel t g.val g.property h j (s.val j)
    (primeAdicTateModule_killed s j)

/-- Wild inertia acts on T₃ through its finite image on E[3]. -/
def freyDyadicFiniteWildTate : Representation ℤ_[3] (freyDyadicWildRestriction t).range (T t) :=
  (QuotientGroup.lift _ (freyDyadicWildTateAction t) (kernel_le t)).comp
    (QuotientGroup.quotientKerEquivRange (freyDyadicWildRestriction t)).symm.toMonoidHom

theorem freyDyadicFiniteWildTate_spec (g : padicWildInertia 2) :
    freyDyadicFiniteWildTate t ((freyDyadicWildRestriction t).rangeRestrict g) =
      freyDyadicWildTateAction t g := by
  let f := freyDyadicWildRestriction t
  have h : (QuotientGroup.quotientKerEquivRange f).symm (f.rangeRestrict g) = QuotientGroup.mk g :=
    (QuotientGroup.quotientKerEquivRange f).toEquiv.symm_apply_eq.mpr rfl
  exact congrArg (QuotientGroup.lift _ (freyDyadicWildTateAction t) (kernel_le t)) h

/-- The rational Tate representation of the finite wild image on E[3]. -/
def freyDyadicFiniteWildRationalTate : Representation ℚ_[3] (freyDyadicWildRestriction t).range
    (ℚ_[3] ⊗[ℤ_[3]] T t) :=
  (Module.End.baseChangeHom ℤ_[3] ℚ_[3] (T t)).toMonoidHom.comp (freyDyadicFiniteWildTate t)

theorem freyDyadicFiniteWildRationalTate_spec (g : padicWildInertia 2) :
    freyDyadicFiniteWildRationalTate t ((freyDyadicWildRestriction t).rangeRestrict g) =
      (freyDyadicWildTateAction t g).baseChange ℚ_[3] := by
  change (freyDyadicFiniteWildTate t _).baseChange ℚ_[3] = _
  rw [freyDyadicFiniteWildTate_spec]

section Symmetric
variable {F H V : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]

/-- The degree-two homogeneous component of the symmetric algebra. -/
abbrev quadraticTensors (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :=
  ((LinearMap.range (SymmetricAlgebra.ι F V))^2 : Submodule F (SymmetricAlgebra F V))

private def quadraticAlg (f : Module.End F V) :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι F V) ∘ₗ f)

private theorem quadratic_mem (f : Module.End F V) (v : SymmetricAlgebra F V)
    (hv : v ∈ quadraticTensors F V) : quadraticAlg f v ∈ quadraticTensors F V := by
  rw [quadraticTensors,sq] at hv ⊢
  refine Submodule.mul_induction_on hv (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · obtain ⟨x,rfl⟩ := ha
    obtain ⟨y,rfl⟩ := hb
    rw [map_mul]
    apply Submodule.mul_mem_mul
    · exact ⟨f x,by simp [quadraticAlg]⟩
    · exact ⟨f y,by simp [quadraticAlg]⟩
  · rw [map_add]
    exact Submodule.add_mem _ ha hb

/-- Functorial symmetric-square action on the actual homogeneous quadratic tensors. -/
def quadraticTensorAction (ρ : Representation F H V) : Representation F H (quadraticTensors F V) where
  toFun g := (quadraticAlg (ρ g)).toLinearMap.restrict (fun x hx => quadratic_mem _ x hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change quadraticAlg (ρ 1) x.val = x.val
    rw [map_one]
    change SymmetricAlgebra.lift ((SymmetricAlgebra.ι F V) ∘ₗ LinearMap.id) x.val = x.val
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change quadraticAlg (ρ (g*h)) x.val = ((quadraticAlg (ρ g)).comp (quadraticAlg (ρ h))) x.val
    apply DFunLike.congr_fun _ x.val
    apply SymmetricAlgebra.algHom_ext
    apply LinearMap.ext
    intro v
    simp [quadraticAlg]
end Symmetric

/-- The complete rational symmetric-square representation of wild inertia,
descended to its finite image in Gal(Q₂(E[3])/Q₂). -/
def freyDyadicFiniteWildSymmetricSquare :=
  quadraticTensorAction (freyDyadicFiniteWildRationalTate t)

theorem freyDyadicFiniteWildSymmetricSquare_spec (g : padicWildInertia 2)
    (v : quadraticTensors ℚ_[3] (ℚ_[3] ⊗[ℤ_[3]] T t)) :
    (freyDyadicFiniteWildSymmetricSquare t ((freyDyadicWildRestriction t).rangeRestrict g) v).val =
      SymmetricAlgebra.lift ((SymmetricAlgebra.ι _ _) ∘ₗ ((freyDyadicWildTateAction t g).baseChange ℚ_[3])) v.val := by
  change SymmetricAlgebra.lift ((SymmetricAlgebra.ι _ _) ∘ₗ (freyDyadicFiniteWildRationalTate t _)) v.val = _
  rw [freyDyadicFiniteWildRationalTate_spec]

end
end AbcLFunctions
