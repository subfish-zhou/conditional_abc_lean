import AbcLFunctions.DyadicRadicalLift
import AbcLFunctions.FreyDyadicImageBound

namespace AbcLFunctions
noncomputable section
open Classical
open scoped TensorProduct Pointwise

variable (t : AbcTriple)
private abbrev B := freyDyadicThreePowerField t ℚ_[2] 1
private abbrev layer := dyadicLowerRamification (B t)
private abbrev W := (freyDyadicWildRestriction t).range
private abbrev V := quadraticTensors ℚ_[3]
  (ℚ_[3] ⊗[ℤ_[3]] primeAdicTateModule 3 (freyGeometricPoints t 2))

/-- The full positive lower group acts on the rational symmetric square
through the finite wild image in the three-division field. -/
def freyDyadicLowerAction (j : ℕ) : Representation ℚ_[3] (layer t (j+1)) (V t) :=
  (freyDyadicFiniteWildSymmetricSquare t).comp (Subgroup.inclusion
    (show layer t (j+1) ≤ W t by
      rw [W, freyDyadicWildImage_eq_first]
      exact dyadicLowerRamification_antitone _ (by omega)))

private theorem layer_invariants {F G V : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] {H W : Subgroup G} (inc : H ≤ W)
    (ρ : Representation F W V) :
    Representation.invariants (ρ.comp (Subgroup.inclusion inc)) =
      Representation.invariants (ρ.comp (H.comap W.subtype).subtype) := by
  ext v
  rw [Representation.mem_invariants, Representation.mem_invariants]
  exact ⟨fun h a => h ⟨a.val.val,a.property⟩,
    fun h a => h ⟨⟨a.val,inc a.property⟩,a.property⟩⟩

theorem freyDyadicLowerSwanSum_le :
    ∑' j : ℕ, (Nat.card (layer t (j+1)) : ℝ) / Nat.card (layer t 0) *
      ((Module.finrank ℚ_[3] (V t) -
        Module.finrank ℚ_[3] (Representation.invariants (freyDyadicLowerAction t j)) : ℕ) : ℝ)
      ≤ 858 := by
  apply le_trans (b := ∑' j, freyDyadicImageSwanTerm t (freyDyadicFiniteWildSymmetricSquare t) j)
    _ (freyDyadicSymmetricSquare_imageSwanSum_le t)
  apply le_of_eq
  apply tsum_congr
  intro j
  unfold freyDyadicLowerAction
  rw [layer_invariants]
  rfl

end
end AbcLFunctions
