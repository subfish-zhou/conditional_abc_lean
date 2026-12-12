import AbcLFunctions.FreyWildInertia

namespace AbcLFunctions
open Polynomial IntermediateField
noncomputable section
variable (p : ℕ) [Fact p.Prime]

/-- Inertia in an intermediate field fixes every root of unity of order prime to p. -/
theorem intermediate_inertia_fixes_root
    (L : IntermediateField ℚ_[p] (PadicAlgCl p))
    (σ : (padicIntermediateIntegers p L).decompositionSubgroup ℚ_[p])
    (hσ : σ ∈ (padicIntermediateIntegers p L).inertiaSubgroup ℚ_[p])
    {m : ℕ} (hm : 0 < m) (hp : ¬p ∣ m) (z : L) (hz : z^m = 1) :
    (σ.val z) = z := by
  let A := padicIntermediateIntegers p L
  have hz' : z.val^m = 1 := by exact_mod_cast congrArg Subtype.val hz
  let a : A := ⟨z,show ‖z.val‖₊ ≤ 1 from (padic_norm_root_of_unity p hm hz').le⟩
  have hr := (ValuationSubring.mem_inertiaSubgroup_iff _ _).mp hσ a
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff] at hr
  by_contra hn
  have hs' : (σ.val z).val^m = 1 := by
    have h : (σ.val z)^m = 1 := by rw [←map_pow,hz,map_one]
    exact_mod_cast congrArg Subtype.val h
  have hnorm := padic_tame_roots_separated p hm hp hs' hz' (fun h => hn (Subtype.ext h))
  have hu : IsUnit (σ • a-a : A) := by
    apply isUnit_iff_exists_inv.mpr
    let b : A := ⟨(σ.val z-z)⁻¹, by
      change ‖((σ.val z).val-z.val)⁻¹‖₊ ≤ 1
      exact_mod_cast (show ‖((σ.val z).val-z.val)⁻¹‖ ≤ 1 by rw [norm_inv,hnorm,inv_one])⟩
    refine ⟨b,Subtype.ext ?_⟩
    change (σ.val z-z)*(σ.val z-z)⁻¹ = 1
    exact mul_inv_cancel₀ (sub_ne_zero.mpr hn)
  exact ((IsLocalRing.mem_maximalIdeal _).mp hr) hu

/-- Every wild inertia element fixes all roots of unity of order prime to p.
The finite splitting field of X^m−1 has trivial inertia because distinct
roots remain distinct after reduction. -/
theorem padicWildInertia_fixes_tame_roots
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (hg : g ∈ padicWildInertia p)
    {m : ℕ} (hm : 0 < m) (hp : ¬p ∣ m) {ζ : PadicAlgCl p} (hζ : ζ^m = 1) : g ζ = ζ := by
  let f : ℚ_[p][X] := X^m-C 1
  let S := f.rootSet (PadicAlgCl p)
  let L := IntermediateField.adjoin ℚ_[p] S
  have root_iff (z : PadicAlgCl p) : z ∈ S ↔ z^m = 1 := by
    rw [show S = f.rootSet (PadicAlgCl p) from rfl,
      (monic_X_pow_sub_C (1 : ℚ_[p]) hm.ne').mem_rootSet]
    simp [sub_eq_zero]
  have : IsSplittingField ℚ_[p] L f := IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ_[p] L := IsSplittingField.finiteDimensional L f
  have : Normal ℚ_[p] L := Normal.of_isSplittingField (p := f)
  have : IsGalois ℚ_[p] L := ⟨⟩
  let I := (padicIntermediateIntegers p L).inertiaSubgroup ℚ_[p]
  have h1 (σ : I) : σ = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply AlgEquiv.coe_toAlgHom_injective
    apply IntermediateField.adjoin_algHom_ext
    intro z hz
    apply intermediate_inertia_fixes_root p L σ.val σ.property hm hp
    exact Subtype.ext ((root_iff z).mp hz)
  have : Subsingleton I := ⟨fun g h => (h1 g).trans (h1 h).symm⟩
  have ht : ¬p ∣ Nat.card I := by rw [Nat.card_unique]; exact (Fact.out : p.Prime).not_dvd_one
  simp only [padicWildInertia,Subgroup.mem_iInf] at hg
  exact (L.mem_fixingSubgroup_iff g).mp (hg L inferInstance inferInstance ht) _ (subset_adjoin _ _ ((root_iff _).mpr hζ))

/-- Wild inertia, defined by finite tame extensions, lies in the actual
absolute inertia subgroup acting trivially on the residue field. -/
theorem padicWildInertia_mem_inertia
    (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (hg : g ∈ padicWildInertia p) :
    padicDecompositionElement p g ∈ (padicAlgClIntegers p).inertiaSubgroup ℚ_[p] :=
  padic_inertia_of_fixes_tame_roots p g (fun _ _ hm hp hζ => padicWildInertia_fixes_tame_roots p g hg hm hp hζ)

end
end AbcLFunctions
