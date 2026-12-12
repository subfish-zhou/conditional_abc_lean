import AbcLFunctions.FreyDyadicWildRestriction
import AbcLFunctions.DyadicUnramifiedIntersection
import Mathlib.FieldTheory.Galois.Profinite

namespace AbcLFunctions
open Classical IntermediateField
noncomputable section

private abbrev K := PadicAlgCl 2
private abbrev G := K ≃ₐ[ℚ_[2]] K

private abbrev Radical := {z : K // ∃ (m : ℕ), 0 < m ∧ Odd m ∧
  ∃ a : ℚ_[2], a ≠ 0 ∧ z^m = algebraMap ℚ_[2] K a}

/-- An automorphism fixing the odd roots of unity moves a radical of odd
degree m by a factor fixed by the automorphism. Its m-th power fixes the radical. -/
private theorem power_fixes_radical (g : G) (hg : g ∈ (padicTameRootsField 2).fixingSubgroup)
    {z : K} {m : ℕ} (hm : 0 < m) (ho : Odd m) {a : ℚ_[2]} (ha : a ≠ 0)
    (hz : z^m = algebraMap ℚ_[2] K a) : (g^m) z = z := by
  have hx : z ≠ 0 := fun h => ((map_ne_zero (algebraMap ℚ_[2] K)).mpr ha)
    (by simpa [h,zero_pow hm.ne'] using hz.symm)
  let u := g z / z
  have hu : u^m = 1 := by
    dsimp [u]
    rw [div_pow,←map_pow,hz,AlgEquiv.commutes,div_self ((map_ne_zero _).mpr ha)]
  have hgu : g u = u := (mem_fixingSubgroup_iff _ _).mp hg u
    (subset_adjoin _ _ ⟨m,hm,ho.not_two_dvd_nat,hu⟩)
  have hz' : g z = u*z := (div_mul_cancel₀ _ hx).symm
  have iter (i : ℕ) : (g^i) z = u^i*z := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_mul,map_pow,hgu,hz',pow_succ]
      ring
  rw [iter,hu,one_mul]

private theorem iterate_fixes {g : G} {z : K} (h : g z = z) (k : ℕ) : (g^k) z = z := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ,AlgEquiv.mul_apply,h,ih]

/-- A finite two-power-order restriction of an automorphism fixing the odd
roots of unity can be lifted to one fixing every odd radical simultaneously. -/
theorem dyadic_wild_lift_of_cyclotomic_lift (L : IntermediateField ℚ_[2] K)
    [FiniteDimensional ℚ_[2] L] [Normal ℚ_[2] L] (s : L ≃ₐ[ℚ_[2]] L)
    {k : ℕ} (hs : s^(2^k : ℕ) = 1) (g : G)
    (hg : g ∈ (padicTameRootsField 2).fixingSubgroup) (hgs : g.restrictNormal L = s) :
    ∃ h ∈ padicWildInertia 2, h.restrictNormal L = s := by
  let d (z : Radical) := z.property.choose
  have hd (z : Radical) : 0 < d z ∧ Odd (d z) ∧
      ∃ a : ℚ_[2], a ≠ 0 ∧ z.val^(d z) = algebraMap ℚ_[2] K a := z.property.choose_spec
  let f : G →* (L ≃ₐ[ℚ_[2]] L) := AlgEquiv.restrictNormalHom L
  let S (z : Radical) : Set G := {h | f h = s} ∩
    ((ℚ_[2]⟮z.val⟯).fixingSubgroup : Set G)
  have closed (z : Radical) : IsClosed (S z) :=
    (isClosed_eq (InfiniteGalois.restrictNormalHom_continuous L) continuous_const).inter
      (InfiniteGalois.fixingSubgroup_isClosed _)
  have fip (A : Finset Radical) : (⋂ z ∈ A, S z).Nonempty := by
    let m := ∏ z ∈ A, d z
    have hm : Odd m := by
      change Odd (∏ z ∈ A, d z)
      induction A using Finset.induction_on with
      | empty => simp
      | insert z A hz ih => rw [Finset.prod_insert hz]; exact (hd z).2.1.mul ih
    let n := Nat.chineseRemainder ((Nat.coprime_two_left.mpr hm).pow_left k) 1 0
    refine ⟨g^n.val, Set.mem_iInter₂.mpr (fun z hz => ⟨?_,?_⟩)⟩
    · change f (g^n.val) = s
      rw [map_pow,show f g = s from hgs, pow_eq_pow_of_modEq n.property.1 hs, pow_one]
    · apply (mem_fixingSubgroup_iff _ _).mpr
      change ∀ x ∈ ℚ_[2]⟮z.val⟯, (g^n.val) • x = x
      apply (forall_mem_adjoin_smul_eq_self_iff ℚ_[2] (g^n.val)).mpr
      intro x hx
      obtain rfl : x = z.val := hx
      obtain ⟨a,ha,haz⟩ := (hd z).2.2
      have hfix := power_fixes_radical g hg (hd z).1 (hd z).2.1 ha haz
      obtain ⟨b,hb⟩ := (Finset.dvd_prod_of_mem d hz).trans (Nat.modEq_zero_iff_dvd.mp n.property.2)
      change (g^n.val) z.val = z.val
      rw [hb,pow_mul]
      exact iterate_fixes hfix b
  obtain ⟨h,hh⟩ := CompactSpace.iInter_nonempty closed fip
  have allz := Set.mem_iInter.mp hh
  refine ⟨h,?_,(allz ⟨1,1,by decide,by decide,1,one_ne_zero,by simp⟩).1⟩
  rw [←dyadicOddRadicalField_fixingSubgroup]
  apply (mem_fixingSubgroup_iff _ _).mpr
  change ∀ x ∈ IntermediateField.adjoin ℚ_[2] _, h • x = x
  apply (forall_mem_adjoin_smul_eq_self_iff ℚ_[2] h).mpr
  intro z hz
  exact (mem_fixingSubgroup_iff _ _).mp (allz ⟨z,hz⟩).2 z (mem_adjoin_simple_self _ _)

/-- Wild inertia maps onto the first lower group of every finite Galois
extension in the chosen dyadic algebraic closure. -/
theorem dyadicWild_image_eq_first (L : IntermediateField ℚ_[2] K)
    [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L] :
    (padicWildInertia 2).map (AlgEquiv.restrictNormalHom L) = dyadicLowerRamification L 1 := by
  apply le_antisymm
  · rintro _ ⟨g,hg,rfl⟩
    exact dyadicWild_restrict_mem_lower_one L g hg
  · intro s hs
    obtain ⟨g,hg,hgs⟩ := dyadicInertia_exists_lift_fixing_tameRoots L s
      (dyadicLowerRamification_antitone L (by decide : 0 ≤ 1) hs)
    obtain ⟨k,hk⟩ := isPGroup_iff_pow_pow_eq_one.mp (dyadicFirstRamification_isTwoGroup L)
      (⟨s,hs⟩ : dyadicLowerRamification L 1)
    exact dyadic_wild_lift_of_cyclotomic_lift L s (congrArg Subtype.val hk) g hg hgs

theorem freyDyadicWildImage_eq_first (t : AbcTriple) :
    (freyDyadicWildRestriction t).range =
      dyadicLowerRamification (freyDyadicThreePowerField t ℚ_[2] 1) 1 := by
  rw [←dyadicWild_image_eq_first]
  ext s
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.val,g.property,rfl⟩
  · rintro ⟨g,hg,rfl⟩
    exact ⟨⟨g,hg⟩,rfl⟩

end
end AbcLFunctions
