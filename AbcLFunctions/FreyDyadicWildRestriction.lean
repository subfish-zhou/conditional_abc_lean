import AbcLFunctions.FreyDyadicWildTate
import AbcLFunctions.FreyDyadicWildGroup

namespace AbcLFunctions
open Classical
noncomputable section

private abbrev K := PadicAlgCl 2
variable (L : IntermediateField ℚ_[2] K) [Normal ℚ_[2] L]
private abbrev O := (Valuation.comap L.val.toRingHom (PadicAlgCl.valued 2).v).valuationSubring
private abbrev m := IsLocalRing.maximalIdeal (O L)

omit [Normal ℚ_[2] L] in
private theorem small_iff (x : O L) : x ∈ m L ↔ ‖x.val‖ < 1 :=
  Valuation.mem_maximalIdeal_iff _ _

omit [Normal ℚ_[2] L] in
private theorem residue_eq_iff (x y : O L) :
    IsLocalRing.residue (O L) x = IsLocalRing.residue (O L) y ↔ ‖x.val-y.val‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, small_iff]
  rfl

omit [Normal ℚ_[2] L] in
private theorem two_small : (2 : O L) ∈ m L := by
  apply (small_iff L _).mpr
  change ‖(2:K)‖ < 1
  rw [← map_ofNat (algebraMap ℚ_[2] K),norm_algebraMap', show ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ from Padic.norm_p]
  norm_num

omit [Normal ℚ_[2] L] in
private theorem residue_square (x : O L) : ∃ y : O L, x-y^2 ∈ m L := by
  let A := O L
  let R := IsLocalRing.residue A
  by_cases hx : x ∈ m L
  · exact ⟨0,by simpa using hx⟩
  have hunit : ‖x.val.val‖ = 1 := le_antisymm x.property (le_of_not_gt (mt (small_iff L x).mpr hx))
  obtain ⟨q,z,hq,hodd,hz,hclose⟩ := padicAlgCl_exists_tame_root_near 2 x.val.val hunit
  have hz1 : ‖z‖ = 1 := padic_norm_root_of_unity 2 hq hz
  let X : padicAlgClIntegers 2 := ⟨x.val.val,x.property⟩
  let Z : padicAlgClIntegers 2 := ⟨z,hz1.le⟩
  let S := IsLocalRing.residue (padicAlgClIntegers 2)
  have hXZ : S X = S Z := by
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    exact hclose
  have hZ : Z^q = 1 := Subtype.ext hz
  have hpow : S (X^q) = S 1 := by rw [map_pow,hXZ,←map_pow,hZ]
  have hx1 : R (x^q) = R 1 := by
    apply (residue_eq_iff L _ _).mpr
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff] at hpow
    exact hpow
  obtain ⟨d,hd⟩ := (Nat.not_even_iff_odd.mp (fun he => hodd (even_iff_two_dvd.mp he)))
  refine ⟨x^(d+1),?_⟩
  apply (IsLocalRing.residue_eq_zero_iff _).mp
  rw [map_sub,sub_eq_zero,map_pow,map_pow,←pow_mul,show (d+1)*2=q+1 by omega,pow_succ]
  have hRx : (R x)^q=1 := by simpa only [map_pow,map_one] using hx1
  rw [hRx,one_mul]

omit [Normal ℚ_[2] L] in
private theorem moves_small (g : K ≃ₐ[ℚ_[2]] K) (hg : g ∈ dyadicGradedInertia)
    (v : O L →+* O L) (hv : ∀ x : O L, (v x).val.val = g x.val.val)
    (x : O L) (hx : x ∈ m L) : v x-x ∈ (m L)^2 := by
  by_cases hx₀ : x = 0
  · simp [hx₀]
  have hn : x.val.val ≠ 0 := fun he => hx₀ (Subtype.ext (Subtype.ext he))
  have hd := hg x.val.val hn
  have hn' : x.val ≠ 0 := fun he => hx₀ (Subtype.ext he)
  let y : L := ((v x).val-x.val)/x.val
  have hy : ‖y‖ < 1 := by
    change ‖((v x).val.val-x.val.val)/x.val.val‖ < 1
    rw [norm_div,div_lt_one (norm_pos_iff.mpr hn),hv]
    exact hd
  let Y : O L := ⟨y,hy.le⟩
  have hY : Y ∈ m L := (small_iff L _).mpr hy
  have he : Y*x = v x-x := Subtype.ext (div_mul_cancel₀ _ hn')
  rw [←he,pow_two]
  exact Ideal.mul_mem_mul hY hx

/-- An absolute automorphism fixing the valuation grades restricts to the first
lower ramification group. The proof uses that every residue class has a square
root and that the residue characteristic is two. -/
theorem dyadicGradedInertia_restrict_mem_lower_one (g : K ≃ₐ[ℚ_[2]] K)
    (hg : g ∈ dyadicGradedInertia) : g.restrictNormal L ∈ dyadicLowerRamification L 1 := by
  let v : O L →+* O L := {
    toFun := fun x => ⟨g.restrictNormal L x.val, by
      change ‖((g.restrictNormal L) x.val).val‖ ≤ 1
      have he : ((g.restrictNormal L) x.val).val = g x.val.val := g.restrictNormal_commutes L x.val
      rw [he]
      exact (show ‖g x.val.val‖ = ‖x.val.val‖ from (spectralNorm_eq_of_equiv g _).symm).trans_le x.property⟩
    map_one' := Subtype.ext (map_one _)
    map_zero' := Subtype.ext (map_zero _)
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
  have hv (x : O L) : (v x).val.val = g x.val.val := g.restrictNormal_commutes L x.val
  have h1 (y : O L) : v y-y ∈ m L := by
    by_cases hy : y = 0
    · simp [hy]
    have hn : y.val.val ≠ 0 := fun he => hy (Subtype.ext (Subtype.ext he))
    apply (small_iff L _).mpr
    change ‖(v y).val.val-y.val.val‖ < 1
    rw [hv]
    exact (hg y.val.val hn).trans_le y.property
  intro x
  obtain ⟨y,hy⟩ := residue_square L x
  have hr := moves_small L g hg v hv (x-y^2) hy
  have hp : v y+y ∈ m L := by
    have h := (m L).add_mem (h1 y) ((m L).mul_mem_right y (two_small L))
    convert h using 1
    ring
  have hs : (v y)^2-y^2 ∈ (m L)^2 := by
    rw [sq_sub_sq,pow_two]
    exact Ideal.mul_mem_mul hp (h1 y)
  have h := ((m L)^2).add_mem hr hs
  refine ⟨v x-x,?_,rfl⟩
  rw [map_sub,map_pow] at h
  convert h using 1
  ring

/-- Actual wild inertia over Q₂ restricts to G₁ on every normal intermediate field. -/
theorem dyadicWild_restrict_mem_lower_one (g : K ≃ₐ[ℚ_[2]] K)
    (hg : g ∈ padicWildInertia 2) : g.restrictNormal L ∈ dyadicLowerRamification L 1 :=
  dyadicGradedInertia_restrict_mem_lower_one L g (padicWildInertia_le_dyadicGradedInertia hg)

/-- Restriction of absolute wild inertia as a homomorphism into the actual
first ramification group of the finite field of definition of E[3]. -/
def freyDyadicWildToFirstGroup (t : AbcTriple) :
    padicWildInertia 2 →* dyadicLowerRamification (freyDyadicThreePowerField t ℚ_[2] 1) 1 :=
  (((AlgEquiv.restrictNormalHom (freyDyadicThreePowerField t ℚ_[2] 1)).comp
      (padicWildInertia 2).subtype)).codRestrict _ (fun g => dyadicWild_restrict_mem_lower_one _ g.val g.property)

/-- The restriction kernel acts trivially on all three-power torsion. -/
theorem freyDyadicWildToFirstGroup_ker_fixes_torsion (t : AbcTriple) (g : padicWildInertia 2)
    (hg : g ∈ (freyDyadicWildToFirstGroup t).ker) (n : ℕ) (P : freyGeometricPoints t 2)
    (hP : (3^n:ℕ) • P = 0) : WeierstrassCurve.Affine.Point.map g.val.toAlgHom P = P := by
  let M := freyDyadicThreePowerField t ℚ_[2] 1
  have hres : g.val.restrictNormal M = 1 := congrArg Subtype.val hg
  apply freyDyadicThreePower_absolute_wild_kernel t g.val g.property _ n P hP
  exact (IntermediateField.mem_fixingSubgroup_iff M g.val).mpr
    ((AlgEquiv.restrictNormal_eq_one_iff M g.val).mp hres)

section Image
variable (t : AbcTriple)
private abbrev B := freyDyadicThreePowerField t ℚ_[2] 1
private abbrev W := (freyDyadicWildRestriction t).range
private abbrev layer := dyadicLowerRamification (B t)

theorem freyDyadicWildImage_le_first : W t ≤ layer t 1 := by
  rintro _ ⟨g,rfl⟩
  exact dyadicWild_restrict_mem_lower_one _ g.val g.property

/-- Lower-numbered finite sum on the image of absolute wild inertia. A layer acts
via its intersection with that image. The weight uses the finite Galois extension. -/
def freyDyadicImageSwanTerm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ρ : Representation F (W t) V) (j : ℕ) : ℝ :=
  (Nat.card (layer t (j+1)) : ℝ) / Nat.card (layer t 0) *
    inertiaDefect ρ ((layer t (j+1)).comap (W t).subtype)

/-- The finite-filtration estimate applies to the actual image without assuming
that the restriction map onto G₁ is surjective. -/
theorem freyDyadicImageSwanSum_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ρ : Representation F (W t) V) :
    ∑' j : ℕ, freyDyadicImageSwanTerm t ρ j ≤ 286 * (Module.finrank F V : ℝ) := by
  have hzero (j : ℕ) (hj : 286 ≤ j) : freyDyadicImageSwanTerm t ρ j = 0 := by
    let J := (layer t (j+1)).comap (W t).subtype
    have trivial (a : J) : a.val = 1 := by
      apply Subtype.ext
      have h : a.val.val ∈ layer t (j+1) := a.property
      rwa [show layer t (j+1) = ⊥ from freyDyadicThreeDivision_lower_eq_bot t _ (by omega)] at h
    have top : Representation.invariants (ρ.comp J.subtype) = ⊤ := by
      apply top_unique
      intro v _
      apply (Representation.mem_invariants _ _).mpr
      intro a
      change ρ a.val v = v
      rw [trivial,map_one]
      rfl
    have hz : inertiaDefect ρ J = 0 := by rw [inertiaDefect,top,finrank_top,Nat.sub_self]
    change _ * (inertiaDefect ρ J : ℝ) = 0
    simp [hz]
  rw [tsum_eq_sum (s := Finset.range 286) (fun i hi => hzero i (by simpa using hi))]
  have hterm (j : ℕ) : freyDyadicImageSwanTerm t ρ j ≤ Module.finrank F V := by
    have inc : layer t (j+1) ≤ layer t 0 := dyadicLowerRamification_antitone _ (Nat.zero_le _)
    have hc := Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective inc)
    have hden : (0:ℝ) < Nat.card (layer t 0) := by exact_mod_cast Nat.card_pos
    have hrat : (Nat.card (layer t (j+1)) : ℝ) / Nat.card (layer t 0) ≤ 1 :=
      (div_le_one hden).mpr (by exact_mod_cast hc)
    apply (mul_le_of_le_one_left (by positivity) hrat).trans
    exact_mod_cast (Nat.sub_le (Module.finrank F V) _)
  calc
    _ ≤ ∑ _j ∈ Finset.range 286, (Module.finrank F V : ℝ) := Finset.sum_le_sum (fun j _ => hterm j)
    _ = _ := by simp
end Image

end
end AbcLFunctions
