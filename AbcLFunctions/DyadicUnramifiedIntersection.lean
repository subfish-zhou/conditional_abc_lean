import AbcLFunctions.FreyDyadicWildGroup
import AbcLFunctions.PadicCyclotomicGap

namespace AbcLFunctions
noncomputable section

private abbrev K := PadicAlgCl 2
private abbrev U := padicTameRootsField 2

private theorem norm_two : ‖(2 : K)‖ = 1/2 := by
  rw [← map_ofNat (algebraMap ℚ_[2] K), norm_algebraMap',
    show ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ from Padic.norm_p]
  norm_num

private theorem stable (g : K ≃ₐ[ℚ_[2]] K) (x : K) (hx : x ∈ U) : g x ∈ U := by
  have h : U ≤ U.comap g.toAlgHom := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro z ⟨m,hm,ho,hz⟩
    exact IntermediateField.subset_adjoin _ _ ⟨m,hm,ho,show (g z)^m=1 by rw [←map_pow,hz,map_one]⟩
  exact h hx

private theorem square_lift (J : IntermediateField ℚ_[2] K) {x : K}
    (hx : x ∈ J) (hi : ‖x‖ ≤ 1) :
    ∃ y ∈ J, ‖y‖ ≤ 1 ∧ ‖x-y^2‖ < 1 := by
  rcases hi.lt_or_eq with hs | hu
  · exact ⟨0,J.zero_mem, by simp, by simpa using hs⟩
  obtain ⟨m,ζ,hm,ho,hζ,hclose⟩ := padicAlgCl_exists_tame_root_near 2 x hu
  let A := padicAlgClIntegers 2
  let r := IsLocalRing.residue A
  let X : A := ⟨x,hu.le⟩
  let Z : A := ⟨ζ,(padic_norm_root_of_unity 2 hm hζ).le⟩
  have he : r X = r Z := by
    rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    exact hclose
  have hpow : (r X)^m = 1 := by
    rw [he,←map_pow,show Z^m=1 from Subtype.ext hζ,map_one]
  obtain ⟨d,hd⟩ := Nat.not_even_iff_odd.mp (fun he => ho (even_iff_two_dvd.mp he))
  refine ⟨x^(d+1),pow_mem hx _,by simp [norm_pow,hu],?_⟩
  have hh : r (X-(X^(d+1))^2) = 0 := by
    rw [map_sub,map_pow,map_pow,←pow_mul,show (d+1)*2=m+1 by omega,pow_succ,hpow,one_mul,sub_self]
  rw [IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff] at hh
  exact hh

/-- Residue inertia on a normal dyadic subfield fixes its intersection with the
field of all odd-order roots of unity. -/
theorem dyadicInertia_fixes_unramifiedIntersection (L : IntermediateField ℚ_[2] K)
    [Normal ℚ_[2] L] (g : L ≃ₐ[ℚ_[2]] L) (hg : g ∈ dyadicLowerRamification L 0)
    (x : L) (hx : x.val ∈ padicTameRootsField 2) : g x = x := by
  let h := g.liftNormal K
  let J := L ⊓ U
  have comm (a : L) : h a.val = (g a).val := g.liftNormal_commutes _ a
  have base (a : K) (ha : a ∈ J) (h₁ : ‖a‖ ≤ 1) : ‖h a-a‖ ≤ 1/2 := by
    let b : L := ⟨a,ha.1⟩
    obtain ⟨z,hz,he⟩ := hg ⟨b,h₁⟩
    rw [pow_one, Valuation.mem_maximalIdeal_iff] at hz
    have hsmall : ‖h a-a‖ < 1 := by
      rw [show h a-a = z.val.val by rw [he]; exact congrArg (· - a) (comm b)]
      exact hz
    exact (padic_tame_roots_field_norm_gap 2 (U.sub_mem (stable h a ha.2) ha.2) hsmall).trans_eq (by norm_num)
  have bound (n : ℕ) (a : K) (ha : a ∈ J) (hi : ‖a‖ ≤ 1) :
      ‖h a-a‖ ≤ (1/2:ℝ)^n := by
    induction n generalizing a with
    | zero => simpa using (base a ha hi).trans (by norm_num : (1/2:ℝ) ≤ 1)
    | succ n ih =>
      obtain ⟨y,hy,hyi,hs⟩ := square_lift J ha hi
      let z := (a-y^2)/2
      have hz : z ∈ J := J.div_mem (J.sub_mem ha (pow_mem hy _)) (by exact_mod_cast J.natCast_mem 2)
      have hzi : ‖z‖ ≤ 1 := by
        rw [show ‖z‖ = ‖a-y^2‖ / ‖(2:K)‖ from norm_div ..,norm_two]
        exact (div_le_one (by norm_num)).mpr
          ((padic_tame_roots_field_norm_gap 2 (U.sub_mem ha.2 (pow_mem hy.2 _)) hs).trans_eq (by norm_num))
      have hh : ‖h y+y‖ ≤ 1/2 := by
        rw [show h y+y = (h y-y)+2*y by ring]
        exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (base y hy hyi)
          (by rw [norm_mul,norm_two]; linarith))
      have he : a = y^2+2*z := by dsimp [z]; ring
      conv_lhs => rw [he,map_add,map_pow,map_mul,map_ofNat]
      rw [show (h y)^2+2*h z-(y^2+2*z) = (h y-y)*(h y+y)+2*(h z-z) by ring,pow_succ]
      apply (IsUltrametricDist.norm_add_le_max ..).trans
      apply max_le
      · rw [norm_mul]
        exact mul_le_mul (ih y hy hyi) hh (norm_nonneg _) (by positivity)
      · rw [norm_mul,norm_two,mul_comm]
        exact mul_le_mul_of_nonneg_right (ih z hz hzi) (by norm_num)
  have fixed (a : K) (ha : a ∈ J) (hi : ‖a‖ ≤ 1) : h a = a := by
    have hc := le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
      (fun n => bound n a ha hi)
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))
  apply Subtype.ext
  rw [←comm]
  have hxJ : x.val ∈ J := ⟨x.property,hx⟩
  by_cases hi : ‖x.val‖ ≤ 1
  · exact fixed _ hxJ hi
  · have h' := fixed _ (J.inv_mem hxJ) (show ‖x.val⁻¹‖ ≤ 1 by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_not_ge hi))
    simpa only [map_inv₀,inv_inj] using h'

/-- A finite residue-inertia element lifts to an absolute automorphism fixing
all odd-order roots of unity. -/
theorem dyadicInertia_exists_lift_fixing_tameRoots (L : IntermediateField ℚ_[2] K)
    [Normal ℚ_[2] L] [FiniteDimensional ℚ_[2] L]
    (g : L ≃ₐ[ℚ_[2]] L) (hg : g ∈ dyadicLowerRamification L 0) :
    ∃ h ∈ (padicTameRootsField 2).fixingSubgroup, h.restrictNormal L = g := by
  let H := U.fixingSubgroup.map (AlgEquiv.restrictNormalHom L)
  have inter : U ⊓ L = IntermediateField.lift (IntermediateField.fixedField H) := by
    simpa only [InfiniteGalois.fixedField_fixingSubgroup] using
      InfiniteGalois.restrict_fixedField U.fixingSubgroup L
  suffices g ∈ H from this
  rw [← IntermediateField.fixingSubgroup_fixedField H]
  apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
  intro x hx
  have hmem := (IntermediateField.mem_lift x).mpr hx
  rw [←inter] at hmem
  exact dyadicInertia_fixes_unramifiedIntersection L g hg x hmem.1

/-- Absolute residue inertia maps onto the zeroth lower group of every
finite Galois dyadic extension. -/
theorem dyadicInertia_exists_absolute_lift (L : IntermediateField ℚ_[2] K)
    [Normal ℚ_[2] L] [FiniteDimensional ℚ_[2] L]
    (g : L ≃ₐ[ℚ_[2]] L) (hg : g ∈ dyadicLowerRamification L 0) :
    ∃ h : K ≃ₐ[ℚ_[2]] K, padicDecompositionElement 2 h ∈
      (padicAlgClIntegers 2).inertiaSubgroup ℚ_[2] ∧ h.restrictNormal L = g := by
  obtain ⟨h,hu,he⟩ := dyadicInertia_exists_lift_fixing_tameRoots L g hg
  refine ⟨h,padic_inertia_of_fixes_tame_roots 2 h ?_,he⟩
  intro m ζ hm ho hz
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hu ζ
    (IntermediateField.subset_adjoin _ _ ⟨m,hm,ho,hz⟩)

end
end AbcLFunctions
