import AbcLFunctions.FreyDyadicRamificationDepth
import AbcLFunctions.PadicWildInertiaRoots

namespace AbcLFunctions
noncomputable section

variable (L : IntermediateField ℚ_[2] (PadicAlgCl 2)) [Normal ℚ_[2] L]
private abbrev O := (Valuation.comap L.val.toRingHom (PadicAlgCl.valued 2).v).valuationSubring
private abbrev m := IsLocalRing.maximalIdeal (O L)
private abbrev G := L ≃ₐ[ℚ_[2]] L

omit [Normal ℚ_[2] L] in
private theorem isometry_on_intermediate (g : G L) (x : L) : ‖g x‖ = ‖x‖ := by
  have he : (g.liftNormal (PadicAlgCl 2)) x.val = (g x).val := g.liftNormal_commutes _ x
  change ‖(g x).val‖ = ‖x.val‖
  rw [← he]
  exact (spectralNorm_eq_of_equiv _ _).symm

private def integralAction (g : G L) : O L →+* O L where
  toFun x := ⟨g x.val, show ‖g x.val‖ ≤ 1 from (isometry_on_intermediate L g _).trans_le x.property⟩
  map_one' := Subtype.ext (map_one g)
  map_zero' := Subtype.ext (map_zero g)
  map_mul' _ _ := Subtype.ext (map_mul g _ _)
  map_add' _ _ := Subtype.ext (map_add g _ _)

omit [Normal ℚ_[2] L] in
private theorem fixes_iff (g : G L) (n : ℕ) :
    dyadicFixesIntegerQuotient L g n ↔ ∀ x : O L, integralAction L g x-x ∈ m L ^ n := by
  constructor
  · intro h x
    obtain ⟨a,ha,he⟩ := h x
    exact (show a = integralAction L g x-x from Subtype.ext he) ▸ ha
  · intro h x
    exact ⟨_,h x,rfl⟩

/-- The first lower group acts trivially on every graded piece of the maximal-ideal filtration. -/
theorem dyadicFirstRamification_fixes_graded (g : G L) (hg : g ∈ dyadicLowerRamification L 1)
    (j : ℕ) (x : O L) (hx : x ∈ m L ^ j) :
    ∃ y : O L, y ∈ m L ^ (j+1) ∧ y.val = g x.val - x.val := by
  let f := integralAction L g
  have h2 : ∀ a : O L, f a-a ∈ m L ^ 2 := (fixes_iff L g 2).mp hg
  have hd : f x-x ∈ m L ^ (j+1) := by
    induction j generalizing x with
    | zero => exact Ideal.pow_le_pow_right (by decide : 1 ≤ 2) (h2 x)
    | succ j ih =>
      rw [pow_succ] at hx
      refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
      · have H := ih a ha
        have hf : f b ∈ m L := by
          have hb' : f b-b ∈ m L := by simpa using Ideal.pow_le_pow_right (I := m L) (by decide : 1 ≤ 2) (h2 b)
          simpa using (m L).add_mem hb' hb
        rw [map_mul,show f a * f b-a*b = (f a-a)*f b+a*(f b-b) by ring]
        apply Ideal.add_mem
        · simpa only [pow_succ _ (j+1)] using Ideal.mul_mem_mul H hf
        · simpa only [← pow_add] using Ideal.mul_mem_mul ha (h2 b)
      · simpa only [map_add,add_sub_add_comm] using (m L ^ (j+1+1)).add_mem ha hb
  exact ⟨_,hd,rfl⟩

private theorem odd_order_trivial (g : G L) {k : ℕ} (hk : Odd k) (hgk : g^k=1)
    (hg : g ∈ dyadicLowerRamification L 1) (j : ℕ) :
    dyadicFixesIntegerQuotient L g j := by
  let f := integralAction L g
  have hunit : IsUnit (k : O L) := by
    by_contra hn
    have hm := (IsLocalRing.mem_maximalIdeal _).mpr hn
    have h := (Valuation.mem_maximalIdeal_iff (v := Valuation.comap L.val.toRingHom (PadicAlgCl.valued 2).v) _).mp hm
    change ‖(k : PadicAlgCl 2)‖₊ < 1 at h
    have hu : ‖(k : ℚ_[2])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr (Nat.coprime_two_left.mpr hk)
    have hu' : ‖(k : PadicAlgCl 2)‖ = 1 := by rw [← map_natCast (algebraMap ℚ_[2] (PadicAlgCl 2)),norm_algebraMap',hu]
    exact (not_lt_of_ge hu'.ge) (show ‖(k : PadicAlgCl 2)‖ < 1 from h)
  apply (fixes_iff L g j).mpr
  intro x
  let d := f x-x
  change d ∈ m L^j
  induction j with
  | zero => simp
  | succ j ih =>
    have hdiff (i : ℕ) : integralAction L (g^i) d-d ∈ m L^(j+1) := by
      obtain ⟨y,hy,he⟩ := dyadicFirstRamification_fixes_graded L (g^i)
        ((dyadicLowerRamification L 1).pow_mem hg i) j d ih
      exact (show y = integralAction L (g^i) d-d from Subtype.ext he) ▸ hy
    have htel (i : ℕ) : ∑ u ∈ Finset.range i, integralAction L (g^u) d = integralAction L (g^i) x-x := by
      induction i with
      | zero => apply Subtype.ext; simp [integralAction]
      | succ i hi =>
        rw [Finset.sum_range_succ,hi]
        apply Subtype.ext
        change (g^i) x.val-x.val+(g^i) (g x.val-x.val) = (g^(i+1)) x.val-x.val
        rw [map_sub,pow_succ,AlgEquiv.mul_apply]
        abel
    have hsum := (m L^(j+1)).sum_mem (fun i (_ : i ∈ Finset.range k) => hdiff i)
    rw [Finset.sum_sub_distrib,htel,hgk,show integralAction L 1 x = x from rfl,sub_self,
      zero_sub,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hsum
    obtain ⟨u,hu⟩ := hunit
    simpa [←hu, ←mul_assoc] using
      ((m L^(j+1)).mul_mem_left (↑u⁻¹) ((m L^(j+1)).neg_mem hsum))

/-- First ramification in any finite Galois dyadic intermediate field is a two-group. -/
theorem dyadicFirstRamification_isTwoGroup [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L] :
    IsPGroup 2 (dyadicLowerRamification L 1) := by
  classical
  apply IsPGroup.iff_card.mpr
  rcases (Nat.card (dyadicLowerRamification L 1)).eq_two_pow_or_exists_odd_prime_and_dvd with h | ⟨q,hq,hd,ho⟩
  · exact h
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' q hd
    have he : g = 1 := by
      apply Subtype.ext
      apply dyadic_eq_one_of_fixes_all_quotients
      apply odd_order_trivial L g.val ho _ g.property
      exact congrArg Subtype.val (show g^q = 1 by rw [←hg,pow_orderOf_eq_one])
    simp [he] at hg
    exact False.elim (hq.ne_one hg.symm)

/-- In a tower of local fields, first ramification acts faithfully on the base of
an odd-degree Galois extension. The two orders are measured on the same automorphism. -/
theorem dyadicFirstRamification_eq_one_of_fixes_base
    [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L]
    (B : Type*) [Field B] [Algebra B L] [FiniteDimensional B L] [IsGalois B L]
    (hodd : Odd (Module.finrank B L)) (g : dyadicLowerRamification L 1)
    (hfix : ∀ x : B, g.val (algebraMap B L x) = algebraMap B L x) : g = 1 := by
  obtain ⟨k,hk⟩ := (isPGroup_iff_orderOf_dvd_pow.mp (dyadicFirstRamification_isTwoGroup L)) g
  let b : L ≃ₐ[B] L := AlgEquiv.ofRingEquiv (f := g.val.toRingEquiv) hfix
  let n := Module.finrank B L
  have hb : b^n = 1 := orderOf_dvd_iff_pow_eq_one.mp (by
    rw [show n = Module.finrank B L from rfl,←IsGalois.card_aut_eq_finrank]
    exact orderOf_dvd_natCard (x := b))
  have hpow : g^n = 1 := by
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    change (g.val^n) x = x
    have he (j : ℕ) : (g.val^j) x = (b^j) x := by
      induction j with
      | zero => rfl
      | succ j hj => rw [pow_succ',pow_succ' b,AlgEquiv.mul_apply,AlgEquiv.mul_apply,hj]; rfl
    rw [he,hb,AlgEquiv.one_apply]
  apply orderOf_eq_one_iff.mp
  exact Nat.eq_one_of_dvd_coprimes ((Nat.coprime_two_left.mpr hodd).pow_left k) hk
    (orderOf_dvd_iff_pow_eq_one.mpr hpow)

/-- On the actual three-division field, every element of the first lower ramification
group has order dividing sixteen. Its odd part is trivial on each graded piece. -/
theorem freyDyadicFirstRamification_pow_sixteen (t : AbcTriple)
    (g : dyadicLowerRamification (freyDyadicThreePowerField t ℚ_[2] 1) 1) : g^16 = 1 := by
  let L := freyDyadicThreePowerField t ℚ_[2] 1
  have h48 : g.val^48 = 1 := orderOf_dvd_iff_pow_eq_one.mp <|
    (orderOf_dvd_natCard (x := g.val)).trans <|
      (by rw [IsGalois.card_aut_eq_finrank]; exact freyDyadicThreeDivision_degree_dvd t)
  apply Subtype.ext
  change g.val^16 = 1
  apply freyDyadicThreeDivision_lower_287_trivial
  apply odd_order_trivial L (g.val^16) (k := 3) (by decide) _ ((dyadicLowerRamification L 1).pow_mem g.property 16)
  rwa [← pow_mul]

/-- The finite first ramification group of the actual three-division field is a two-group. -/
theorem freyDyadicFirstRamification_isTwoGroup (t : AbcTriple) :
    IsPGroup 2 (dyadicLowerRamification (freyDyadicThreePowerField t ℚ_[2] 1) 1) :=
  isPGroup_iff_pow_pow_eq_one.mpr fun g => ⟨4, freyDyadicFirstRamification_pow_sixteen t g⟩

private abbrev dyadicBaseField (t : AbcTriple) := freyDyadicThreePowerField t ℚ_[2] 1
private abbrev dyadicHigherField (t : AbcTriple) (n : ℕ) := freyDyadicThreePowerField t (dyadicBaseField t) n
private abbrev dyadicHigherFieldOverQ (t : AbcTriple) (n : ℕ) :=
  (dyadicHigherField t n).restrictScalars ℚ_[2]

/-- At every three-power division level over Q₂(E[3]), an element of the
finite first ramification group is determined by its action on Q₂(E[3]). -/
theorem freyDyadicHigherRamification_fixes_base_iff (t : AbcTriple) (n : ℕ)
    (g : (dyadicHigherFieldOverQ t n) ≃ₐ[ℚ_[2]] (dyadicHigherFieldOverQ t n)) (hg : dyadicFixesIntegerQuotient (dyadicHigherFieldOverQ t n) g 2) :
    g = 1 ↔ ∀ x : dyadicBaseField t, g (algebraMap (dyadicBaseField t) (dyadicHigherField t n) x) = algebraMap (dyadicBaseField t) (dyadicHigherField t n) x := by
  have hM : dyadicHigherFieldOverQ t n = dyadicBaseField t ⊔ freyDyadicThreePowerField t ℚ_[2] n :=
    IntermediateField.restrictScalars_adjoin_eq_sup ℚ_[2] (dyadicBaseField t) _
  let : IsGalois ℚ_[2] (dyadicHigherFieldOverQ t n) := hM ▸ inferInstance
  let : FiniteDimensional ℚ_[2] (dyadicHigherFieldOverQ t n) := hM ▸ inferInstance
  refine ⟨fun h x => by rw [h]; rfl, fun h => ?_⟩
  obtain ⟨k,hk⟩ := freyDyadicThreePower_relative_degree t n
  have ho : Odd (Module.finrank (dyadicBaseField t) (dyadicHigherField t n)) := hk ▸ (by exact (by decide : Odd 3).pow)
  have he := @dyadicFirstRamification_eq_one_of_fixes_base (dyadicHigherFieldOverQ t n) inferInstance inferInstance inferInstance
    (dyadicBaseField t) inferInstance (inferInstanceAs (Algebra (dyadicBaseField t) (dyadicHigherField t n)))
    (inferInstanceAs (FiniteDimensional (dyadicBaseField t) (dyadicHigherField t n))) (inferInstanceAs (IsGalois (dyadicBaseField t) (dyadicHigherField t n)))
    ho (⟨g,hg⟩ : dyadicLowerRamification (dyadicHigherFieldOverQ t n) 1) h
  exact congrArg Subtype.val he

/-- The zeroth lower group is the residue-field inertia group inside the decomposition group. -/
theorem dyadicLowerRamification_zero_iff_inertia
    (g : (padicIntermediateIntegers 2 L).decompositionSubgroup ℚ_[2]) :
    g.val ∈ dyadicLowerRamification L 0 ↔ g ∈ (padicIntermediateIntegers 2 L).inertiaSubgroup ℚ_[2] := by
  rw [ValuationSubring.mem_inertiaSubgroup_iff]
  change dyadicFixesIntegerQuotient L g.val 1 ↔ _
  rw [fixes_iff]
  simp only [pow_one]
  apply forall_congr'
  intro x
  change _ ↔ IsLocalRing.residue (O L) (integralAction L g.val x) = IsLocalRing.residue (O L) x
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff]

/-- Absolute wild inertia restricts to residue inertia in any normal dyadic intermediate field. -/
theorem dyadicWild_restrict_mem_lower_zero (g : PadicAlgCl 2 ≃ₐ[ℚ_[2]] PadicAlgCl 2)
    (hg : g ∈ padicWildInertia 2) : g.restrictNormal L ∈ dyadicLowerRamification L 0 := by
  apply (fixes_iff L (g.restrictNormal L) 1).mpr
  intro x
  let x' : padicAlgClIntegers 2 := ⟨x.val.val,x.property⟩
  have h := (ValuationSubring.mem_inertiaSubgroup_iff ..).mp (padicWildInertia_mem_inertia 2 g hg) x'
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h
  rw [pow_one,Valuation.mem_maximalIdeal_iff]
  change ‖((g.restrictNormal L) x.val).val-x.val.val‖₊ < 1
  change ‖g x.val.val-x.val.val‖₊ < 1 at h
  have he : ((g.restrictNormal L) x.val).val = g x.val.val := g.restrictNormal_commutes L x.val
  rwa [he]

end
end AbcLFunctions
