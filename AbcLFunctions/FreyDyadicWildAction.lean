import AbcLFunctions.FreyDyadicRamificationDepth
import AbcLFunctions.PadicWildInertiaRoots
import Mathlib.FieldTheory.Galois.GaloisClosure

namespace AbcLFunctions
open WeierstrassCurve WeierstrassCurve.Affine
open Classical
open scoped Pointwise
noncomputable section

section Valued
variable {F M : Type*} [Field F] [NormedField M] [IsUltrametricDist M] [Algebra F M]
local notation "G" => M ≃ₐ[F] M

private def fixesGrades (g : G) : Prop := ∀ x : M, x ≠ 0 → ‖g x-x‖ < ‖x‖

private theorem grades_mul {g h : G} (hg : fixesGrades g) (hh : fixesGrades h)
    (hiso : ∀ x : M, ‖h x‖ = ‖x‖) : fixesGrades (g*h) := by
  intro x hx
  calc ‖(g*h) x-x‖ = ‖(g (h x)-h x)+(h x-x)‖ := by rw [AlgEquiv.mul_apply]; congr 1; abel
       _ ≤ _ := IsUltrametricDist.norm_add_le_max _ _
       _ < ‖x‖ := max_lt ((hg _ ((map_ne_zero_iff h h.injective).mpr hx)).trans_eq (hiso _)) (hh _ hx)

omit [IsUltrametricDist M] in
private theorem grades_one : fixesGrades (1 : G) := fun x hx => by simpa using (norm_pos_iff.mpr hx)

private theorem grades_pow {g : G} (hg : fixesGrades g) (hiso : ∀ x : M, ‖g x‖ = ‖x‖)
    (n : ℕ) : fixesGrades (g^n) := by
  induction n with
  | zero => simpa using (grades_one (F := F) (M := M))
  | succ n ih => rw [pow_succ]; exact grades_mul ih hg hiso

private theorem odd_power_trivial (g : G) (hg : fixesGrades g) (hiso : ∀ x : M, ‖g x‖ = ‖x‖)
    (m : ℕ) (hm : ‖(m:M)‖ = 1) (he : g^m=1) : g = 1 := by
  apply AlgEquiv.ext
  intro x
  by_contra hn
  let d := g x-x
  have hd : d ≠ 0 := sub_ne_zero.mpr hn
  have htel (j : ℕ) : ∑ i ∈ Finset.range j, (g^i) d = (g^j) x-x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,AlgEquiv.mul_apply,show (g^j) d = (g^j) (g x)-(g^j) x from map_sub ..]
      abel
  have hs (j : ℕ) : ‖∑ i ∈ Finset.range j, ((g^i) d-d)‖ < ‖d‖ := by
    induction j with
    | zero => simpa using norm_pos_iff.mpr hd
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ih (grades_pow hg hiso j d hd))
  have hh := hs m
  rw [Finset.sum_sub_distrib,htel,he,AlgEquiv.one_apply,sub_self,zero_sub,norm_neg,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,norm_mul,hm,one_mul] at hh
  exact hh.false
end Valued

private abbrev K := PadicAlgCl 2
private abbrev absoluteG := K ≃ₐ[ℚ_[2]] K

/-- An odd radical of a nonzero element of Q₂ lies in a finite tame
Galois extension. Inertia fixes the odd roots of unity and injects on
this splitting field into the corresponding cyclic roots-of-unity group. -/
theorem dyadicWildInertia_fixes_odd_radical (g : absoluteG) (hg : g ∈ padicWildInertia 2)
    {m : ℕ} (hm : 0 < m) (hodd : Odd m) (a : ℚ_[2]) (ha : a ≠ 0)
    (z : K) (hz : z^m = algebraMap ℚ_[2] K a) : g z = z := by
  classical
  let f : Polynomial ℚ_[2] := Polynomial.X^m-Polynomial.C a
  let S := f.rootSet K
  let L := IntermediateField.adjoin ℚ_[2] S
  have root_iff (x : K) : x ∈ S ↔ x^m = algebraMap ℚ_[2] K a := by
    rw [show S = f.rootSet K from rfl,(Polynomial.monic_X_pow_sub_C a hm.ne').mem_rootSet]
    simp [sub_eq_zero]
  have : Polynomial.IsSplittingField ℚ_[2] L f :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ_[2] L := Polynomial.IsSplittingField.finiteDimensional L f
  have : Normal ℚ_[2] L := Normal.of_isSplittingField (p := f)
  have : IsGalois ℚ_[2] L := ⟨⟩
  let I := (padicIntermediateIntegers 2 L).inertiaSubgroup ℚ_[2]
  have hpm : ¬2 ∣ m := hodd.not_two_dvd_nat
  let r : L := ⟨z,IntermediateField.subset_adjoin _ _ ((root_iff _).mpr hz)⟩
  have haL : algebraMap ℚ_[2] L a ≠ 0 := (map_ne_zero _).mpr ha
  have ratio (σ : I) (x : L) (hx : x^m=algebraMap ℚ_[2] L a) :
      (σ.val.val x/x)^m = 1 := by
    rw [div_pow,← map_pow,hx,AlgEquiv.commutes,div_self haL]
  have fixed (σ : I) (x : L) (hx : x^m=1) : σ.val.val x=x :=
    intermediate_inertia_fixes_root 2 L σ.val σ.property hm hpm x hx
  have ht : ¬2 ∣ Nat.card I := by
    intro h
    obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' (G := I) 2 h
    have hσ₂ : σ^2=1 := (congrArg (fun j : ℕ => σ^j) hσ).symm.trans (pow_orderOf_eq_one σ)
    have hfix (x : L) (hx : x^m = algebraMap ℚ_[2] L a) : σ.val.val x=x := by
      have hx₀ : x ≠ 0 := fun h => haL (by simpa [h,zero_pow hm.ne'] using hx.symm)
      let w := σ.val.val x/x
      have hw : w^m=1 := ratio σ x hx
      have he := fixed σ w hw
      have he₂ : σ.val.val (σ.val.val x) = x := by
        exact DFunLike.congr_fun (congrArg (fun h : I => h.val.val) hσ₂) x
      have hww : w^2=1 := by
        have h1 : σ.val.val x = w*x := (div_mul_cancel₀ _ hx₀).symm
        have h2 : σ.val.val (σ.val.val x) = w*(w*x) := by
          calc _ = σ.val.val (w*x) := congrArg σ.val.val h1
               _ = _ := by rw [map_mul,he,h1]
        apply mul_right_cancel₀ hx₀
        rw [pow_two,mul_assoc,←h2,he₂,one_mul]
      obtain ⟨k,hk⟩ := hodd
      have hw1 : w = 1 := by
        rw [hk,pow_succ,pow_mul,hww,one_pow,one_mul] at hw
        exact hw
      exact (div_eq_one_iff_eq hx₀).mp hw1
    have h1 : σ = 1 := by
      apply Subtype.ext
      apply Subtype.ext
      apply AlgEquiv.coe_toAlgHom_injective
      apply IntermediateField.adjoin_algHom_ext
      intro x hx
      exact hfix _ (Subtype.ext ((root_iff x).mp hx))
    simp [h1] at hσ
  simp only [padicWildInertia,Subgroup.mem_iInf] at hg
  exact (L.mem_fixingSubgroup_iff _).mp (hg L inferInstance inferInstance ht) z r.property

/-- The absolute valuation ramification subgroup acting trivially on every
graded piece of the valued field, including elements of nonintegral valuation. -/
def dyadicGradedInertia : Subgroup absoluteG where
  carrier := {g | ∀ x : K, x ≠ 0 → ‖g x-x‖ < ‖x‖}
  one_mem' := grades_one
  mul_mem' {g h} hg hh := grades_mul hg hh (fun x => (spectralNorm_eq_of_equiv h x).symm)
  inv_mem' {g} hg x hx := by
    have h := hg (g.symm x) ((map_ne_zero_iff g.symm g.symm.injective).mpr hx)
    rw [g.apply_symm_apply,norm_sub_rev] at h
    exact h.trans_eq (spectralNorm_eq_of_equiv g.symm x).symm

theorem dyadicGradedInertia_mem_inertia (g : absoluteG) (hg : g ∈ dyadicGradedInertia) :
    padicDecompositionElement 2 g ∈ (padicAlgClIntegers 2).inertiaSubgroup ℚ_[2] := by
  apply padic_inertia_of_fixes_tame_roots
  intro m z hm hp hz
  by_contra hn
  have hsep := padic_tame_roots_separated 2 hm hp (show (g z)^m = 1 by rw [←map_pow,hz,map_one]) hz hn
  have hnorm := padic_norm_root_of_unity 2 hm hz
  have h := hg z ((norm_pos_iff).mp (hnorm ▸ zero_lt_one))
  linarith

private theorem residue_diff_dyadic (x y : padicAlgClIntegers 2) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ ‖x.val-y.val‖ < 1 := by
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
  rfl

private theorem norm_is_root (x : K) (hx : x ≠ 0) :
    ∃ (D : ℕ) (a : ℚ_[2]), D ≠ 0 ∧ a ≠ 0 ∧ ‖a‖ = ‖x‖^D := by
  let U := FiniteGaloisIntermediateField.adjoin ℚ_[2] ({x} : Set K)
  let X : U.toIntermediateField := ⟨x,FiniteGaloisIntermediateField.subset_adjoin ℚ_[2] {x} (by simp)⟩
  let a := Algebra.norm ℚ_[2] X
  let D := Module.finrank ℚ_[2] U.toIntermediateField
  have hD : D ≠ 0 := Module.finrank_pos.ne'
  have ha : a ≠ 0 := Algebra.norm_ne_zero_iff.mpr (fun h => hx (congrArg Subtype.val h))
  have hnorm : ‖a‖ = ‖x‖^D := by
    have he := congrArg norm (Algebra.norm_eq_prod_automorphisms (K := ℚ_[2]) X)
    rw [norm_algebraMap',norm_prod] at he
    have hn (σ : U.toIntermediateField ≃ₐ[ℚ_[2]] U.toIntermediateField) : ‖σ X‖ = ‖x‖ := by
      let s := σ.liftNormal K
      have he' : s x=(σ X).val := σ.liftNormal_commutes _ X
      change ‖(σ X).val‖ = ‖x‖
      rw [←he']
      exact (spectralNorm_eq_of_equiv s x).symm
    simpa only [hn,Finset.prod_const,Finset.card_univ,Fintype.card_eq_nat_card,IsGalois.card_aut_eq_finrank] using he
  exact ⟨D,a,hD,ha,hnorm⟩

private def fixesOddRadicals (g : absoluteG) : Prop :=
  ∀ (m : ℕ), 0 < m → Odd m → ∀ (a : ℚ_[2]), a ≠ 0 → ∀ z : K,
    z^m = algebraMap ℚ_[2] K a → g z = z

private theorem norm_odd_scale (g : absoluteG) (hg : fixesOddRadicals g) (x : K) (hx : x ≠ 0) :
    ∃ (k : ℕ) (b : K), b ≠ 0 ∧ g b = b ∧ ‖b‖ = ‖x‖^(2^k) := by
  obtain ⟨D,a,hD,ha,hnorm⟩ := norm_is_root x hx
  obtain ⟨k,m,hm,hDm⟩ := Nat.exists_eq_two_pow_mul_odd hD
  have hm₀ := hm.pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap ℚ_[2] K a) hm₀
  have hb₀ : b ≠ 0 := fun e => ha (by simpa [e,zero_pow hm₀.ne'] using hb.symm)
  have hgb := hg m hm₀ hm a ha b hb
  have hbn : ‖b‖ = ‖x‖^(2^k) := by
    apply (pow_left_inj₀ (norm_nonneg _) (by positivity) hm₀.ne').mp
    rw [←norm_pow,hb,norm_algebraMap',hnorm,hDm,pow_mul]
  exact ⟨k,b,hb₀,hgb,hbn⟩

private theorem wild_unit_close (g : absoluteG) (hg : fixesOddRadicals g)
    (c : K) (hc : ‖c‖ = 1) : ‖g c-c‖ < 1 := by
  let A := padicAlgClIntegers 2
  let C : A := ⟨c,show ‖c‖₊ ≤ 1 from hc.le⟩
  have hi' := padic_inertia_of_fixes_tame_roots 2 g (fun m ζ hm ho hζ =>
    hg m hm (Nat.not_even_iff_odd.mp (fun h => ho (even_iff_two_dvd.mp h)))
      1 one_ne_zero ζ (by simpa using hζ))
  have hi := (ValuationSubring.mem_inertiaSubgroup_iff _ _).mp hi' C
  have hd := (residue_diff_dyadic ((padicDecompositionElement 2 g) • C) C).mp hi
  rw [ValuationSubring.coe_decompositionSubgroup_smul] at hd
  change ‖g c-c‖ < 1 at hd
  exact hd

private theorem square_power_unit_close (z : K) (hz : ‖z‖ = 1) (k : ℕ)
    (hd : ‖z^(2^k)-1‖ < 1) : ‖z-1‖ < 1 := by
  let A := padicAlgClIntegers 2
  let R := IsLocalRing.residue A
  let Z : A := ⟨z,show ‖z‖₊ ≤ 1 from hz.le⟩
  have heZ : ((Z^(2^k) : A).val-(1:A).val) = z^(2^k)-1 := rfl
  have hr : R (Z^(2^k)) = R 1 := by
    apply (residue_diff_dyadic (Z^(2^k)) 1).mpr
    rw [heZ]
    exact hd
  have hchar : CharP (IsLocalRing.ResidueField A) 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    rw [←map_natCast (IsLocalRing.residue A),IsLocalRing.residue_eq_zero_iff,Valuation.mem_maximalIdeal_iff]
    change Valued.v ((2:ℕ):PadicAlgCl 2) < 1
    rw [PadicAlgCl.valuation_p]
    norm_num
  have hR : R Z=1 := by
    apply iterateFrobenius_inj (IsLocalRing.ResidueField A) 2 k
    change (R Z)^(2^k) = (1:IsLocalRing.ResidueField A)^(2^k)
    simpa only [map_pow,map_one,one_pow] using hr
  have hsub : ‖z-1‖ < 1 := (residue_diff_dyadic Z 1).mp (hR.trans (map_one R).symm)
  exact hsub

private theorem unit_power_close (g : absoluteG) (hg : fixesOddRadicals g)
    (x : K) (hx : x ≠ 0) (k : ℕ) (b : K) (hb₀ : b ≠ 0) (hgb : g b = b)
    (hbn : ‖b‖ = ‖x‖^(2^k)) : ‖g x-x‖ < ‖x‖ := by
  let c := x^(2^k)/b
  have hc : ‖c‖ = 1 := by
    rw [show c = _ from rfl,norm_div,norm_pow,hbn,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]
  have hd := wild_unit_close g hg c hc
  let z := g x/x
  have hiso : ‖g x‖ = ‖x‖ := (spectralNorm_eq_of_equiv g x).symm
  have hz : ‖z‖=1 := by dsimp [z]; rw [norm_div,hiso,div_self (norm_ne_zero_iff.mpr hx)]
  have he : g c-c = (z^(2^k)-1)*c := by
    dsimp [c,z]
    rw [map_div₀,map_pow,hgb,div_pow]
    field_simp [hx,hb₀]
  rw [he,norm_mul,hc,mul_one] at hd
  have hsub := square_power_unit_close z hz k hd
  have he' : g x-x = (z-1)*x := by dsimp [z]; field_simp
  rw [he',norm_mul]
  exact (mul_lt_mul_of_pos_right hsub (norm_pos_iff.mpr hx)).trans_eq (one_mul _)

/-- Absolute wild inertia, defined using all finite tame extensions, acts
trivially on every valuation grade of the algebraic closure. -/
private theorem fixesOddRadicals_le_graded (g : absoluteG) (hg : fixesOddRadicals g) :
    g ∈ dyadicGradedInertia := by
  intro x hx
  obtain ⟨k,b,hb,hgb,hn⟩ := norm_odd_scale g hg x hx
  exact unit_power_close g hg x hx k b hb hgb hn

theorem padicWildInertia_le_dyadicGradedInertia : padicWildInertia 2 ≤ dyadicGradedInertia :=
  fun g hg => fixesOddRadicals_le_graded g (fun _ hm ho => dyadicWildInertia_fixes_odd_radical g hg hm ho)

/-- Fixing the valuation grades forces the restriction to every finite tame
Galois extension to be trivial. Its order in residue inertia is odd. -/
theorem dyadicGradedInertia_eq_wild : dyadicGradedInertia = padicWildInertia 2 := by
  apply le_antisymm _ padicWildInertia_le_dyadicGradedInertia
  intro g hg
  simp only [padicWildInertia, Subgroup.mem_iInf]
  intro L _ _ ht
  let A := padicIntermediateIntegers 2 L
  let u := g.restrictNormal L
  have he (x : L) : (u x).val = g x.val := g.restrictNormal_commutes L x
  have hiso (x : L) : ‖u x‖ = ‖x‖ := by
    change ‖(u x).val‖ = ‖x.val‖
    rw [he]
    exact (spectralNorm_eq_of_equiv _ _).symm
  let v : A.decompositionSubgroup ℚ_[2] := ⟨u, MulAction.mem_stabilizer_iff.mpr (by
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change ‖u.symm x‖₊ ≤ 1 ↔ ‖x‖₊ ≤ 1
    have h := hiso (u.symm x)
    rw [u.apply_symm_apply] at h
    exact_mod_cast (show ‖u.symm x‖ ≤ 1 ↔ ‖x‖ ≤ 1 by rw [h]))⟩
  have hgraded : fixesGrades u := by
    intro x hx
    change ‖(u x).val - x.val‖ < ‖x.val‖
    rw [he]
    exact hg _ (fun h => hx (Subtype.ext h))
  let I := A.inertiaSubgroup ℚ_[2]
  have hv : v ∈ I := by
    apply (ValuationSubring.mem_inertiaSubgroup_iff ..).mpr
    intro x
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    apply (Valuation.mem_maximalIdeal_iff
      (v := (PadicAlgCl.valued 2).v.comap L.val.toRingHom) _).mpr
    change ‖u x.val - x.val‖₊ < 1
    by_cases hx : x.val = 0
    · simp [hx]
    · exact_mod_cast (hgraded x.val hx).trans_le (show ‖x.val‖ ≤ 1 from x.property)
  have hpow : u ^ Nat.card I = 1 := congrArg (fun a : I => a.val.val)
    (pow_card_eq_one' (x := (⟨v,hv⟩ : I)))
  have hm : ‖(Nat.card I : L)‖ = 1 := by
    change ‖(Nat.card I : K)‖ = 1
    rw [← map_natCast (algebraMap ℚ_[2] K), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr ht)
  exact (IntermediateField.mem_fixingSubgroup_iff L g).mpr
    ((AlgEquiv.restrictNormal_eq_one_iff L g).mp (odd_power_trivial u hgraded hiso _ hm hpow))

/-- The maximal tame extension of Q₂ is generated by the odd radicals of
nonzero base-field elements, including roots of unity. -/
def dyadicOddRadicalField : IntermediateField ℚ_[2] K :=
  IntermediateField.adjoin ℚ_[2] {z | ∃ (m : ℕ), 0 < m ∧ Odd m ∧
    ∃ a : ℚ_[2], a ≠ 0 ∧ z^m = algebraMap ℚ_[2] K a}

theorem dyadicOddRadicalField_fixingSubgroup :
    dyadicOddRadicalField.fixingSubgroup = padicWildInertia 2 := by
  ext g
  constructor
  · intro hg
    rw [← dyadicGradedInertia_eq_wild]
    apply fixesOddRadicals_le_graded
    intro m hm ho a ha z hz
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg z
      (IntermediateField.subset_adjoin _ _ ⟨m,hm,ho,a,ha,hz⟩)
  · intro hg
    apply (IntermediateField.mem_fixingSubgroup_iff _ _).mpr
    change ∀ x ∈ IntermediateField.adjoin ℚ_[2] _, g • x = x
    apply (IntermediateField.forall_mem_adjoin_smul_eq_self_iff ℚ_[2] g).mpr
    rintro z ⟨m,hm,ho,a,ha,hz⟩
    exact dyadicWildInertia_fixes_odd_radical g hg hm ho a ha z hz

variable (t : AbcTriple)
private abbrev B := freyDyadicThreePowerField t ℚ_[2] 1

/-- On the absolute valuation ramification subgroup the three-division field
detects the full action on every three-power torsion point. -/
theorem freyDyadicThreePower_fixed_of_grades (g : absoluteG) (hg : g ∈ dyadicGradedInertia)
    (hbase : g ∈ (B t).fixingSubgroup) (n : ℕ) (P : freyGeometricPoints t 2)
    (hP : (3^n:ℕ) • P = 0) : Point.map g.toAlgHom P = P := by
  let u := (B t).fixingSubgroupEquiv ⟨g,hbase⟩
  let M := freyDyadicThreePowerField t (B t) n
  let v := u.restrictNormal M
  have hv (x : M) : (v x).val = g x.val := (u.restrictNormal_commutes M x)
  have hgraded : fixesGrades v := by
    intro x hx
    change ‖(v x).val-x.val‖ < ‖x.val‖
    rw [hv]
    exact hg x.val (fun he => hx (Subtype.ext he))
  have hiso (x : M) : ‖v x‖ = ‖x‖ := by
    change ‖(v x).val‖ = ‖x.val‖
    rw [hv]
    exact (spectralNorm_eq_of_equiv g x.val).symm
  obtain ⟨k,hk⟩ := freyDyadicThreePower_relative_degree t n
  have hpow : v^(3^k:ℕ) = 1 := by
    change Module.finrank (B t) M = 3^k at hk
    simpa only [IsGalois.card_aut_eq_finrank,hk] using (pow_card_eq_one' (x := v))
  have h3 : ‖(3:M)‖ = 1 := by
    change ‖(3:K)‖ = 1
    rw [←map_ofNat (algebraMap ℚ_[2] K),norm_algebraMap']
    exact (Padic.norm_natCast_eq_one_iff (n := 3)).mpr (by decide)
  have h1 := odd_power_trivial v hgraded hiso (3^k) (by simp [h3]) hpow
  have hfix (z : K) (hz : z ∈ M) : g z = z := by simpa [h1] using (hv ⟨z,hz⟩).symm
  apply (Point.map_eq_self_iff _ _).mpr
  let Q : AddSubgroup.torsionBy (freyGeometricPoints t 2) (3^n:ℤ) :=
    ⟨P,(Submodule.mem_torsionBy_iff _ _).mpr (by exact_mod_cast hP)⟩
  exact ⟨hfix _ (IntermediateField.subset_adjoin _ _ (Or.inl ⟨Q,rfl⟩)),
    hfix _ (IntermediateField.subset_adjoin _ _ (Or.inr ⟨Q,rfl⟩))⟩

/-- For the absolute wild inertia of Q₂ itself, fixing Q₂(E[3]) suffices to
fix every geometric three-power torsion point. -/
theorem freyDyadicThreePower_absolute_wild_kernel (g : absoluteG) (hg : g ∈ padicWildInertia 2)
    (hbase : g ∈ (B t).fixingSubgroup) (n : ℕ) (P : freyGeometricPoints t 2)
    (hP : (3^n:ℕ) • P = 0) : Point.map g.toAlgHom P = P :=
  freyDyadicThreePower_fixed_of_grades t g (padicWildInertia_le_dyadicGradedInertia hg) hbase n P hP

end
end AbcLFunctions
