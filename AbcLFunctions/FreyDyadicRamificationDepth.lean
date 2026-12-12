import AbcLFunctions.FreyDyadicDivision
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.RingTheory.Norm.Transitivity
import AbcLFunctions.ArtinTwist

namespace AbcLFunctions
noncomputable section

variable (L : IntermediateField ℚ_[2] (PadicAlgCl 2))
private abbrev G := L ≃ₐ[ℚ_[2]] L

private theorem norm_auto [Normal ℚ_[2] L] (g : G L) (x : L) : ‖g x‖ = ‖x‖ := by
  let h := g.liftNormal (PadicAlgCl 2)
  have he : h x.val = (g x).val := g.liftNormal_commutes _ x
  change ‖(g x).val‖ = ‖x.val‖
  rw [←he]
  exact (spectralNorm_eq_of_equiv h x.val).symm

private theorem contract (g : G L) (h : ∀ x : L, ‖x‖ ≤ 1 → ‖g x-x‖ ≤ 1/64) (x : L) :
    ‖g x-x‖ ≤ (1/32)*‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hc : ‖(2:ℚ_[2])⁻¹‖ = 2 := by rw [norm_inv,show ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ from Padic.norm_p,inv_inv]
  obtain ⟨d,hd,hsmall,_,hscale⟩ := rescale_to_shell (x := x) (by rw [hc]; norm_num : 1 < ‖(2:ℚ_[2])⁻¹‖)
    (by norm_num : (0:ℝ) < 1) hx
  rw [hc] at hscale
  have h' := h (d • x) hsmall.le
  have he : g (d • x) = d • g x := g.toLinearEquiv.map_smul d x
  rw [he,←smul_sub,norm_smul] at h'
  have hd' : 0 < ‖d‖ := norm_pos_iff.mpr hd
  calc ‖g x-x‖ = ‖d‖⁻¹ * (‖d‖ * ‖g x-x‖) := by field_simp
       _ ≤ (1⁻¹*2*‖x‖) * (1/64) := mul_le_mul hscale h' (by positivity) (by positivity)
       _ = _ := by ring

private theorem powers_displacement [Normal ℚ_[2] L] (g : G L) (x : L) (i : ℕ) :
    ‖(g^i) x-x‖ ≤ ‖g x-x‖ := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',AlgEquiv.mul_apply,show g ((g^i) x)-x = g ((g^i) x-x)+(g x-x) by rw [map_sub]; abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_auto L g _).trans_le ih) le_rfl)

/-- Uniform bound in absolute dyadic norm on the lower ramification depth
of an extension whose Galois group has exponent dividing 48. An automorphism
acting identically on the unit ball modulo 2^6 is the identity. -/
theorem dyadic_galois_eq_one_of_deep [Normal ℚ_[2] L] (g : G L) (hord : g^48 = 1)
    (h : ∀ x : L, ‖x‖ ≤ 1 → ‖g x-x‖ ≤ 1/64) : g = 1 := by
  apply AlgEquiv.ext
  intro x
  let d := g x-x
  have herr (i : ℕ) : ‖(g^i) d-d‖ ≤ (1/32)*‖d‖ :=
    (powers_displacement L g d i).trans (contract L g h d)
  have htel (j : ℕ) : ∑ i ∈ Finset.range j, (g^i) d = (g^j) x-x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,AlgEquiv.mul_apply,show (g^j) d = (g^j) (g x)-(g^j) x from map_sub ..]
      abel
  have hsum : ‖∑ i ∈ Finset.range 48, ((g^i) d-d)‖ ≤ (1/32)*‖d‖ :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => herr i
  rw [Finset.sum_sub_distrib,htel,hord,AlgEquiv.one_apply,sub_self,zero_sub,norm_neg,
    Finset.sum_const,Finset.card_range,nsmul_eq_mul,norm_mul] at hsum
  have h48 : ‖(48 : L)‖ = 1/16 := by
    change ‖(48 : PadicAlgCl 2)‖ = _
    rw [← map_ofNat (algebraMap ℚ_[2] (PadicAlgCl 2)),norm_algebraMap']
    have h3 : ‖(3:ℚ_[2])‖ = 1 := (Padic.norm_natCast_eq_one_iff (n := 3)).mpr (by decide)
    rw [show (48:ℚ_[2]) = 2^4*3 by norm_num,norm_mul,norm_pow,h3,
      show ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ from Padic.norm_p]
    norm_num
  norm_num only [Nat.cast_ofNat] at hsum
  rw [h48] at hsum
  have hd : ‖d‖ = 0 := by linarith [norm_nonneg d]
  exact sub_eq_zero.mp (norm_eq_zero.mp hd)

/-- The sixth congruence subgroup in absolute dyadic normalization is
trivial on the actual degree-dividing-48 three-division field. -/
theorem freyDyadicThreeDivision_deep_trivial (t : AbcTriple)
    (g : G (freyDyadicThreePowerField t ℚ_[2] 1))
    (h : ∀ x : freyDyadicThreePowerField t ℚ_[2] 1, ‖x‖ ≤ 1 → ‖g x-x‖ ≤ 1/64) : g = 1 := by
  apply dyadic_galois_eq_one_of_deep _ g _ h
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (orderOf_dvd_natCard (x := g)).trans
  rw [IsGalois.card_aut_eq_finrank]
  exact freyDyadicThreeDivision_degree_dvd t

private abbrev integralRing := (Valuation.comap L.val.toRingHom (PadicAlgCl.valued 2).v).valuationSubring

private theorem finite_norm_pow [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L] (x : L) :
    ‖Algebra.norm ℚ_[2] x‖ = ‖x‖^(Module.finrank ℚ_[2] L) := by
  classical
  have he := congrArg norm (Algebra.norm_eq_prod_automorphisms (K := ℚ_[2]) x)
  rw [norm_algebraMap',norm_prod] at he
  simp only [norm_auto L,Finset.prod_const,Finset.card_univ,Fintype.card_eq_nat_card,
    IsGalois.card_aut_eq_finrank] at he
  exact he

private theorem maximal_pow_size [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L] (n : ℕ)
    (x : integralRing L) (hx : x ∈ (IsLocalRing.maximalIdeal (integralRing L))^n) :
    ‖x.val‖^(Module.finrank ℚ_[2] L) ≤ (1/2:ℝ)^n := by
  induction n generalizing x with
  | zero =>
    exact (pow_le_one₀ (norm_nonneg _) (show ‖x.val‖ ≤ 1 from x.property)).trans_eq (pow_zero _).symm
  | succ n ih =>
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · have hb' : ‖b.val‖ < 1 := (Valuation.mem_maximalIdeal_iff (v := Valuation.comap L.val.toRingHom (PadicAlgCl.valued 2).v) _).mp hb
      have hN := finite_norm_pow L b.val
      have h₁ : ‖Algebra.norm ℚ_[2] b.val‖ < 1 := hN.trans_lt (pow_lt_one₀ (norm_nonneg _) hb' (Module.finrank_pos.ne'))
      have hh : ‖Algebra.norm ℚ_[2] b.val‖ ≤ (2:ℝ)⁻¹ :=
        by simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (Algebra.norm ℚ_[2] b.val) 0).mp (by simpa using h₁)
      change ‖a.val*b.val‖^_ ≤ _
      rw [norm_mul,mul_pow]
      exact mul_le_mul (ih a ha) (hN.symm.trans_le (by simpa using hh)) (by positivity) (by positivity)
    · change ‖a.val+b.val‖^_ ≤ _
      exact (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) _).trans
        (by rcases le_total ‖a.val‖ ‖b.val‖ with h | h
            · rw [max_eq_right h]; exact hb
            · rw [max_eq_left h]; exact ha)

private theorem size_of_deep [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L]
    (n : ℕ) (hn : 6*Module.finrank ℚ_[2] L ≤ n) (y : integralRing L)
    (hy : y ∈ (IsLocalRing.maximalIdeal (integralRing L))^n) : ‖y.val‖ ≤ 1/64 := by
  let D := Module.finrank ℚ_[2] L
  apply le_of_pow_le_pow_left₀ (show D ≠ 0 from Module.finrank_pos.ne') (by norm_num)
  calc ‖y.val‖^D ≤ (1/2:ℝ)^n := maximal_pow_size L n y hy
       _ ≤ (1/2:ℝ)^(6*D) := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
       _ = (1/64:ℝ)^D := by rw [pow_mul]; norm_num

/-- Local automorphisms fixing the integer ring modulo the nth power of its maximal ideal. -/
def dyadicFixesIntegerQuotient (g : G L) (n : ℕ) : Prop :=
  ∀ x : integralRing L, ∃ y : integralRing L,
    y ∈ (IsLocalRing.maximalIdeal (integralRing L))^n ∧ y.val = g x.val-x.val

/-- The congruence action on all finite quotients of the integer ring is faithful. -/
theorem dyadic_eq_one_of_fixes_all_quotients [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L]
    (g : G L) (hg : ∀ n, dyadicFixesIntegerQuotient L g n) : g = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply AlgHom.toRingHom_injective
  apply IsFractionRing.ringHom_ext (A := integralRing L)
  intro x
  have h (n : ℕ) : ‖g x.val-x.val‖^(Module.finrank ℚ_[2] L) ≤ (1/2:ℝ)^n := by
    obtain ⟨y,hy,he⟩ := hg n x
    rw [←he]
    exact maximal_pow_size L n y hy
  have hz : ‖g x.val-x.val‖^(Module.finrank ℚ_[2] L) ≤ 0 := le_of_tendsto_of_tendsto'
    tendsto_const_nhds (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) h
  have heq : ‖g x.val-x.val‖ = 0 := by
    by_contra hn
    exact (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)) _).not_ge hz
  exact sub_eq_zero.mp (norm_eq_zero.mp heq)

private theorem lower_trivial [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L]
    (n : ℕ) (hn : 6*Module.finrank ℚ_[2] L ≤ n) (g : G L) (hord : g^48 = 1)
    (h : dyadicFixesIntegerQuotient L g n) : g = 1 := by
  apply dyadic_galois_eq_one_of_deep L g hord
  intro x hx
  obtain ⟨y,hy,he⟩ := h ⟨x,hx⟩
  rw [←he]
  exact size_of_deep L n hn y hy

/-- The lower ramification group G₂₈₇ of the actual three-division field is
trivial. In the lower numbering its elements fix the ring of integers modulo
the 288th power of its maximal ideal. -/
theorem freyDyadicThreeDivision_lower_287_trivial (t : AbcTriple)
    (g : G (freyDyadicThreePowerField t ℚ_[2] 1))
    (h : dyadicFixesIntegerQuotient (freyDyadicThreePowerField t ℚ_[2] 1) g 288) : g = 1 := by
  let M := freyDyadicThreePowerField t ℚ_[2] 1
  let D := Module.finrank ℚ_[2] M
  have hle : D ≤ 48 := Nat.le_of_dvd (by decide) (freyDyadicThreeDivision_degree_dvd t)
  apply lower_trivial M 288 (show 6*D ≤ 288 by omega) g _ h
  apply orderOf_dvd_iff_pow_eq_one.mp
  apply (orderOf_dvd_natCard (x := g)).trans
  rw [IsGalois.card_aut_eq_finrank]
  exact freyDyadicThreeDivision_degree_dvd t

/-- Lower ramification subgroups of a finite dyadic Galois extension, with
G₀ acting trivially on the residue field. -/
def dyadicLowerRamification [Normal ℚ_[2] L] (j : ℕ) : Subgroup (G L) where
  carrier := {g | dyadicFixesIntegerQuotient L g (j+1)}
  one_mem' x := ⟨0,Ideal.zero_mem _,by simp⟩
  mul_mem' {g h} hg hh x := by
    let x' : integralRing L := ⟨h x.val,show ‖h x.val‖ ≤ 1 from (norm_auto L h _).trans_le x.property⟩
    obtain ⟨a,ha,he⟩ := hg x'
    obtain ⟨b,hb,hf⟩ := hh x
    refine ⟨a+b,Ideal.add_mem _ ha hb,?_⟩
    change a.val+b.val = g (h x.val)-x.val
    rw [he,hf]
    dsimp only [x']
    abel
  inv_mem' {g} hg x := by
    let x' : integralRing L := ⟨g.symm x.val,show ‖g.symm x.val‖ ≤ 1 from
      (norm_auto L g.symm _).trans_le x.property⟩
    obtain ⟨a,ha,he⟩ := hg x'
    refine ⟨-a,Submodule.neg_mem _ ha,?_⟩
    change -a.val = g.symm x.val-x.val
    rw [he]
    simp [x',neg_sub]

theorem dyadicLowerRamification_antitone [Normal ℚ_[2] L] :
    Antitone (dyadicLowerRamification L) := by
  intro i j hij g hg x
  obtain ⟨a,ha,he⟩ := hg x
  exact ⟨a,Ideal.pow_le_pow_right (Nat.succ_le_succ hij) ha,he⟩

/-- All the actual finite lower groups from index 287 onward are trivial. -/
theorem freyDyadicThreeDivision_lower_eq_bot (t : AbcTriple) (j : ℕ) (hj : 287 ≤ j) :
    dyadicLowerRamification (freyDyadicThreePowerField t ℚ_[2] 1) j = ⊥ := by
  apply bot_unique
  intro g hg
  exact freyDyadicThreeDivision_lower_287_trivial t g (dyadicLowerRamification_antitone _ hj hg)

section Swan
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable (t : AbcTriple)
private abbrev B := freyDyadicThreePowerField t ℚ_[2] 1
private abbrev layer := dyadicLowerRamification (B t)
variable (ρ : Representation F (layer t 1) V)

/-- The finite-extension lower-numbered Swan summand for a representation
of the first ramification group. The argument j corresponds to G_(j+1). -/
def freyDyadicSwanTerm (j : ℕ) : ℝ :=
  (Nat.card (layer t (j+1)):ℝ) / Nat.card (layer t 0) *
    inertiaDefect ρ ((layer t (j+1)).comap (layer t 1).subtype)

private theorem term_bound (j : ℕ) : freyDyadicSwanTerm t ρ j ≤ Module.finrank F V := by
  let H := layer t (j+1)
  let I := layer t 0
  have hle : H ≤ I := dyadicLowerRamification_antitone _ (Nat.zero_le _)
  have hcard : Nat.card H ≤ Nat.card I := Nat.card_le_card_of_injective (H.inclusion hle) (Subgroup.inclusion_injective hle)
  have hden : (0:ℝ) < Nat.card I := by exact_mod_cast Nat.card_pos (α := I)
  have hratio : (Nat.card H:ℝ) / Nat.card I ≤ 1 := (div_le_one hden).mpr (by exact_mod_cast hcard)
  change (Nat.card H:ℝ)/Nat.card I * _ ≤ _
  apply (mul_le_of_le_one_left (by positivity) hratio).trans
  exact_mod_cast (Nat.sub_le (Module.finrank F V) (Module.finrank F _))

private theorem term_zero (j : ℕ) (hj : 286 ≤ j) : freyDyadicSwanTerm t ρ j = 0 := by
  let J := (layer t (j+1)).comap (layer t 1).subtype
  have hJ (g : J) : g.val = 1 := by
    apply Subtype.ext
    have h : g.val.val ∈ layer t (j+1) := g.property
    rw [show layer t (j+1) = ⊥ from freyDyadicThreeDivision_lower_eq_bot t _ (by omega)] at h
    exact h
  have htop : Representation.invariants (ρ.comp J.subtype) = ⊤ := by
    apply top_unique
    intro v _
    apply (Representation.mem_invariants _ _).mpr
    intro g
    change ρ g.val v = v
    rw [hJ,map_one]
    rfl
  have hz : inertiaDefect ρ J = 0 := by
    unfold inertiaDefect
    rw [htop,finrank_top,Nat.sub_self]
  change _ * (inertiaDefect ρ J : ℝ) = 0
  simp [hz]

/-- A uniform bound for the whole lower-numbered Swan sum, for every action
of the first ramification group of Q₂(E[3])/Q₂. -/
theorem freyDyadicThreeDivision_swan_sum_le :
    ∑' j : ℕ, freyDyadicSwanTerm t ρ j ≤ 286 * (Module.finrank F V : ℝ) := by
  rw [tsum_eq_sum (s := Finset.range 286) (fun i hi => term_zero t ρ i (by simpa using hi))]
  calc ∑ j ∈ Finset.range 286, freyDyadicSwanTerm t ρ j ≤
        ∑ _j ∈ Finset.range 286, (Module.finrank F V : ℝ) :=
          Finset.sum_le_sum fun j _ => term_bound t ρ j
       _ = _ := by simp
end Swan

end
end AbcLFunctions
