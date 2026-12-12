import AbcLFunctions.AdjointResidueReflection
import AbcLFunctions.ActualAdjointAssembly

/-! Finite local comparison for the adjoint functional equation on the residue axis. -/
namespace AbcLFunctions
open Complex Set Filter DirichletSide
open scoped Topology
noncomputable section

local instance {I : CurveInvariants} (E : RationalCurve) : Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

/-- Euler deletions on the residue axis, including the incomplete zeta residue. -/
def adjointAxisDeletion {I : CurveInvariants} {E : RationalCurve}
    (R : AdjointRamifiedFactors I E) (u : ℂ) : ℂ :=
  ∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹) *
    ((actualAdjointRoots (I := I) E R.root p).map fun r => 1-r*(p:ℂ)^(-u)).prod

private theorem axis_factorization {I : CurveInvariants} {E : RationalCurve}
    (R : AdjointRamifiedFactors I E) (L : ℂ → ℂ) (u : ℂ) :
    symmetricSquareResidueAxis (I.conductor E) L (actualAdjointRoots (I := I) E R.root) (u/2) =
      L u * adjointAxisDeletion R u := by
  simp only [symmetricSquareResidueAxis,adjointAxisDeletion,show 2*(u/2)=u by ring]

private theorem axis_deletion_entire {I : CurveInvariants} {E : RationalCurve}
    (R : AdjointRamifiedFactors I E) : Differentiable ℂ (adjointAxisDeletion R) := by
  let G := symmetricSquareResidueAxis (I.conductor E) (fun _ => 1) (actualAdjointRoots (I := I) E R.root)
  have hG : Differentiable ℂ G := differentiable_symmetricSquareResidueAxis_of_entire _ (differentiable_const (1:ℂ)) _ _
  have h : (fun u : ℂ => G (u/2)) = adjointAxisDeletion R := by
    funext u
    simpa only [one_mul] using axis_factorization R (fun _ => 1) u
  rw [← h]
  exact hG.comp (by fun_prop)

private theorem axis_deletion_ne_zero {I : CurveInvariants} {E : RationalCurve}
    (R : AdjointRamifiedFactors I E) {u : ℂ} (hu : 0 < u.re) : adjointAxisDeletion R u ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  apply mul_ne_zero
  · apply sub_ne_zero.mpr
    intro he
    have he' : (p : ℂ) = 1 := by simpa using (congrArg Inv.inv he).symm
    exact hpr.ne_one (by exact_mod_cast he')
  · apply List.prod_ne_zero
    intro h
    obtain ⟨r,hr,he⟩ := List.mem_map.mp h
    have hpow : ‖(p:ℂ)^(-u)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hpr.pos,Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hpr.one_lt) (by linarith)
    have hh := (mul_le_of_le_one_left (norm_nonneg ((p:ℂ)^(-u))) (R.root_norm p hpr r hr)).trans_lt hpow
    rw [← norm_mul, ← sub_eq_zero.mp he, norm_one] at hh
    exact (lt_irrefl (1:ℝ)) hh

/-- The only varying terms here are finite reflection matrices, Euler polynomials,
the archimedean gamma ratio, and the conductor power. -/
def AdjointFiniteMultiplierIdentity {F : TateLevelFrickeForms} {E : RationalCurve}
    (D : EllipticReflectionClassData F.bsdFrickeForms E) (Q : ℕ)
    (R : AdjointRamifiedFactors F.bsdInvariants E) (ε : ℂ) : Prop :=
  ∀ u : ℂ, 0 < u.re → u.re < 1/2 →
    adjointResidueMultiplier D u * adjointAxisDeletion R (1-u) =
      adjointReflected Q ε (fun _ => 1) u * adjointAxisDeletion R u

/-- The finite multiplier comparison suffices to identify the actual scalar
functional equation throughout the overlap strip. -/
theorem adjointOverlapReflection_of_finiteMultiplier {F : TateLevelFrickeForms} {E : RationalCurve}
    (S : ActualSectorContinuations F.bsdInvariants) (D : EllipticReflectionClassData F.bsdFrickeForms E)
    {Q : ℕ} (hQ : 0 < Q) (R : AdjointRamifiedFactors F.bsdInvariants E) (ε : ℂ)
    (hm : AdjointFiniteMultiplierIdentity D Q R ε) : AdjointOverlapReflection F S E Q R ε := by
  let I := F.bsdInvariants
  let L := R.rightBranch (F := F) S
  let roots := actualAdjointRoots (I := I) E R.root
  obtain ⟨hL,B,hB⟩ := actualAdjointRight_spec (S.doubleDirichlet F.conductor_dvd_twice) F E
    (F.conductor_dvd_twice E) R.root R.bad_norm
  change AnalyticOnNhd ℂ L {u : ℂ | 0 < u.re} at hL
  obtain ⟨H,hH,_,hrow,_,_,hFE⟩ := exists_actual_character_axis_reflection F.bsdFrickeForms
    finiteFieldHasseBound curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E (F.conductor_dvd_twice E) D
  let A (u : ℂ) := H (u/2,1) 0 0
  have hA : Differentiable ℂ A := by
    let ev : CurveCharacterVector I E →L[ℂ] ℂ :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ProjectionChar (CurveResidueClasses I E) => ℂ) 0).comp
        (ContinuousLinearMap.proj 0)
    exact ev.differentiable.comp (hH.comp (by fun_prop : Differentiable ℂ (fun u : ℂ => (u/2, (1:ℂ)))))
  have hpol : Differentiable ℂ (fun u : ℂ => u*(u-1)) := by fun_prop
  have hx := (actual_character_residue_line_and_values E H hH hrow).2
  let t := max 300 B + 1
  have ht : max 300 B < (t:ℂ).re := lt_add_one _
  have hnear : A =ᶠ[𝓝 (t:ℂ)] fun u => u*(u-1)*L u*adjointAxisDeletion R u := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds ht] with u hu
    have h300 := (le_max_left 300 B).trans_lt hu
    have hb := (le_max_right 300 B).trans_lt hu
    have hs : 146 < (u/2).re := by rw [div_ofNat_re]; linarith
    have huv : 2*(u/2) = u := by ring
    have hp : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor roots p (2*(u/2))) (L (2*(u/2))) := by
      rw [huv]
      change HasProd _ (actualAdjointRight _ _ _ _ _ _ u)
      rw [hB u hb]
      exact (multipliable_symmetricSquareEulerFactor roots R.degree_le R.root_norm (by linarith : 1 < u.re)).hasProd
    have he := adjoint_axis_eq_actual_series_of_hasProd E L roots R.root_norm
      (fun p _ hc => actualAdjointRoots_at_unomitted E R.root hc) (by linarith : 16 ≤ (u/2).re) hp
    change H (u/2,1) 0 0 = _
    rw [hx _ hs, ← he, axis_factorization, huv]
    ring
  have hfull : EqOn A (fun u => u*(u-1)*L u*adjointAxisDeletion R u) {u : ℂ | 0 < u.re} :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun z _ => hA.analyticAt z)
      (fun z hz => (((hpol.analyticAt z).mul (hL z hz)).mul ((axis_deletion_entire R).analyticAt z)))
      (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
      (show 0 < (t:ℂ).re by linarith [(le_max_left 300 B)]) hnear
  have hleft (u : ℂ) (hu : 0 < u.re) (hhalf : u.re < 1/2) : L u = adjointReflected Q ε L u := by
    have hflip : 0 < (1-u).re := by simp only [sub_re,one_re]; linarith
    have h := hFE u hhalf
    change A u = _ * A (1-u) at h
    rw [hfull hu,hfull hflip] at h
    have hp : u*(u-1) ≠ 0 := mul_ne_zero (fun hz => by simp [hz] at hu)
      (sub_ne_zero.mpr fun hz => by norm_num [hz] at hhalf)
    have he : (1-u)*(1-u-1) = u*(u-1) := by ring
    dsimp only at h
    rw [he] at h
    have m := hm u hu hhalf
    have heq : u*(u-1) * adjointAxisDeletion R u * L u =
        u*(u-1) * adjointAxisDeletion R u * (adjointReflected Q ε (fun _ => 1) u * L (1-u)) := by
      calc
        _ = u*(u-1)*L u*adjointAxisDeletion R u := by ring
        _ = _ := h
        _ = u*(u-1)*L (1-u)*(adjointResidueMultiplier D u * adjointAxisDeletion R (1-u)) := by ring
        _ = _ := by rw [m]; ring
    have hc := mul_left_cancel₀ (mul_ne_zero hp (axis_deletion_ne_zero R hu)) heq
    simpa only [adjointReflected,mul_one] using hc
  let U := {u : ℂ | 0 < u.re} ∩ {u : ℂ | u.re < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hright : AnalyticOnNhd ℂ (adjointReflected Q ε L) U :=
    (show DifferentiableOn ℂ (adjointReflected Q ε L) U from fun u hu =>
      (adjointReflected_differentiableAt (by exact_mod_cast hQ) ε L hL hu.2).differentiableWithinAt).analyticOnNhd hU
  have hn : L =ᶠ[𝓝 (1/4:ℂ)] adjointReflected Q ε L := by
    have hlo : 0 < (1/4:ℂ).re := by norm_num
    have hhi : (1/4:ℂ).re < 1/2 := by norm_num
    filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).mem_nhds hlo,
      (isOpen_lt continuous_re (continuous_const (y := (1/2:ℝ)))).mem_nhds hhi] with u h0 h1
    exact hleft u h0 h1
  have hpre := ((convex_halfSpace_re_gt (0:ℝ)).inter (convex_halfSpace_re_lt (1:ℝ))).isPreconnected
  intro u hu hlt
  exact (hL.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq hright hpre
    (show (1/4:ℂ) ∈ U from ⟨by norm_num,by norm_num⟩) hn ⟨hu,hlt⟩

end
end AbcLFunctions
