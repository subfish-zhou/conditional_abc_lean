import AbcLFunctions.AdjointResidueReflection
import AbcLFunctions.IncompleteAdjointResidue

/-! The normalized incomplete symmetric square on the reflected residue axis. -/

namespace AbcLFunctions
open Complex Set Filter DirichletSide Continuation
open scoped Topology
noncomputable section

local instance adjointAxisCharFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

namespace TateLevelFrickeForms

private theorem incomplete_axis_far_right (F : TateLevelFrickeForms) (E : RationalCurve)
    {s : ℂ} (hs : 16 ≤ s.re) :
    symmetricSquareAxisSeries (F.bsdInvariants.dirichletInputs.alpha E)
      (F.bsdInvariants.dirichletInputs.beta E) (residueClassModulus F.bsdInvariants E) s =
      F.incompleteAdjoint E (2*s) := by
  let I := F.bsdInvariants
  let m := residueClassModulus I E
  let P := I.dirichletInputs
  have hSat (p : ℕ) (hp : p.Prime) (h : p.Coprime m) :
      P.alpha E p * P.beta E p = 1 ∧ ‖P.alpha E p‖ = 1 ∧ ‖P.beta E p‖ = 1 :=
    ⟨P.satake_product E p hp ((coprime_residueClassModulus_iff E p).mp h),
     P.satake_norm E p hp ((coprime_residueClassModulus_iff E p).mp h)⟩
  have hh := symmetricSquareAxisSeries_eq_eulerProduct (P.alpha E) (P.beta E) m
    (s := s) (by linarith) hSat (summable_norm_symmetricSquareAxisSummand _ _ hSat hs)
  have hu : 1 < (2*s).re := by norm_num [mul_re]; linarith
  rw [hh, ← (F.incompleteAdjoint_hasProd E hu).tprod_eq]
  apply tprod_congr
  intro p
  have hc : (p:ℕ).Coprime m ↔ (p:ℕ).Coprime (2*I.conductor E) := coprime_residueClassModulus_iff E p
  by_cases h : (p:ℕ).Coprime (2*I.conductor E)
  · rw [ite_eq_left (hc.mpr h),symmetricSquareEulerFactor,actualAdjointRoots_at_unomitted E _ h]
    simp only [symmetricSquareDenominator,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,one_mul,mul_inv_rev]
    ac_rfl
  · rw [ite_eq_right (mt hc.mp h)]
    change 1 = symmetricSquareEulerFactor (actualAdjointRoots (I := I) E (fun _ => [])) p (2*s)
    simp [symmetricSquareEulerFactor,actualAdjointRoots,h]

private theorem axis_exponential_growth {I : CurveInvariants} {E : RationalCurve}
    {H : ℂ × ℂ → CurveCharacterVector I E} (hg : TubePolynomialGrowth H univ) (c : ℂ) :
    ∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ u : ℂ, u.re ∈ Icc (-(3/4:ℝ)) 5 →
      ‖H (u/2,1) 0 0 / c‖ ≤ C * Real.exp (T*|u.im|) := by
  let K : Set (ℝ × ℝ) := Icc (-1:ℝ) 2 ×ˢ {(1/2:ℝ)}
  obtain ⟨B,hB,k,h⟩ := hg K (isCompact_Icc.prod isCompact_singleton) (subset_univ _)
  refine ⟨B*6^k / ‖c‖,(k:ℝ),by positivity,by positivity,fun u hu => ?_⟩
  let z : ℂ × ℂ := (u/2,1)
  have hz : z ∈ tube K := by
    change ((u/2).re-1/2 ∈ Icc (-1:ℝ) 2) ∧ (1:ℂ).re-1/2 ∈ ({(1/2:ℝ)} : Set ℝ)
    simp only [div_ofNat_re,Set.mem_Icc,Set.mem_singleton_iff,one_re]
    exact ⟨⟨by linarith [hu.1],by linarith [hu.2]⟩,by norm_num⟩
  have hsize : 1+‖z‖ ≤ 6*(1+|u.im|) := by
    have hab : |u.re| ≤ 5 := abs_le.mpr ⟨by linarith [hu.1],hu.2⟩
    have hnorm := norm_le_abs_re_add_abs_im u
    have hp : ‖z‖ ≤ 5+|u.im| := by
      apply max_le
      · change ‖u/2‖ ≤ _
        rw [norm_div,norm_ofNat]
        linarith [abs_nonneg u.im]
      · change ‖(1:ℂ)‖ ≤ _
        rw [norm_one]
        linarith [abs_nonneg u.im]
    linarith [abs_nonneg u.im]
  have hentry : ‖H z 0 0‖ ≤ ‖H z‖ := (norm_le_pi_norm (H z 0) 0).trans (norm_le_pi_norm (H z) 0)
  have hexp : 1+|u.im| ≤ Real.exp |u.im| := by simpa only [add_comm] using Real.add_one_le_exp |u.im|
  rw [norm_div]
  calc
    _ ≤ (B*(6*Real.exp |u.im|)^k) / ‖c‖ := by
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      apply (hentry.trans (h z hz)).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hsize.trans (by gcongr)) _) hB
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul]; ring

/-- The entire scalar regularization on the residue axis, normalized by the
(nonzero) incomplete zeta residue. Its restriction uses only the good Euler factors. -/
theorem exists_cleared_incomplete_axis (F : TateLevelFrickeForms) (E : RationalCurve) :
    ∃ A : ℂ → ℂ, Differentiable ℂ A ∧
      (∀ u : ℂ, 0 < u.re → A u = u*(u-1)*F.incompleteAdjoint E u) ∧
      (∀ u : ℂ, u.re < 1/2 →
        A u = adjointResidueMultiplier (F.paperReflectionClasses E) u * A (1-u)) ∧
      (∃ C T : ℝ, 0 ≤ C ∧ 0 ≤ T ∧ ∀ u : ℂ, u.re ∈ Icc (-(3/4:ℝ)) 5 →
        ‖A u‖ ≤ C*Real.exp (T*|u.im|)) := by
  let I := F.bsdInvariants
  let D := F.paperReflectionClasses E
  obtain ⟨H,hH,hG,_,hrow,_,_,hfe⟩ := exists_actual_character_axis_reflection_with_growth F.bsdFrickeForms
    finiteFieldHasseBound curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E (F.conductor_dvd_twice E) D
  let c := ∏ p ∈ (2*I.conductor E).primeFactors, (1-(p:ℂ)⁻¹)
  have hc : c ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    apply sub_ne_zero.mpr
    intro he
    have h : (p:ℂ) = 1 := by simpa using (congrArg Inv.inv he).symm
    exact (Nat.prime_of_mem_primeFactors hp).ne_one (by exact_mod_cast h)
  let A (u : ℂ) := H (u/2,1) 0 0 / c
  have hA : Differentiable ℂ A := by
    have hentry : Differentiable ℂ (fun z : ℂ × ℂ => H z 0 0) :=
      differentiable_pi.mp (differentiable_pi.mp hH 0) 0
    exact (hentry.comp (by fun_prop : Differentiable ℂ (fun u : ℂ => (u/2,(1:ℂ))))).div_const c
  have hval := (actual_character_residue_line_and_values E H hH hrow).2
  have hnear : A =ᶠ[𝓝 (301:ℂ)] fun u => u*(u-1)*F.incompleteAdjoint E u := by
    filter_upwards [(isOpen_lt (continuous_const (y := (300:ℝ))) continuous_re).mem_nhds
      (show 300 < (301:ℂ).re by norm_num)] with u hu
    have hs : 146 < (u/2).re := by rw [div_ofNat_re]; linarith
    dsimp only [A]
    rw [hval _ hs,F.incomplete_axis_far_right E (by linarith : 16 ≤ (u/2).re),show 2*(u/2)=u by ring]
    change -u*(1-u)*(c*F.incompleteAdjoint E u)/c = _
    field_simp [hc]
    ring
  have hpol : Differentiable ℂ (fun u : ℂ => u*(u-1)) := by fun_prop
  have heq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (U := {u : ℂ | 0 < u.re}) (fun z _ => hA.analyticAt z)
    (fun z hz => (hpol.analyticAt z).mul (F.incompleteAdjoint_analytic E z hz))
    (convex_halfSpace_re_gt (0:ℝ)).isPreconnected (show 0 < (301:ℂ).re by norm_num) hnear
  refine ⟨A,hA,fun _ hu => heq hu,fun u hu => ?_,axis_exponential_growth hG c⟩
  dsimp only [A]
  rw [hfe u hu,mul_div_assoc]

end TateLevelFrickeForms
end
end AbcLFunctions
