import AbcLFunctions.CharacterFamilyClassData
import AbcLFunctions.SectorResidueOverlap

/-! Restriction of the three folded reflections to the actual residue on w=1. -/
namespace AbcLFunctions.DirichletSide

open Set Filter Continuation Complex
open scoped Topology
open Classical
noncomputable section

local instance {I : CurveInvariants} (E : RationalCurve) : Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

/-- The common character-row residue is zero for a nonprincipal first
character. At the principal character it is independent of the second character. -/
theorem curveCharacterRows_residue {I : CurveInvariants} (E : RationalCurve)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) {s : ℂ} (hs : 32 ≤ s.re) :
    let m := residueClassModulus I E
    let P := I.dirichletInputs
    let S := (2*I.conductor E).primeFactors
    Tendsto (fun w : ℂ => (w-1)*curveCharacterRows E s w ψ ξ) (𝓝[≠] 1)
      (𝓝 (if squareClassDirichletCharacter ψ = 1 then (∏ p ∈ S, (1-(p:ℂ)⁻¹)) *
        symmetricSquareAxisSeries (P.alpha E) (P.beta E) m s else 0)) := by
  let m := residueClassModulus I E
  let P := I.dirichletInputs
  let S := (2*I.conductor E).primeFactors
  let η := squareClassDirichletCharacter ψ
  let θ := squareClassDirichletCharacter ξ
  let χ := primitiveJacobiTwist η
  have hm : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans (four_dvd_residueClassModulus I E))
  have hh := tendsto_wSectorSeries_residue_of_re_ge (P.alpha E) (P.beta E) η θ
    (squareClassDirichletCharacter_isQuadratic ξ) S (fun _ => Nat.prime_of_mem_primeFactors) χ
    (fun n hn hc => primitiveJacobiTwist_isPrimitive η hm hn hc)
    (fun n _ _ => primitiveJacobiTwist_quadratic η (squareClassDirichletCharacter_isQuadratic ψ) n)
    (fun p hp hc => ⟨P.satake_product E p hp ((coprime_residueClassModulus_iff E p).mp hc),
      P.satake_norm E p hp ((coprime_residueClassModulus_iff E p).mp hc)⟩) hs
  have heq (w : ℂ) : (w-1) * (∑' n : ℕ, if n=0 then 0 else wSectorTerm (P.alpha E) (P.beta E) η (χ n) S
      (residueRowCoefficient θ n) n s w) = (w-1)*curveCharacterRows E s w ψ ξ := by
    congr 1
    let f (n : ℕ) := if n = 0 then 0 else wSectorTerm (P.alpha E) (P.beta E) η (χ n)
      S (residueRowCoefficient θ n) n s w
    have hsup : Function.support f ⊆ {n : ℕ | n.Coprime m} := by
      intro n hn
      by_contra h
      change ¬n.Coprime (residueClassModulus I E) at h
      exact hn (by simp [f, residueRowCoefficient, h, wSectorTerm])
    change (∑' n, f n) = curveCharacterRows E s w ψ ξ
    rw [← tsum_subtype_eq_of_support_subset hsup]
    unfold curveCharacterRows characterIndexedSum
    apply tsum_congr
    intro i
    have hco : i.val.Coprime (residueClassModulus I E) := i.property
    have hn : i.val ≠ 0 := by
      intro he
      have h := (Nat.coprime_mul_iff_right.mp ((coprime_residueClassModulus_iff E _).mp hco)).1
      simp [he] at h
    have hv := squareClassDirichletCharacter_apply_coe ξ (ZMod.unitOfCoprime i.val hco)
    rw [ZMod.coe_unitOfCoprime] at hv
    simp only [f,ite_eq_right hn,residueRowCoefficient,ite_eq_left hco,θ,hv,jacobiSectorTerm,wSectorTerm,one_mul]
    dsimp only [S,P,η,χ,natUnitSquareClass]
    ring
  have ht := hh.congr (f₂ := fun w : ℂ => (w-1)*curveCharacterRows E s w ψ ξ) heq
  by_cases h : squareClassDirichletCharacter ψ = 1 <;> simpa only [η,h,ite_true,ite_false] using ht

private theorem principal_zero {I : CurveInvariants} (E : RationalCurve) :
    squareClassDirichletCharacter (0 : ProjectionChar (CurveResidueClasses I E)) = 1 := by
  change squareClassDirichletCharacter (0 : ProjectionChar (UnitSquareClass (residueClassModulus I E))) = 1
  ext u
  rw [squareClassDirichletCharacter_apply_coe, MulChar.one_apply_coe, AddChar.zero_apply]

/-- The fixed vector spanning the actual residues. -/
def adjointResidueVector {I : CurveInvariants} (E : RationalCurve) : CurveCharacterVector I E :=
  fun ψ _ => if squareClassDirichletCharacter ψ = 1 then 1 else 0

private theorem cleared_entry_continuous {I : CurveInvariants} (E : RationalCurve)
    (H : ℂ × ℂ → CurveCharacterVector I E) (hH : Differentiable ℂ H)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
    Differentiable ℂ (fun z : ℂ × ℂ => H z ψ ξ) := by
  let ev : CurveCharacterVector I E →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ProjectionChar (CurveResidueClasses I E) => ℂ) ξ).comp
      (ContinuousLinearMap.proj ψ)
  exact ev.differentiable.comp hH

theorem actual_character_residue_line_and_values {I : CurveInvariants} (E : RationalCurve)
    (H : ℂ × ℂ → CurveCharacterVector I E) (hH : Differentiable ℂ H)
    (hrow : ∀ s w : ℂ, 146 < s.re → |w.re| < 21 → w ≠ 1 →
      H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) :
    (∀ s : ℂ, H (s,1) = H (s,1) 0 0 • adjointResidueVector E) ∧
    (∀ s : ℂ, 146 < s.re → H (s,1) 0 0 = -(2*s)*(1-2*s) * ((∏ p ∈ (2*I.conductor E).primeFactors,
      (1-(p:ℂ)⁻¹)) * symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E)
        (residueClassModulus I E) s)) := by
  let c (s : ℂ) := (∏ p ∈ (2 * I.conductor E).primeFactors, (1-(p:ℂ)⁻¹)) *
    symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E) (residueClassModulus I E) s
  let k (s w : ℂ) := -w * LocalFactors.polarCoordinate (s,w) * (1 - LocalFactors.polarCoordinate (s,w))
  have he (s : ℂ) (hs : 146 < s.re) (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
      H (s,1) ψ ξ = k s 1 * (if squareClassDirichletCharacter ψ = 1 then c s else 0) := by
    have hk : Continuous (k s) := by dsimp only [k,LocalFactors.polarCoordinate]; fun_prop
    have hr := (hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul (curveCharacterRows_residue E ψ ξ (s := s) (by linarith))
    have hh : Continuous (fun w : ℂ => H (s,w) ψ ξ) := (cleared_entry_continuous E H hH ψ ξ).continuous.comp (by fun_prop)
    apply tendsto_nhds_unique (hh.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := ({1}ᶜ : Set ℂ))))
    refine hr.congr' ?_
    have ho : ∀ᶠ w : ℂ in 𝓝[≠] (1:ℂ), |w.re| < 21 := nhdsWithin_le_nhds
      ((isOpen_lt (continuous_abs.comp continuous_re) continuous_const).mem_nhds (by norm_num : |(1:ℂ).re| < 21))
    filter_upwards [ho,self_mem_nhdsWithin] with w hw hn
    rw [hrow s w hs hw hn]
    change _ = LocalFactors.polarFactor (s,w) * _
    unfold k LocalFactors.polarFactor
    ring
  refine ⟨?_,fun s hs => ?_⟩
  swap
  · rw [he s hs 0 0,ite_eq_left (principal_zero E)]
    dsimp only [k,c,LocalFactors.polarCoordinate]
    ring
  intro s
  funext ψ ξ
  let g (z : ℂ) := H (z,1) 0 0 * adjointResidueVector E ψ ξ
  have ha (χ η : ProjectionChar (CurveResidueClasses I E)) :
      Differentiable ℂ (fun z : ℂ => H (z,1) χ η) := (cleared_entry_continuous E H hH χ η).comp (by fun_prop)
  have hg : Differentiable ℂ g := (ha 0 0).mul_const _
  have hnear : (fun z : ℂ => H (z,1) ψ ξ) =ᶠ[𝓝 (147:ℂ)] g := by
    have h : ∀ᶠ z : ℂ in 𝓝 (147:ℂ), 146 < z.re := (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [h] with z hz
    dsimp only [g]
    rw [he z hz ψ ξ, he z hz 0 0, ite_eq_left (principal_zero E)]
    unfold adjointResidueVector
    split <;> simp
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => (ha ψ ξ).analyticAt x)
    (fun x _ => hg.analyticAt x) hnear) s

/-- The Weyl word fixing the residue axis in the normalized adjoint coordinate. -/
def adjointResidueOperator {I : CurveInvariants} {F : RationalFrickeForms I} {E : RationalCurve}
    (D : EllipticReflectionClassData F E) (u : ℂ) :
    CurveCharacterVector I E →L[ℂ] CurveCharacterVector I E :=
  (sReflectionMatrixCLM (D.entry (u/2))).comp ((curveWReflectionCLM E u).comp
    (sReflectionMatrixCLM (D.entry ((u+1)/2))))

def adjointResidueMultiplier {I : CurveInvariants} {F : RationalFrickeForms I} {E : RationalCurve}
    (D : EllipticReflectionClassData F E) (u : ℂ) : ℂ :=
  adjointResidueOperator D u (adjointResidueVector E) 0 0

/-- The three actual reflection matrices act on the cleared residue axis.
The last coordinate constraint is `Re((u+1)/2)<3/4`. -/
theorem actual_character_axis_three_reflections {I : CurveInvariants} {F : RationalFrickeForms I}
    {E : RationalCurve} (D : EllipticReflectionClassData F E)
    (H : ℂ × ℂ → CurveCharacterVector I E)
    (hA : ∀ z : ℂ × ℂ, z.1.re < 3/4 → H z = sReflectionMatrixCLM (D.entry z.1) (H (LocalFactors.reflectA z)))
    (hB : ∀ z : ℂ × ℂ, z.2.re < 3/4 → H z = curveWReflectionCLM E z.2 (H (LocalFactors.reflectB z)))
    {u : ℂ} (hu : u.re < 1/2) :
    H (u/2,1) = adjointResidueOperator D u (H ((1-u)/2,1)) := by
  have ha := hA (u/2,1) (by simp only [Complex.div_ofNat_re]; linarith)
  have hb := hB (1-u/2,u) (by dsimp; linarith)
  have hc := hA ((u+1)/2,1-u) (by simp only [Complex.div_ofNat_re, Complex.add_re, Complex.one_re]; linarith)
  have h₁ : LocalFactors.reflectA (u/2,1) = (1-u/2,u) := by unfold LocalFactors.reflectA; congr 1; ring
  have h₂ : LocalFactors.reflectB (1-u/2,u) = ((u+1)/2,1-u) := by unfold LocalFactors.reflectB; congr 1; ring
  have h₃ : LocalFactors.reflectA ((u+1)/2,1-u) = ((1-u)/2,1) := by
    unfold LocalFactors.reflectA; congr 1 <;> ring
  rw [h₁,hb,h₂,hc,h₃] at ha
  exact ha

/-- The normalized residue continuation and the scalar reflection obtained
from the actual, sign- and square-class-indexed matrices. -/
theorem exists_actual_character_axis_reflection_with_growth {I : CurveInvariants} (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (D : EllipticReflectionClassData F E) :
    ∃ H : ℂ × ℂ → CurveCharacterVector I E, Differentiable ℂ H ∧ TubePolynomialGrowth H univ ∧
      (∀ s w : ℂ, 17 < s.re → 17 < w.re →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) ∧
      (∀ s w : ℂ, 146 < s.re → |w.re| < 21 → w ≠ 1 →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) ∧
      (∀ s : ℂ, H (s,1) = H (s,1) 0 0 • adjointResidueVector E) ∧
      (∀ u : ℂ, u.re < 1/2 → H (u/2,1) = adjointResidueOperator D u (H ((1-u)/2,1))) ∧
      (∀ u : ℂ, u.re < 1/2 → H (u/2,1) 0 0 = adjointResidueMultiplier D u * H ((1-u)/2,1) 0 0) := by
  have hg : TubePolynomialGrowth (fun z => sReflectionMatrixCLM (D.entry z.1)) Reflection.a.allowed := by
    refine Reflection.a.matrixGrowth_of_coordinate_bounds (E := CurveCharacterVector I E)
      (M := fun s => sReflectionMatrixCLM (D.entry s)) ?_
    intro K hK hKU
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, le_rfl, 0, fun _ hz => (notMem_empty _ hz).elim⟩
    obtain ⟨a, ha⟩ := hK.bddBelow
    have hb : sSup K < 3/4 := hKU (hK.sSup_mem hne)
    obtain ⟨C,hC,k,h⟩ := D.matrix_strip_bound hHasse (a := a) hb
    exact ⟨C,hC,k, fun w hw => h w ⟨ha hw, le_csSup hK.bddAbove hw⟩⟩
  obtain ⟨B,hb⟩ := D.vector_reflect_on_tube hHasse hdiv (A := 21) (by norm_num)
  obtain ⟨H,hH,hgrowth,hr,hA,hB,hw⟩ := exists_curveCharacterContinuation_with_reflections F hdiv E hN
    (curveCharacterEllipticVector E) (curveCharacterEllipticVector_eq_tsum_nat E)
    (fun s => sReflectionMatrixCLM (D.entry s)) (D.matrix_analytic hHasse) hg
    ⟨B, fun z hz₀ hz₁ hzA hzB => hb z (by linarith) (by linarith) hzA hzB⟩
  have hline := (actual_character_residue_line_and_values E H hH hw).1
  have he := fun (u : ℂ) (hu : u.re < 1/2) => actual_character_axis_three_reflections D H hA hB hu
  refine ⟨H,hH,hgrowth,hr,hw,hline,he,fun u hu => ?_⟩
  have h := he u hu
  rw [hline ((1-u)/2),map_smul] at h
  exact (congrArg (fun v : CurveCharacterVector I E => v 0 0) h).trans (mul_comm _ _)

/-- The normalized residue continuation and the scalar reflection obtained
from the actual, sign- and square-class-indexed matrices. -/
theorem exists_actual_character_axis_reflection {I : CurveInvariants} (F : RationalFrickeForms I)
    (hHasse : FiniteFieldHasseBound) (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (D : EllipticReflectionClassData F E) :
    ∃ H : ℂ × ℂ → CurveCharacterVector I E, Differentiable ℂ H ∧
      (∀ s w : ℂ, 17 < s.re → 17 < w.re →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) ∧
      (∀ s w : ℂ, 146 < s.re → |w.re| < 21 → w ≠ 1 →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) ∧
      (∀ s : ℂ, H (s,1) = H (s,1) 0 0 • adjointResidueVector E) ∧
      (∀ u : ℂ, u.re < 1/2 → H (u/2,1) = adjointResidueOperator D u (H ((1-u)/2,1))) ∧
      (∀ u : ℂ, u.re < 1/2 → H (u/2,1) 0 0 = adjointResidueMultiplier D u * H ((1-u)/2,1) 0 0) := by
  obtain ⟨H,hH,_,h⟩ := exists_actual_character_axis_reflection_with_growth F hHasse hdiv E hN D
  exact ⟨H,hH,h⟩


end
end AbcLFunctions.DirichletSide
