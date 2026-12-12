import AbcLFunctions.GeometricMain
import AbcLFunctions.SectorContinuationAssembly

/-! The first functional equation of the actual continued elliptic sectors. -/

open Set Complex
open scoped Topology

namespace AbcLFunctions

open Continuation

noncomputable section

set_option maxHeartbeats 500000 in
private theorem ActualSectorContinuations.cleared_eq_column_on_strip
    {I : CurveInvariants} (S : ActualSectorContinuations I) (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E)
    (E : RationalCurve) (C : CurveResidueSector I E) :
    ∃ T : ℝ, ∀ s w : ℂ, 0 < s.re → s.re < 1 → T < w.re →
      S.cleared E C (s, w) = LocalFactors.polarFactor (s, w) *
        ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s, w) := by
  obtain ⟨B, hB⟩ := S.right E
  let R := max B 5
  have hR : 5 ≤ R := le_max_right _ _
  let A := R + 3
  obtain ⟨σ, hcol, _⟩ :=
    F.ellipticSector_analytic_and_growth hdiv I.dirichletInputs E C (A := A) (by dsimp [A]; linarith)
  let U : Set ℂ := reCLM ⁻¹' Ioo (-A) A
  have hU : IsOpen U := isOpen_Ioo.preimage reCLM.continuous
  have hUc : Convex ℝ U := (convex_Ioo _ _).linear_preimage reCLM.toLinearMap
  let s₀ : ℂ := ((R + 1 : ℝ) : ℂ)
  have hs₀ : R < s₀.re := by simp [s₀]
  have hs₀U : s₀ ∈ U := by
    change -A < s₀.re ∧ s₀.re < A
    simp only [s₀, ofReal_re]
    dsimp [A]
    constructor <;> linarith
  refine ⟨max R σ + 1, fun s w hs hs' hw => ?_⟩
  have hwR : R < w.re := by linarith [le_max_left R σ]
  have hwσ : σ < w.re := by linarith [le_max_right R σ]
  let f := ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C)
  have hleft : AnalyticOnNhd ℂ (fun u : ℂ => S.cleared E C (u, w)) U :=
    ((S.entire E C).comp (by fun_prop)).differentiableOn.analyticOnNhd hU
  have hright : AnalyticOnNhd ℂ (fun u : ℂ => LocalFactors.polarFactor (u, w) * f (u, w)) U := by
    have hp : Differentiable ℂ (fun u : ℂ => LocalFactors.polarFactor (u, w)) := by
      unfold LocalFactors.polarFactor LocalFactors.polarCoordinate
      dsimp
      fun_prop
    refine (hp.differentiableOn.analyticOnNhd hU).mul ?_
    intro u hu
    have hv : (u, w) ∈ tube {p | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2} := by
      change -A < u.re ∧ u.re < A at hu
      simpa [tube, centeredReal, abs_lt] using And.intro hu hwσ
    have ha : AnalyticAt ℂ f (u, w) := hcol (u, w) hv
    have hslice : AnalyticAt ℂ (fun q : ℂ => (q, w)) u := analyticAt_id.prod analyticAt_const
    exact ha.comp_of_eq (f := fun q : ℂ => (q, w)) hslice rfl
  have hnear : (fun u : ℂ => S.cleared E C (u, w)) =ᶠ[𝓝 s₀]
      (fun u : ℂ => LocalFactors.polarFactor (u, w) * f (u, w)) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs₀] with u hu
    have hn := polarFactor_ne_zero_right (hR.trans_lt hu) (hR.trans_lt hwR)
    rw [S.cleared_eq E C (u, w) hn]
    rw [hB C u w ((le_max_left B 5).trans_lt hu) ((le_max_left B 5).trans_lt hwR)]
  have hsU : s ∈ U := by
    change -A < s.re ∧ s.re < A
    dsimp [A]
    constructor <;> linarith
  exact hleft.eqOn_of_preconnected_of_eventuallyEq hright hUc.isPreconnected hs₀U hnear hsU

/-- The analytic continuation of an actual sector satisfies the first reflection
where both sides are away from the polar hyperplanes. -/
theorem ActualSectorContinuations.reflectA {I : CurveInvariants}
    (S : ActualSectorContinuations I) (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E)
    (hHasse : FiniteFieldHasseBound)
    (E : RationalCurve) (C : CurveResidueSector I E) (representative : ℤ) (Q : ℕ)
    (hClass : ∀ i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j}, ellipticColumnSector E i = C →
      I.conductor (twistAt E i.val.1) = Q * i.val.1.natAbs ^ 2 ∧
      F.eigenvalue (twistAt E i.val.1) = F.eigenvalue (twistAt E representative) ∧
      rationalOmittedPolynomialProduct (twistAt E i.val.1) (2 * I.conductor E) =
        rationalOmittedPolynomialProduct (twistAt E representative) (2 * I.conductor E))
    (z : ℂ × ℂ) (hs : 0 < z.1.re) (hs' : z.1.re < 1) (hz : LocalFactors.polarFactor z ≠ 0) :
    S.sector E C z.1 z.2 =
      rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) z.1 *
        S.sector E C (LocalFactors.reflectA z).1 (LocalFactors.reflectA z).2 := by
  rcases z with ⟨s, w⟩
  let b := rationalIncompleteReflectionFactor I E representative Q (-F.eigenvalue (twistAt E representative)) s
  let f := ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C)
  obtain ⟨T, hT⟩ := S.cleared_eq_column_on_strip F hdiv E C
  have hleft : Differentiable ℂ (fun v : ℂ => S.cleared E C (s, v)) :=
    (S.entire E C).comp (by fun_prop)
  have hright : Differentiable ℂ (fun v : ℂ => b * S.cleared E C (LocalFactors.reflectA (s, v))) := by
    unfold LocalFactors.reflectA
    exact ((S.entire E C).comp (by fun_prop)).const_mul b
  let w₀ : ℂ := ((T + 3 : ℝ) : ℂ)
  have hw₀ : T + 2 < w₀.re := by norm_num [w₀]
  have hnear : (fun v : ℂ => S.cleared E C (s, v)) =ᶠ[𝓝 w₀]
      (fun v : ℂ => b * S.cleared E C (LocalFactors.reflectA (s, v))) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hw₀] with v hv
    change T + 2 < v.re at hv
    let z' := LocalFactors.reflectA (s, v)
    have hs₀ : 0 < s.re := hs
    have hs₁ : s.re < 1 := hs'
    have hs'₀ : 0 < z'.1.re := by simp [z', LocalFactors.reflectA]; linarith
    have hs'₁ : z'.1.re < 1 := by simp [z', LocalFactors.reflectA]; linarith
    have hv' : T < z'.2.re := by
      have he : z'.2.re = v.re + 2 * s.re - 1 := by
        norm_num [z', LocalFactors.reflectA, Complex.mul_re]
      rw [he]
      linarith
    have he : f (s, v) = b * f z' :=
      (F.ellipticSector_reflectA_germ hHasse I.dirichletInputs E C representative Q hClass
        (s, v) (by change -(1 / 2 : ℝ) < s.re; linarith) hs₁).eq_of_nhds
    change S.cleared E C (s, v) = b * S.cleared E C z'
    calc
      _ = LocalFactors.polarFactor (s, v) * f (s, v) := hT s v hs₀ hs₁ (by linarith)
      _ = b * (LocalFactors.polarFactor z' * f z') := by
        rw [he, show LocalFactors.polarFactor z' = LocalFactors.polarFactor (s, v) from
          LocalFactors.polarFactor_A (s, v)]
        ring
      _ = _ := congrArg (b * ·) (by simpa only [Prod.mk.eta] using (hT z'.1 z'.2 hs'₀ hs'₁ hv').symm)
  have he := (hleft.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
    (hright.differentiableOn.analyticOnNhd isOpen_univ) isPreconnected_univ (mem_univ w₀) hnear
    (mem_univ w)
  change S.cleared E C (s, w) = b * S.cleared E C (LocalFactors.reflectA (s, w)) at he
  have hz' : LocalFactors.polarFactor (LocalFactors.reflectA (s, w)) ≠ 0 := by
    rwa [LocalFactors.polarFactor_A]
  rw [S.cleared_eq E C (s, w) hz, S.cleared_eq E C (LocalFactors.reflectA (s, w)) hz',
    LocalFactors.polarFactor_A, mul_left_comm b] at he
  exact mul_left_cancel₀ hz he

/-- On the center of the first reflection the archimedean and omitted
Euler ratios are both one. -/
theorem rationalIncompleteReflectionFactor_center (I : CurveInvariants) (E : RationalCurve)
    (d : ℤ) (Q : ℕ) (ε : ℂ) (hHasse : FiniteFieldHasseBound) :
    rationalIncompleteReflectionFactor I E d Q ε (1 / 2) = ε := by
  have hΓ : ellipticGammaFactor (1 / 2 : ℂ) ≠ 0 :=
    ellipticGammaFactor_ne_zero (by norm_num [Complex.div_ofNat_re])
  have hO := rationalOmittedPolynomialProduct_ne_zero_of_hasse hHasse (twistAt E d)
    (2 * I.conductor E) (z := 1) (by norm_num)
  unfold rationalIncompleteReflectionFactor
  rw [sub_self, cpow_zero, one_mul, show (1 - 1 / 2 : ℂ) = 1 / 2 by ring,
    div_self hΓ, mul_one, show (1 / 2 + 1 / 2 : ℂ) = 1 by ring, div_self hO, mul_one]

set_option maxHeartbeats 500000 in
/-- The actual first-reflection multiplier is continuous at the center. -/
theorem rationalIncompleteReflectionFactor_continuousAt_center (I : CurveInvariants)
    (E : RationalCurve) (d : ℤ) (Q : ℕ) (ε : ℂ) (hQ : Q ≠ 0) (hHasse : FiniteFieldHasseBound) :
    ContinuousAt (rationalIncompleteReflectionFactor I E d Q ε) (1 / 2 : ℂ) := by
  have hΓ₀ : ellipticGammaFactor (1 / 2 : ℂ) ≠ 0 :=
    ellipticGammaFactor_ne_zero (by norm_num [Complex.div_ofNat_re])
  have hΓ₁ : ContinuousAt Gammaℂ (1 : ℂ) := by
    have h : ContinuousAt (fun s => (Gammaℂ s)⁻¹) (1 : ℂ) :=
      differentiable_Gammaℂ_inv.continuous.continuousAt
    have hinv := h.inv₀ (by simp [Real.pi_ne_zero])
    change ContinuousAt (fun s : ℂ => ((Gammaℂ s)⁻¹)⁻¹) (1 : ℂ) at hinv
    simpa only [inv_inv] using hinv
  have hΓ : ContinuousAt ellipticGammaFactor (1 / 2 : ℂ) := by
    unfold ellipticGammaFactor
    have hc : ContinuousAt (fun s : ℂ => s + 1 / 2) (1 / 2) := continuousAt_id.add continuousAt_const
    exact (hΓ₁.comp_of_eq hc (by ring : (1 / 2 + 1 / 2 : ℂ) = 1)).div_const 2
  let O := rationalOmittedPolynomialProduct (twistAt E d) (2 * I.conductor E)
  have hO : Continuous O := (rationalOmittedPolynomialProduct_differentiable _ _).continuous
  have hO₀ : O (1 : ℂ) ≠ 0 :=
    rationalOmittedPolynomialProduct_ne_zero_of_hasse hHasse (twistAt E d)
      (2 * I.conductor E) (by norm_num)
  have hreflect : (1 - 1 / 2 : ℂ) = 1 / 2 := by ring
  have hShift : ContinuousAt (fun s : ℂ => s + 1 / 2) (1 / 2) := by fun_prop
  have hReflect : ContinuousAt (fun s : ℂ => 1 - s) (1 / 2) := by fun_prop
  have hReflectShift : ContinuousAt (fun s : ℂ => 1 - s + 1 / 2) (1 / 2) := by fun_prop
  have hpow : ContinuousAt (fun s : ℂ => (Q : ℂ) ^ (1 / 2 - s)) (1 / 2) :=
    (continuousAt_const_cpow (Nat.cast_ne_zero.mpr hQ)).comp (by fun_prop)
  unfold rationalIncompleteReflectionFactor
  refine ((hpow.mul continuousAt_const).mul ((hΓ.comp_of_eq hReflect hreflect).div hΓ hΓ₀)).mul ?_
  exact (hO.continuousAt.comp hShift).div (hO.continuousAt.comp hReflectShift)
    (by rw [hreflect, show (1 / 2 + 1 / 2 : ℂ) = 1 by ring]; exact hO₀)

end

end AbcLFunctions
