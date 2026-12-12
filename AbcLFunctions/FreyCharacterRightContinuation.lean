import AbcLFunctions.FreyCharacterRightMoment
import AbcLFunctions.CharacterRowReflection
import AbcLFunctions.PaperMain

namespace AbcLFunctions
open DirichletSide Set Filter Continuation
open scoped Topology
noncomputable section

private theorem central_character_far_right {I : CurveInvariants} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) (H : ℂ × ℂ → ℂ) (hH : Differentiable ℂ H)
    (hRight : ∀ s w : ℂ, 17 < s.re → 17 < w.re →
      H (s,w) = LocalFactors.polarFactor (s,w) * curveCharacterRows E s w ψ ξ) :
    ∃ B : ℝ, ∀ w : ℂ, B < w.re → H (1/2,w) = LocalFactors.polarFactor (1/2,w) *
      ∑' r, characterEllipticTerm I.dirichletInputs E (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E))) r (1/2,w) := by
  let χ := squareClassDirichletCharacter ξ
  let weight (n : ℕ) := squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E))
  let f (z : ℂ × ℂ) := ∑' r, characterEllipticTerm I.dirichletInputs E (characterTwistParameter χ) weight r z
  have hn : characterTwistParameter χ ≠ 0 := Int.natAbs_ne_zero.mp (by
    rw [characterTwistParameter_natAbs]; exact (squarefree_squarefreePart _).ne_zero)
  obtain ⟨σ,han,_⟩ := characterElliptic_analytic_and_growth F hdiv I.dirichletInputs E hn weight
    (fun n => (squareClassDirichletCharacter ψ).norm_le_one _) (A := 21) (by norm_num)
  refine ⟨max σ 17,fun w hw => ?_⟩
  let U : Set ℂ := {s | (-21 : ℝ) < s.re} ∩ {s | s.re < 21}
  have hpre : IsPreconnected U := ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _)).isPreconnected
  have hP : Differentiable ℂ LocalFactors.polarFactor := by
    unfold LocalFactors.polarFactor LocalFactors.polarCoordinate; fun_prop
  have hR : AnalyticOnNhd ℂ (fun s : ℂ => LocalFactors.polarFactor (s,w)*f (s,w)) U := by
    intro s hs
    have hm : (s,w) ∈ tube {p : ℝ × ℝ | |p.1+1/2| < 21 ∧ σ < p.2+1/2} := by
      change |s.re-1/2+1/2| < 21 ∧ σ < w.re-1/2+1/2
      simp only [sub_add_cancel]
      exact ⟨abs_lt.mpr hs,(le_max_left _ _).trans_lt hw⟩
    have hpair : AnalyticAt ℂ (fun x : ℂ => (x,w)) s := analyticAt_id.prod analyticAt_const
    have hp : Differentiable ℂ (fun x : ℂ => LocalFactors.polarFactor (x,w)) := hP.comp (by fun_prop)
    have hf : AnalyticAt ℂ f (s,w) := han _ hm
    exact (hp.analyticAt s).mul (hf.comp_of_eq (f := fun x : ℂ => (x,w)) hpair rfl)
  have hL : AnalyticOnNhd ℂ (fun s : ℂ => H (s,w)) U := fun s _ =>
    (show Differentiable ℂ (fun x : ℂ => H (x,w)) from hH.comp (by fun_prop)).analyticAt s
  have hU : (18:ℂ) ∈ U := by constructor <;> norm_num
  have hnear : (fun s : ℂ => H (s,w)) =ᶠ[𝓝 18] (fun s => LocalFactors.polarFactor (s,w)*f (s,w)) := by
    have hopen : IsOpen {s : ℂ | 17 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (18:ℂ) ∈ {s : ℂ | 17 < s.re} by change 17 < (18:ℂ).re; norm_num)] with s hs
    have hw' := (le_max_right σ 17).trans_lt hw
    have hs' : 17 < s.re := hs
    rw [hRight s w hs hw',curveCharacterRows_eq_columns E hN hs'.le (by linarith)]
    apply congrArg (fun v : ℂ => LocalFactors.polarFactor (s,w) * v)
    apply tsum_congr
    intro r
    exact (characterEllipticTerm_eq_characterColumnTerm I.dirichletInputs E _ _
      (squareClassDirichletCharacter_isQuadratic ξ) (fun n => (coprime_residueClassModulus_iff E n).mpr)
      (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN) r (s,w) (by dsimp; linarith)).symm
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR hpre hU hnear
    (show (1/2:ℂ) ∈ U by constructor <;> norm_num)

/-- For any regularization of the character row specified on the initial
domain, its central continuation agrees with the series on any half-plane of absolute convergence. -/
theorem character_right_continuation_eq_of_summable (F : TateLevelFrickeForms)
    (E : RationalCurve) {σ : ℝ}
    (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants E))
    (H : ℂ × ℂ → ℂ) (hH : Differentiable ℂ H)
    (hRight : ∀ s w : ℂ, 17 < s.re → 17 < w.re →
      H (s,w) = LocalFactors.polarFactor (s,w) * curveCharacterRows E s w ψ ξ)
    (hsum : ∀ y : ℝ, σ < y → Summable (fun r =>
      characterEllipticTerm F.bsdInvariants.dirichletInputs E
        (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants E)))
        r (1/2,(y:ℂ))))
    {w : ℂ} (hw : σ < w.re) :
    H (1/2,w) = LocalFactors.polarFactor (1/2,w) *
      ∑' r, characterEllipticTerm F.bsdInvariants.dirichletInputs E
        (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants E)))
        r (1/2,w) := by
  let χ := squareClassDirichletCharacter ξ
  let weight (n : ℕ) := squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants E))
  let a := characterEllipticTerm F.bsdInvariants.dirichletInputs E (characterTwistParameter χ) weight
  let coeff (n : ℕ) := a n (1/2,0)
  have hterm (n : ℕ) (q : ℂ) : LSeries.term coeff q n = a n (1/2,q) := by
    by_cases hn : n = 0
    · simp [hn,LSeries.term,a,characterEllipticTerm]
    · by_cases hc : n.Coprime (2*F.bsdInvariants.conductor E)
      · simp only [LSeries.term,coeff,a,characterEllipticTerm,ite_eq_right hn,
          ite_eq_left (And.intro hn hc),Complex.cpow_zero,div_one]
      · simp [LSeries.term,coeff,a,characterEllipticTerm,hn,hc]
  have hseries (q : ℂ) : LSeries coeff q = ∑' n, a n (1/2,q) := tsum_congr (fun n => hterm n q)
  have hab := LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (f := coeff) (x := σ) (fun y hy => by
    exact (hsum y hy).congr (fun n => (hterm n _).symm))
  obtain ⟨B,hfar⟩ := central_character_far_right F.bsdFrickeForms curveAlgorithmicConductor_dvd_leastIntegralDiscriminant
    E (F.conductor_dvd_twice E) ψ ξ H hH hRight
  let U : Set ℂ := {q | σ < q.re}
  let anchor : ℝ := max B σ + 1
  have ha : (anchor:ℂ) ∈ U := (le_max_right B σ).trans_lt (lt_add_one _)
  have han : AnalyticOnNhd ℂ (fun q : ℂ => LocalFactors.polarFactor (1/2,q)*LSeries coeff q) U := by
    intro q hq
    have hP : Differentiable ℂ (fun q : ℂ => LocalFactors.polarFactor (1/2,q)) := by
      unfold LocalFactors.polarFactor LocalFactors.polarCoordinate; fun_prop
    exact (hP.analyticAt q).mul (LSeries_analyticOnNhd _ _ (hab.trans_lt (by exact_mod_cast (show σ < q.re from hq))))
  have hL : AnalyticOnNhd ℂ (fun q : ℂ => H (1/2,q)) U := fun q _ =>
    (show Differentiable ℂ (fun x : ℂ => H (1/2,x)) from hH.comp (by fun_prop)).analyticAt q
  have he : (fun q : ℂ => H (1/2,q)) =ᶠ[𝓝 (anchor:ℂ)] (fun q => LocalFactors.polarFactor (1/2,q)*LSeries coeff q) := by
    have hopen : IsOpen {q : ℂ | B < q.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (anchor:ℂ) ∈ {q : ℂ | B < q.re} from (le_max_left B σ).trans_lt (lt_add_one _))] with q hq
    rw [hseries]
    exact hfar q hq
  rw [← hseries]
  exact hL.eqOn_of_preconnected_of_eventuallyEq han (convex_halfSpace_re_gt _).isPreconnected ha he hw

/-- The Frey specialization on the half-plane of abscissa one. -/
theorem frey_character_right_continuation_eq_of_summable (F : TateLevelFrickeForms)
    (t : AbcTriple)
    (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
    (H : ℂ × ℂ → ℂ) (hH : Differentiable ℂ H)
    (hRight : ∀ s w : ℂ, 17 < s.re → 17 < w.re →
      H (s,w) = LocalFactors.polarFactor (s,w) * curveCharacterRows (freyCurve t) s w ψ ξ)
    (hsum : ∀ y : ℝ, 1 < y → Summable (fun r =>
      characterEllipticTerm F.bsdInvariants.dirichletInputs (freyCurve t)
        (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants (freyCurve t))))
        r (1/2,(y:ℂ))))
    {w : ℂ} (hw : 1 < w.re) :
    H (1/2,w) = LocalFactors.polarFactor (1/2,w) *
      ∑' r, characterEllipticTerm F.bsdInvariants.dirichletInputs (freyCurve t)
        (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants (freyCurve t))))
        r (1/2,w) :=
  character_right_continuation_eq_of_summable F (freyCurve t) ψ ξ H hH hRight hsum hw

/-- For any regularization of the character row specified on the initial
domain, its central continuation agrees with the elliptic series on Re w > 1. -/
theorem frey_character_right_continuation_eq (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) (t : AbcTriple)
    (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
    (H : ℂ × ℂ → ℂ) (hH : Differentiable ℂ H)
    (hRight : ∀ s w : ℂ, 17 < s.re → 17 < w.re →
      H (s,w) = LocalFactors.polarFactor (s,w) * curveCharacterRows (freyCurve t) s w ψ ξ)
    {w : ℂ} (hw : 1 < w.re) :
    H (1/2,w) = LocalFactors.polarFactor (1/2,w) *
      ∑' r, characterEllipticTerm F.bsdInvariants.dirichletInputs (freyCurve t)
        (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants (freyCurve t))))
        r (1/2,w) := by
  apply frey_character_right_continuation_eq_of_summable F t ψ ξ H hH hRight _ hw
  intro y hy
  obtain ⟨_,_,hh⟩ := frey_character_right_series F HB (ρ := y-1) (ε := 1) (by linarith) zero_lt_one
  exact (hh t (squareClassDirichletCharacter ξ) _ (fun n => (squareClassDirichletCharacter ψ).norm_le_one _) (y:ℂ)
    (by change 1+(y-1) ≤ y; linarith)).1.of_norm

/-- Absolute first-moment majorant uniform over the rows and positive distance
from the line of abscissa one. -/
def TateLevelFrickeForms.CharacterSeriesBound (F : TateLevelFrickeForms) (e : ℝ) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
    (ξ : DirichletCharacter ℂ (residueClassModulus F.bsdInvariants (freyCurve t)))
    (weight : ℕ → ℂ), (∀ n, ‖weight n‖ ≤ 1) → ∀ w : ℂ, 1+ρ ≤ w.re →
      let a r := characterEllipticTerm F.bsdInvariants.dirichletInputs (freyCurve t)
        (characterTwistParameter ξ) weight r (1/2,w)
      Summable (fun r => ‖a r‖) ∧
        ∑' r, ‖a r‖ ≤ B*(curveAlgorithmicConductor (freyCurve t):ℝ)^e

/-- The general character right boundary of §4.2 for the meromorphic
function represented by its entire polar regularization. -/
theorem frey_character_right_continuation_bound_of_series (F : TateLevelFrickeForms)
    {e : ℝ} (hSeries : F.CharacterSeriesBound e) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
      (H : ℂ × ℂ → ℂ), Differentiable ℂ H →
      (∀ s w : ℂ, 17 < s.re → 17 < w.re → H (s,w) =
        LocalFactors.polarFactor (s,w)*curveCharacterRows (freyCurve t) s w ψ ξ) →
      ∀ w : ℂ, 1+ρ ≤ w.re →
        ‖H (1/2,w)/LocalFactors.polarFactor (1/2,w)‖ ≤
          B*(curveAlgorithmicConductor (freyCurve t):ℝ)^e := by
  obtain ⟨B,hB,hs⟩ := hSeries ρ hρ
  refine ⟨B,hB,fun t ψ ξ H hH hr w hw => ?_⟩
  have hw' : 1 < w.re := by linarith
  have hn : w ≠ 0 := fun h => by norm_num [h] at hw'
  have ho : 1-w ≠ 0 := sub_ne_zero.mpr (fun h => by simp [← h] at hw')
  have hp : LocalFactors.polarFactor (1/2,w) ≠ 0 := by
    have he : LocalFactors.polarFactor (1/2,w) = (w*(1-w))^2 := by
      unfold LocalFactors.polarFactor LocalFactors.polarCoordinate; dsimp; ring
    rw [he]
    exact pow_ne_zero _ (mul_ne_zero hn ho)
  have hsum (y : ℝ) (hy : 1 < y) := (hSeries (y-1) (by linarith)).choose_spec.2 t (squareClassDirichletCharacter ξ)
    (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants (freyCurve t))))
    (fun n => (squareClassDirichletCharacter ψ).norm_le_one _) (y:ℂ) (by change 1+(y-1) ≤ y; linarith)
  rw [frey_character_right_continuation_eq_of_summable F t ψ ξ H hH hr
    (fun y hy => (hsum y hy).1.of_norm) hw',mul_div_cancel_left₀ _ hp]
  obtain ⟨ha,hb⟩ := hs t (squareClassDirichletCharacter ξ)
    (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus F.bsdInvariants (freyCurve t))))
    (fun n => (squareClassDirichletCharacter ψ).norm_le_one _) w hw
  exact (norm_tsum_le_tsum_norm ha).trans hb

/-- The general character right boundary of §4.2 for the meromorphic
function represented by its entire polar regularization. -/
theorem frey_character_right_continuation_bound (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
      (H : ℂ × ℂ → ℂ), Differentiable ℂ H →
      (∀ s w : ℂ, 17 < s.re → 17 < w.re → H (s,w) =
        LocalFactors.polarFactor (s,w)*curveCharacterRows (freyCurve t) s w ψ ξ) →
      ∀ w : ℂ, 1+ρ ≤ w.re →
        ‖H (1/2,w)/LocalFactors.polarFactor (1/2,w)‖ ≤
          B*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/2+ε) :=
  frey_character_right_continuation_bound_of_series F
    (fun _ h => frey_character_right_series F HB h hε) hρ

local instance {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

/-- The vector regularization selected in the construction of the paper's signed sectors. -/
def TateLevelFrickeForms.paperCharacterRegularization (F : TateLevelFrickeForms) (E : RationalCurve) :
    ℂ × ℂ → CurveCharacterVector F.bsdInvariants E :=
  (exists_curveCharacterContinuation_of_classData F.bsdFrickeForms finiteFieldHasseBound
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E (F.conductor_dvd_twice E)
    ((LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist).ellipticClassData
      (F := F) E)).choose

theorem TateLevelFrickeForms.paper_character_right_of_series (F : TateLevelFrickeForms)
    {e : ℝ} (hSeries : F.CharacterSeriesBound e) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
      (w : ℂ), 1+ρ ≤ w.re →
        ‖F.paperCharacterRegularization (freyCurve t) (1/2,w) ψ ξ / LocalFactors.polarFactor (1/2,w)‖ ≤
          B*(curveAlgorithmicConductor (freyCurve t):ℝ)^e := by
  obtain ⟨B,hB,hh⟩ := frey_character_right_continuation_bound_of_series F hSeries hρ
  refine ⟨B,hB,fun t ψ ξ => ?_⟩
  let E := freyCurve t
  have h := (exists_curveCharacterContinuation_of_classData F.bsdFrickeForms finiteFieldHasseBound
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E (F.conductor_dvd_twice E)
    ((LocalTwistClassData.ofCoprimeNormalizedFrickeTwist F F.coprimeNormalizedFrickeTwist).ellipticClassData
      (F := F) E)).choose_spec
  apply hh t ψ ξ (fun z => F.paperCharacterRegularization E z ψ ξ)
  · exact differentiable_pi.mp (differentiable_pi.mp h.1 ψ) ξ
  · intro s w hs hw
    exact congrArg (fun v : CurveCharacterVector F.bsdInvariants E => v ψ ξ) (h.2.2 s w hs hw)

theorem TateLevelFrickeForms.paper_character_right_of_large_sieve (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ (t : AbcTriple)
      (ψ ξ : ProjectionChar (CurveResidueClasses F.bsdInvariants (freyCurve t)))
      (w : ℂ), 1+ρ ≤ w.re →
        ‖F.paperCharacterRegularization (freyCurve t) (1/2,w) ψ ξ / LocalFactors.polarFactor (1/2,w)‖ ≤
          B*(curveAlgorithmicConductor (freyCurve t):ℝ)^(1/2+ε) :=
  F.paper_character_right_of_series (fun _ h => frey_character_right_series F HB h hε) hρ

end
end AbcLFunctions
