import AbcLFunctions.CharacterInitialTubes
import AbcLFunctions.CharacterRightRegion
import AbcLFunctions.CharacterEllipticTube
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The actual two-character series on the three initial tubes of Lemma 2.1. -/

namespace AbcLFunctions.DirichletSide

open Set Filter Continuation
open scoped BigOperators Topology
open Classical

noncomputable section

local instance characterFamilyFiniteAdditive {G : Type*} [Fintype G] : Finite (Additive G) :=
  Finite.of_fintype G

local instance characterFamilyFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

private abbrev CharacterPair (I : CurveInvariants) (E : RationalCurve) :=
  ProjectionChar (CurveResidueClasses I E) → ProjectionChar (CurveResidueClasses I E) → ℂ

private theorem tubeGrowth_pi {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    {U : Set (ℝ × ℝ)} {f : ι → ℂ × ℂ → V} (h : ∀ i, TubePolynomialGrowth (f i) U) :
    TubePolynomialGrowth (fun z i => f i z) U := by
  intro K hK hKU
  choose C hC k hbound using fun i => h i K hK hKU
  let D := ∑ i, C i
  let n := Finset.univ.sup k
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hC i
  refine ⟨D, hD, n, fun z hz => (pi_norm_le_iff_of_nonneg (by positivity)).2 (fun i => ?_)⟩
  exact (hbound i z hz).trans (mul_le_mul
    (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i))
    (pow_le_pow_right₀ (by simp) (Finset.le_sup (Finset.mem_univ i))) (by positivity) hD)

private theorem tubeGrowth_sum {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V]
    {U : Set (ℝ × ℝ)} {f : ι → ℂ × ℂ → V} (h : ∀ i, TubePolynomialGrowth (f i) U) :
    TubePolynomialGrowth (fun z => ∑ i, f i z) U := by
  intro K hK hKU
  choose C hC k hbound using fun i => h i K hK hKU
  let D := ∑ i, C i
  let n := Finset.univ.sup k
  refine ⟨D, Finset.sum_nonneg (fun i _ => hC i), n, fun z hz => ?_⟩
  dsimp only [D]
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (hbound i z hz).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Finset.le_sup (Finset.mem_univ i))) (hC i)))

private theorem tubeGrowth_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {U : Set (ℝ × ℝ)} {p : ℂ × ℂ → ℂ} {f : ℂ × ℂ → V}
    (hp : TubePolynomialGrowth p U) (hf : TubePolynomialGrowth f U) :
    TubePolynomialGrowth (fun z => p z • f z) U := by
  intro K hK hKU
  obtain ⟨C, hC, k, hp⟩ := hp K hK hKU
  obtain ⟨D, hD, n, hf⟩ := hf K hK hKU
  refine ⟨C * D, by positivity, k + n, fun z hz => ?_⟩
  rw [norm_smul, pow_add]
  exact (mul_le_mul (hp z hz) (hf z hz) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem tubeGrowth_of_bound {V : Type*} [Norm V] {f : ℂ × ℂ → V}
    (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (h : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖) ^ n)
    (U : Set (ℝ × ℝ)) : TubePolynomialGrowth f U :=
  fun _ _ _ => ⟨C, hC, n, fun z _ => h z⟩

private theorem tubeGrowth_const {V : Type*} [SeminormedAddCommGroup V] (v : V) (U : Set (ℝ × ℝ)) :
    TubePolynomialGrowth (fun _ => v) U :=
  tubeGrowth_of_bound ‖v‖ (norm_nonneg _) 0 (fun _ => by simp) U

private def rowClearing (z : ℂ × ℂ) : ℂ :=
  -z.2 * LocalFactors.polarCoordinate z * (1 - LocalFactors.polarCoordinate z)

private theorem rowClearing_mul (z : ℂ × ℂ) :
    rowClearing z * (z.2 - 1) = LocalFactors.polarFactor z := by
  unfold rowClearing LocalFactors.polarFactor
  ring

private theorem polarBounds (z : ℂ × ℂ) :
    ‖LocalFactors.polarCoordinate z‖ ≤ 3 * (1 + ‖z‖) ∧
    ‖1 - LocalFactors.polarCoordinate z‖ ≤ 3 * (1 + ‖z‖) := by
  have h (n : ℂ) : ‖2 * z.1 + z.2 - n‖ ≤ 3 * ‖z‖ + ‖n‖ := by
    calc
      _ ≤ ‖2 * z.1 + z.2‖ + ‖n‖ := norm_sub_le _ _
      _ ≤ ‖2 * z.1‖ + ‖z.2‖ + ‖n‖ := add_le_add_left (norm_add_le _ _) _
      _ ≤ _ := by rw [norm_mul]; norm_num; linarith [norm_fst_le z, norm_snd_le z]
  have h₁ := h 1
  have h₂ := h 2
  norm_num at h₁ h₂
  constructor
  · unfold LocalFactors.polarCoordinate
    linarith
  · rw [show 1 - LocalFactors.polarCoordinate z = -(2 * z.1 + z.2 - 2) by unfold LocalFactors.polarCoordinate; ring,
      norm_neg]
    linarith

private theorem polarFactor_growth (U : Set (ℝ × ℝ)) : TubePolynomialGrowth LocalFactors.polarFactor U := by
  refine tubeGrowth_of_bound 9 (by norm_num) 4 (fun z => ?_) U
  obtain ⟨h₁,h₂⟩ := polarBounds z
  have hw : ‖z.2‖ ≤ 1 + ‖z‖ := (norm_snd_le z).trans (by linarith)
  have hw' : ‖1 - z.2‖ ≤ 1 + ‖z‖ := (norm_sub_le _ _).trans (by rw [norm_one]; gcongr; exact norm_snd_le z)
  unfold LocalFactors.polarFactor
  simp only [norm_mul]
  calc
    _ ≤ (1 + ‖z‖) * (1 + ‖z‖) * (3 * (1 + ‖z‖)) * (3 * (1 + ‖z‖)) := by gcongr
    _ = _ := by ring

private theorem rowClearing_growth (U : Set (ℝ × ℝ)) : TubePolynomialGrowth rowClearing U := by
  refine tubeGrowth_of_bound 9 (by norm_num) 3 (fun z => ?_) U
  obtain ⟨h₁,h₂⟩ := polarBounds z
  have hw : ‖z.2‖ ≤ 1 + ‖z‖ := (norm_snd_le z).trans (by linarith)
  unfold rowClearing
  simp only [norm_mul, norm_neg]
  calc
    _ ≤ (1 + ‖z‖) * (3 * (1 + ‖z‖)) * (3 * (1 + ‖z‖)) := by gcongr
    _ = _ := by ring

private theorem polarFactor_analytic : Differentiable ℂ LocalFactors.polarFactor := by
  unfold LocalFactors.polarFactor LocalFactors.polarCoordinate
  fun_prop

private theorem rowClearing_analytic : Differentiable ℂ rowClearing := by
  unfold rowClearing LocalFactors.polarCoordinate
  fun_prop

section Matrix

variable {G : Type*} [CommGroup G] [Fintype G] [Fintype (ProjectionChar G)]

private abbrev Vector (G : Type*) [CommGroup G] := ProjectionChar G → ProjectionChar G → ℂ

private def rowPermutation (ψ : ProjectionChar G) (C : G) (η : ProjectionChar G) :
    Vector G →L[ℂ] Vector G :=
  LinearMap.toContinuousLinearMap
    { toFun u ψ' ξ := if ψ' = ψ then η (Additive.ofMul C) * u ψ (ξ + η) else 0
      map_add' u v := by
        funext ψ' ξ
        by_cases h : ψ' = ψ <;> simp [h, mul_add]
      map_smul' c u := by
        funext ψ' ξ
        by_cases h : ψ' = ψ
        · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
        · simp [h] }

omit [Fintype G] in
private theorem rowPermutation_apply (ψ : ProjectionChar G) (C : G) (η : ProjectionChar G)
    (u : Vector G) (ψ' ξ : ProjectionChar G) :
    rowPermutation ψ C η u ψ' ξ = if ψ' = ψ then η (Additive.ofMul C) * u ψ (ξ + η) else 0 := rfl

/-- The finite `(b)`-matrix acting as a continuous linear map. -/
def wReflectionMatrixCLM (A : ProjectionChar G → G → ℂ) : Vector G →L[ℂ] Vector G :=
  (Fintype.card G : ℂ)⁻¹ • ∑ ψ : ProjectionChar G, ∑ C : G, ∑ η : ProjectionChar G,
    A ψ C • rowPermutation ψ C η

theorem wReflectionMatrixCLM_apply (A : ProjectionChar G → G → ℂ) (u : Vector G) :
    wReflectionMatrixCLM A u = wReflectionMatrix A u := by
  funext ψ ξ
  classical
  simp only [wReflectionMatrixCLM, smul_apply, sum_apply,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, wReflectionMatrix]
  congr 1
  rw [Finset.sum_eq_single ψ]
  · simp only [rowPermutation_apply, ite_true, mul_assoc]
    apply Finset.sum_congr rfl
    intro C _
    exact congrArg (fun F : Fintype (ProjectionChar G) =>
      ∑ η ∈ @Finset.univ _ F, A ψ C * (η (Additive.ofMul C) * u ψ (ξ + η)))
      (Subsingleton.elim _ _)
  · intro η _ hη
    have hn : ψ ≠ η := Ne.symm hη
    simp [rowPermutation_apply, hn]
  · simp

private theorem wReflectionMatrixCLM_analytic {U : Set ℂ}
    {A : ProjectionChar G → G → ℂ → ℂ} (hA : ∀ ψ C, AnalyticOnNhd ℂ (A ψ C) U) :
    AnalyticOnNhd ℂ (fun w => wReflectionMatrixCLM (fun ψ C => A ψ C w)) U := by
  have h : AnalyticOnNhd ℂ (fun w => ∑ ψ : ProjectionChar G, ∑ C : G, ∑ η : ProjectionChar G,
      A ψ C w • rowPermutation ψ C η) U := by
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun ψ _ => ?_
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun C _ => ?_
    refine Finset.analyticOnNhd_fun_sum Finset.univ fun η _ => ?_
    exact (hA ψ C).smul analyticOnNhd_const
  show AnalyticOnNhd ℂ (((Fintype.card G : ℂ)⁻¹) • fun w => ∑ ψ : ProjectionChar G,
    ∑ C : G, ∑ η : ProjectionChar G, A ψ C w • rowPermutation ψ C η) U
  exact h.const_smul

set_option maxHeartbeats 800000 in
private theorem wReflectionMatrixCLM_growth {U : Set (ℝ × ℝ)}
    {A : ProjectionChar G → G → ℂ × ℂ → ℂ} (hA : ∀ ψ C, TubePolynomialGrowth (A ψ C) U) :
    TubePolynomialGrowth (fun z => wReflectionMatrixCLM (fun ψ C => A ψ C z)) U := by
  have h₁ (ψ : ProjectionChar G) (C : G) (η : ProjectionChar G) :
      TubePolynomialGrowth (fun z => A ψ C z • rowPermutation ψ C η) U :=
    tubeGrowth_smul (hA ψ C) (tubeGrowth_const (rowPermutation ψ C η) U)
  have h₂ (ψ : ProjectionChar G) (C : G) :
      TubePolynomialGrowth (fun z => ∑ η, A ψ C z • rowPermutation ψ C η) U :=
    tubeGrowth_sum (h₁ ψ C)
  have h₃ (ψ : ProjectionChar G) :
      TubePolynomialGrowth (fun z => ∑ C, ∑ η, A ψ C z • rowPermutation ψ C η) U :=
    tubeGrowth_sum (h₂ ψ)
  have h₄ : TubePolynomialGrowth (fun z => ∑ ψ, ∑ C, ∑ η, A ψ C z • rowPermutation ψ C η) U :=
    tubeGrowth_sum h₃
  exact tubeGrowth_smul (tubeGrowth_const ((Fintype.card G : ℂ)⁻¹) U) h₄

end Matrix

private theorem tubeGrowth_mono {V : Type*} [Norm V] {U W : Set (ℝ × ℝ)} {f : ℂ × ℂ → V}
    (h : TubePolynomialGrowth f U) (hw : W ⊆ U) : TubePolynomialGrowth f W :=
  fun K hK hKW => h K hK (hKW.trans hw)

private theorem rightBase_eq : Continuation.characterRightBase = DirichletSide.characterRightBase := by
  ext p
  change (17 - 1 / 2 < p.1 ∧ 17 - 1 / 2 < p.2) ↔ (17 < p.1 + 1 / 2 ∧ 17 < p.2 + 1 / 2)
  constructor <;> rintro ⟨h₁,h₂⟩ <;> exact ⟨by linarith, by linarith⟩

private theorem ellipticBase_subset {A W σ : ℝ} (hσ : σ ≤ W) :
    characterEllipticBase A W ⊆ {p : ℝ × ℝ | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2} := by
  intro p hp
  change (-A - 1 / 2 < p.1 ∧ p.1 < A - 1 / 2) ∧ W - 1 / 2 < p.2 at hp
  exact ⟨abs_lt.mpr ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2]⟩

private theorem dirichletBase_subset (A S : ℝ) (hS : 6 * A + 20 ≤ S) :
    characterDirichletBase A S ⊆ {p : ℝ × ℝ | 6 * A + 20 < p.1 + 1 / 2 ∧ |p.2 + 1 / 2| < A} := by
  intro p hp
  change S - 1 / 2 < p.1 ∧ (-A - 1 / 2 < p.2 ∧ p.2 < A - 1 / 2) at hp
  exact ⟨by linarith [hp.1], abs_lt.mpr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

private theorem ellipticVector_analytic_and_growth {I : CurveInvariants} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (E : RationalCurve)
    (elliptic : ℂ × ℂ → CharacterPair I E) (hElliptic : ∀ z ψ ξ, elliptic z ψ ξ =
      ∑' r, characterEllipticTerm I.dirichletInputs E (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E))) r z)
    (A : ℝ) (hA : 0 ≤ A) :
    ∃ W : ℝ, A ≤ W ∧ AnalyticOnNhd ℂ elliptic (tube (characterEllipticBase A W)) ∧
      TubePolynomialGrowth elliptic (characterEllipticBase A W) := by
  let C := ProjectionChar (CurveResidueClasses I E)
  have hEntry (ψ ξ : C) : ∃ σ : ℝ,
      AnalyticOnNhd ℂ (fun z => elliptic z ψ ξ) (tube {p : ℝ × ℝ | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2}) ∧
      TubePolynomialGrowth (fun z => elliptic z ψ ξ) {p : ℝ × ℝ | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2} := by
    have hn : characterTwistParameter (squareClassDirichletCharacter ξ) ≠ 0 := by
      intro h
      have he := characterTwistParameter_natAbs (squareClassDirichletCharacter ξ)
      rw [h, Int.natAbs_zero] at he
      exact (squarefree_squarefreePart _).ne_zero he.symm
    obtain ⟨σ, hσ, hg⟩ := characterElliptic_analytic_and_growth F hdiv I.dirichletInputs E hn
      (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E)))
      (fun n => (squareClassDirichletCharacter ψ).norm_le_one _) hA
    exact ⟨σ, by simpa only [hElliptic] using hσ, by simpa only [hElliptic] using hg⟩
  choose σ hana hgrowth using hEntry
  let heights := Set.range (fun p : C × C => σ p.1 p.2)
  let W := max A (sSup heights)
  have hle (ψ ξ : C) : σ ψ ξ ≤ W := by
    have hb : BddAbove heights := (Set.finite_range _).bddAbove
    exact (le_csSup hb (show σ ψ ξ ∈ heights from ⟨(ψ,ξ), rfl⟩)).trans (le_max_right _ _)
  refine ⟨W, le_max_left _ _, ?_, ?_⟩
  · exact AnalyticOnNhd.pi fun ψ => AnalyticOnNhd.pi fun ξ =>
      (hana ψ ξ).mono (preimage_mono (ellipticBase_subset (hle ψ ξ)))
  · exact tubeGrowth_pi fun ψ => tubeGrowth_pi fun ξ =>
      tubeGrowth_mono (hgrowth ψ ξ) (ellipticBase_subset (hle ψ ξ))

private theorem dirichletVector_analytic_and_growth {I : CurveInvariants} (E : RationalCurve)
    (A S : ℝ) (hA : 0 ≤ A) (hS : 6 * A + 20 ≤ S) :
    ∃ G : ℂ × ℂ → CharacterPair I E, AnalyticOnNhd ℂ G (tube (characterDirichletBase A S)) ∧
      TubePolynomialGrowth G (characterDirichletBase A S) ∧
      ∀ z : ℂ × ℂ, z.2 ≠ 1 → G z = LocalFactors.polarFactor z • curveCharacterRows E z.1 z.2 := by
  choose G hGa hGb hGc using fun ψ ξ : ProjectionChar (CurveResidueClasses I E) =>
    curveCharacterRows_analytic_and_growth E ψ ξ hA
  let V := characterDirichletBase A S
  let g (z : ℂ × ℂ) : CharacterPair I E := fun ψ ξ => G ψ ξ z
  have ha : AnalyticOnNhd ℂ g (tube V) := AnalyticOnNhd.pi fun ψ => AnalyticOnNhd.pi fun ξ =>
    (hGa ψ ξ).mono (preimage_mono (dirichletBase_subset A S hS))
  have hb : TubePolynomialGrowth g V := tubeGrowth_pi fun ψ => tubeGrowth_pi fun ξ =>
    tubeGrowth_mono (hGb ψ ξ) (dirichletBase_subset A S hS)
  have hClearing : AnalyticOnNhd ℂ rowClearing (tube V) :=
    rowClearing_analytic.differentiableOn.analyticOnNhd_of_finiteDimensional
      (tube_open (characterDirichletBase_open A S))
  refine ⟨fun z => rowClearing z • g z,
    hClearing.smul ha,
    tubeGrowth_smul (rowClearing_growth V) hb, fun z hz => ?_⟩
  funext ψ ξ
  change rowClearing z * G ψ ξ z = LocalFactors.polarFactor z * curveCharacterRows E z.1 z.2 ψ ξ
  rw [hGc ψ ξ z hz, ← mul_assoc, rowClearing_mul]

def curveWReflectionCLM {I : CurveInvariants} (E : RationalCurve) (w : ℂ) :
    CharacterPair I E →L[ℂ] CharacterPair I E :=
  wReflectionMatrixCLM (fun ψ C => jacobiReflectionEntry (2 * I.conductor E).primeFactors ψ C w)

theorem curveWReflectionCLM_analytic {I : CurveInvariants} (E : RationalCurve) :
    AnalyticOnNhd ℂ (curveWReflectionCLM (I := I) E) {w | w.re < 3 / 4} := by
  apply wReflectionMatrixCLM_analytic
  intro ψ C
  exact (jacobiReflectionEntry_analytic _ (fun _ => Nat.prime_of_mem_primeFactors) ψ C).mono
    (fun w hw => (show w.re < 3 / 4 from hw).trans (by norm_num : (3 / 4 : ℝ) < 1))

theorem curveWReflectionCLM_growth {I : CurveInvariants} (E : RationalCurve) :
    TubePolynomialGrowth (fun z => curveWReflectionCLM (I := I) E z.2) Reflection.b.allowed := by
  apply wReflectionMatrixCLM_growth
  intro ψ C K hK hKU
  let u (p : ℝ × ℝ) := p.2 + 1 / 2
  have hu : Continuous u := by unfold u; fun_prop
  obtain ⟨a, ha⟩ := (hK.image hu).bddBelow
  obtain ⟨B, hB, k, hb⟩ := jacobiReflectionEntry_strip_bound (2 * I.conductor E).primeFactors
    (fun _ => Nat.prime_of_mem_primeFactors) ψ C (a := a) (b := 3 / 4) (by norm_num)
  refine ⟨B, hB, k, fun z hz => ?_⟩
  have hl : a ≤ z.2.re := ha ⟨centeredReal z, hz, by simp [u, centeredReal]⟩
  have hr : z.2.re ≤ 3 / 4 := by
    have h := hKU hz
    change z.2.re - 1 / 2 < 1 / 4 at h
    linarith
  exact (hb z.2 ⟨hl,hr⟩).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right ((Complex.abs_im_le_norm z.2).trans (norm_snd_le z)) 1) _) hB)

theorem curveCharacterRows_reflectCLM {I : CurveInvariants} (E : RationalCurve) {s w : ℂ}
    (h₀ : 0 < w.re) (h₁ : w.re < 1) (hs : 27 ≤ s.re) :
    curveCharacterRows (I := I) E s w = curveWReflectionCLM E w (curveCharacterRows E (s + w - 1 / 2) (1 - w)) := by
  rw [curveWReflectionCLM, wReflectionMatrixCLM_apply]
  funext ψ ξ
  exact curveCharacterRows_reflect E h₀ h₁ hs ψ ξ

/-- The actual two-character rows have a polynomially bounded entire regularization.
The elliptic matrix data are the first reflection on the specified actual columns. -/
theorem exists_curveCharacterContinuation_with_reflections {I : CurveInvariants} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (elliptic : ℂ × ℂ → CharacterPair I E) (hElliptic : ∀ z ψ ξ, elliptic z ψ ξ =
      ∑' r, characterEllipticTerm I.dirichletInputs E (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E))) r z)
    (sMatrix : ℂ → CharacterPair I E →L[ℂ] CharacterPair I E)
    (hSa : AnalyticOnNhd ℂ sMatrix {s | s.re < 3 / 4})
    (hSg : TubePolynomialGrowth (fun z => sMatrix z.1) Reflection.a.allowed)
    (hSF : ∃ B : ℝ, ∀ z : ℂ × ℂ, 0 < z.1.re → z.1.re < 3 / 4 →
      |(LocalFactors.reflectA z).1.re| < 21 → B < (LocalFactors.reflectA z).2.re →
      elliptic z = sMatrix z.1 (elliptic (LocalFactors.reflectA z))) :
    ∃ H : ℂ × ℂ → CharacterPair I E, Differentiable ℂ H ∧ TubePolynomialGrowth H univ ∧
      (∀ s w : ℂ, 17 < s.re → 17 < w.re →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) ∧
      (∀ z : ℂ × ℂ, z.1.re < 3/4 → H z = sMatrix z.1 (H (LocalFactors.reflectA z))) ∧
      (∀ z : ℂ × ℂ, z.2.re < 3/4 → H z = curveWReflectionCLM E z.2 (H (LocalFactors.reflectB z))) ∧
      (∀ s w : ℂ, 146 < s.re → |w.re| < 21 → w ≠ 1 →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) := by
  let A : ℝ := 21
  let S : ℝ := 6 * A + 20
  have hA : 20 < A := by norm_num [A]
  have hA₀ : 0 ≤ A := by linarith
  have hS : A ≤ S := by dsimp only [S]; linarith
  obtain ⟨B,hSF⟩ := hSF
  obtain ⟨W₀,hW₀,hAanalytic,hAgrowth⟩ := ellipticVector_analytic_and_growth F hdiv E elliptic hElliptic A hA₀
  let W := max W₀ B
  have hW : A ≤ W := hW₀.trans (le_max_left _ _)
  have hB : B ≤ W := le_max_right _ _
  have hle : characterEllipticBase A W ⊆ characterEllipticBase A W₀ := by
    intro p hp
    exact ⟨hp.1, (sub_le_sub_right (le_max_left W₀ B) _).trans_lt hp.2⟩
  have hAa := hAanalytic.mono (preimage_mono hle)
  have hAg := tubeGrowth_mono hAgrowth hle
  obtain ⟨dirichlet,hBanalytic,hBgrowth,hBeq⟩ := dirichletVector_analytic_and_growth (I := I) E A S hA₀ le_rfl
  let right (z : ℂ × ℂ) := LocalFactors.polarFactor z • curveCharacterRows (I := I) E z.1 z.2
  let clearedElliptic (z : ℂ × ℂ) := LocalFactors.polarFactor z • elliptic z
  have hPolar {U : Set (ℝ × ℝ)} (hU : IsOpen U) : AnalyticOnNhd ℂ LocalFactors.polarFactor (tube U) :=
    polarFactor_analytic.differentiableOn.analyticOnNhd_of_finiteDimensional (tube_open hU)
  have hR : AnalyticOnNhd ℂ right (tube Continuation.characterRightBase) ∧
      TubePolynomialGrowth right Continuation.characterRightBase := by
    obtain ⟨ha,hg⟩ := curveCharacterVector_right E hN
    rw [← rightBase_eq] at ha hg
    exact ⟨(hPolar characterRightBase_open).smul ha,
      tubeGrowth_smul (polarFactor_growth _) hg⟩
  have hAanalytic' : AnalyticOnNhd ℂ clearedElliptic (tube (characterEllipticBase A W)) :=
    (hPolar (characterEllipticBase_open A W)).smul hAa
  have hAgrowth' : TubePolynomialGrowth clearedElliptic (characterEllipticBase A W) :=
    tubeGrowth_smul (polarFactor_growth _) hAg
  have hRA : EqOn right clearedElliptic (tube Continuation.characterRightBase ∩ tube (characterEllipticBase A W)) := by
    rintro z ⟨hz,_⟩
    obtain ⟨hs,hw⟩ := (mem_tube_characterRightBase z).mp hz
    apply congrArg (fun v : CharacterPair I E => LocalFactors.polarFactor z • v)
    funext ψ ξ
    rw [hElliptic, curveCharacterRows_eq_columns E hN hs.le (by linarith)]
    symm
    apply tsum_congr
    intro r
    exact characterEllipticTerm_eq_characterColumnTerm I.dirichletInputs E _ _
      (squareClassDirichletCharacter_isQuadratic ξ) (fun n => (coprime_residueClassModulus_iff E n).mpr)
      (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN) r z (by linarith)
  have hRB : EqOn right dirichlet (tube Continuation.characterRightBase ∩ tube (characterDirichletBase A S)) := by
    rintro z ⟨hz,_⟩
    have hw := ((mem_tube_characterRightBase z).mp hz).2
    exact (hBeq z (fun h => by norm_num [h] at hw)).symm
  have hFA : clearedElliptic =ᶠ[𝓝 (characterReflectionAnchor W S .a)] fun z =>
      sMatrix z.1 (clearedElliptic (Reflection.a.onTube z)) := by
    let V : Set (ℂ × ℂ) := ({z | 0 < z.1.re} ∩ {z | z.1.re < 3 / 4}) ∩
      ((LocalFactors.reflectA) ⁻¹' {z | |z.1.re| < 21 ∧ B < z.2.re})
    have ho : IsOpen {z : ℂ × ℂ | |z.1.re| < 21 ∧ B < z.2.re} :=
      (isOpen_lt (continuous_abs.comp (Complex.continuous_re.comp continuous_fst)) continuous_const).inter
        (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd))
    have hV : IsOpen V := ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst)).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_fst) continuous_const)).inter
      (ho.preimage (by unfold LocalFactors.reflectA; fun_prop))
    have hm : characterReflectionAnchor W S .a ∈ V := by
      norm_num [V, characterReflectionAnchor, LocalFactors.reflectA, Complex.add_re, Complex.sub_re,
        Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
      linarith
    filter_upwards [hV.mem_nhds hm] with z hz
    change LocalFactors.polarFactor z • elliptic z =
      sMatrix z.1 (LocalFactors.polarFactor (LocalFactors.reflectA z) • elliptic (LocalFactors.reflectA z))
    rw [LocalFactors.polarFactor_A, map_smul, ← hSF z hz.1.1 hz.1.2 hz.2.1 hz.2.2]
  have hFB : dirichlet =ᶠ[𝓝 (characterReflectionAnchor W S .b)] fun z =>
      curveWReflectionCLM E z.2 (dirichlet (Reflection.b.onTube z)) := by
    let V : Set (ℂ × ℂ) := ({z | 0 < z.2.re} ∩ {z | z.2.re < 1}) ∩ {z | 27 < z.1.re}
    have hV : IsOpen V := ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).inter
      (isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const)).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst))
    have hm : characterReflectionAnchor W S .b ∈ V := by
      norm_num [V, characterReflectionAnchor, S, A, Complex.div_ofNat_re]
    filter_upwards [hV.mem_nhds hm] with z hz
    have hw₀ : z.2 ≠ 1 := fun h => by have hh := hz.1.2; norm_num [h] at hh
    have hw₁ : (Reflection.b.onTube z).2 ≠ 1 := fun h => by
      have hh := congrArg Complex.re h
      change (1 - z.2).re = (1 : ℂ).re at hh
      simp only [Complex.sub_re, Complex.one_re] at hh
      have hpos : 0 < z.2.re := hz.1.1
      linarith
    change dirichlet z = curveWReflectionCLM E z.2 (dirichlet (Reflection.b.onTube z))
    rw [hBeq z hw₀, hBeq _ hw₁]
    change _ = curveWReflectionCLM E z.2 (LocalFactors.polarFactor (LocalFactors.reflectB z) •
      curveCharacterRows E (z.1 + z.2 - 1 / 2) (1 - z.2))
    rw [LocalFactors.polarFactor_B, map_smul, ← curveCharacterRows_reflectCLM E hz.1.1 hz.1.2 hz.2.le]
  let M : Reflection → ℂ → CharacterPair I E →L[ℂ] CharacterPair I E
    | .a => sMatrix
    | .b => curveWReflectionCLM E
  have hM (r : Reflection) : AnalyticOnNhd ℂ (M r) {u | u.re < 3 / 4} := by
    cases r
    exacts [hSa, curveWReflectionCLM_analytic E]
  have hMg (r : Reflection) : TubePolynomialGrowth (fun z => M r (r.coordinate z)) r.allowed := by
    cases r
    exacts [hSg, curveWReflectionCLM_growth E]
  obtain ⟨H,hH,hRight,hEA,hEB,hGrowth⟩ := bochner_character_initial_tubes hA hW hS hR.1 hAanalytic' hBanalytic
    hR.2 hAgrowth' hBgrowth hRA hRB hM hMg hFA hFB
  let g : Reflection → ℂ × ℂ → CharacterPair I E
    | .a => clearedElliptic
    | .b => dirichlet
  have eqg (r : Reflection) : EqOn H (g r) (tube (characterReflectionBase A W S r)) := by
    cases r
    exacts [hEA,hEB]
  have feg (r : Reflection) : g r =ᶠ[𝓝 (characterReflectionAnchor W S r)] fun z =>
      M r (r.coordinate z) (g r (r.onTube z)) := by
    cases r
    exacts [hFA,hFB]
  have global (r : Reflection) (z : ℂ × ℂ) (hz : (r.coordinate z).re < 3/4) :
      H z = M r (r.coordinate z) (H (r.onTube z)) := by
    let a := characterReflectionAnchor W S r
    obtain ⟨h₁,h₂,h₃⟩ := characterReflectionAnchor_mem (W := W) (S := S) hA r
    have ho : IsOpen (characterReflectionBase A W S r) := by
      cases r
      exacts [characterEllipticBase_open A W, characterDirichletBase_open A S]
    have he := (eqg r).eventuallyEq_of_mem ((tube_open ho).mem_nhds h₁)
    have he' := (eqg r).symm.eventuallyEq_of_mem ((tube_open ho).mem_nhds h₂)
    have hgerm : H =ᶠ[𝓝 a] fun x => M r (r.coordinate x) (H (r.onTube x)) := by
      refine he.trans ((feg r).trans ?_)
      filter_upwards [he'.comp_tendsto (r.analyticAt_onTube a).continuousAt] with x hx
      exact congrArg (M r (r.coordinate x)) hx
    have hmem (x : ℂ × ℂ) (hx : (r.coordinate x).re < 3/4) : x ∈ tube (r.reflectedBase univ) :=
      (r.mem_tube_reflectedBase _ _).mpr ⟨by simp [tube], hx⟩
    exact (hH.mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      (r.analyticOnNhd_matrixAction (hM r) (hH.mono (subset_univ _)))
      (tube_convex (r.reflectedBase_convex convex_univ)).isPreconnected (hmem a h₃) hgerm (hmem z hz)
  refine ⟨H, fun z => (hH z (mem_univ _)).differentiableAt, hGrowth,
    fun s w hs hw => hRight ((mem_tube_characterRightBase _).mpr ⟨hs,hw⟩), global .a, global .b, ?_⟩
  intro s w hs hw hne
  exact (hEB ((mem_tube_characterDirichletBase A S (s,w)).mpr ⟨by dsimp [S,A]; linarith, hw⟩)).trans
    (hBeq (s,w) hne)

/-- The entire polynomially bounded continuation of the two-character series. -/
theorem exists_curveCharacterContinuation {I : CurveInvariants} (F : RationalFrickeForms I)
    (hdiv : ∀ E, I.conductor E ∣ leastIntegralDiscriminant E) (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E)
    (elliptic : ℂ × ℂ → CharacterPair I E) (hElliptic : ∀ z ψ ξ, elliptic z ψ ξ =
      ∑' r, characterEllipticTerm I.dirichletInputs E (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E))) r z)
    (sMatrix : ℂ → CharacterPair I E →L[ℂ] CharacterPair I E)
    (hSa : AnalyticOnNhd ℂ sMatrix {s | s.re < 3 / 4})
    (hSg : TubePolynomialGrowth (fun z => sMatrix z.1) Reflection.a.allowed)
    (hSF : ∃ B : ℝ, ∀ z : ℂ × ℂ, 0 < z.1.re → z.1.re < 3 / 4 →
      |(LocalFactors.reflectA z).1.re| < 21 → B < (LocalFactors.reflectA z).2.re →
      elliptic z = sMatrix z.1 (elliptic (LocalFactors.reflectA z))) :
    ∃ H : ℂ × ℂ → CharacterPair I E, Differentiable ℂ H ∧ TubePolynomialGrowth H univ ∧
      ∀ s w : ℂ, 17 < s.re → 17 < w.re →
        H (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w := by
  obtain ⟨H,ha,hg,hr,_⟩ := exists_curveCharacterContinuation_with_reflections F hdiv E hN elliptic hElliptic
    sMatrix hSa hSg hSF
  exact ⟨H,ha,hg,hr⟩

end
end AbcLFunctions.DirichletSide
