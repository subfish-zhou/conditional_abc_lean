import AbcLFunctions.CharacterEllipticTube
import AbcLFunctions.CharacterRowReflection
import AbcLFunctions.EllipticReflectionGrowth

/-! Finite Fourier assembly of the first reflection for the actual elliptic columns. -/

namespace AbcLFunctions.DirichletSide

open Set

noncomputable section

local instance firstMatrixCharacterFintype {I : CurveInvariants} (E : RationalCurve) :
    Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

abbrev CurveColumnIndex (I : CurveInvariants) (E : RationalCurve) :=
  {r : ℕ // r.Coprime (residueClassModulus I E)}

def curveColumnClass {I : CurveInvariants} {E : RationalCurve} (r : CurveColumnIndex I E) :
    CurveResidueClasses I E := natUnitSquareClass r.val r.property

private def curveColumnSummand {I : CurveInvariants} (E : RationalCurve) (z : ℂ × ℂ)
    (ξ : ProjectionChar (CurveResidueClasses I E)) (r : CurveColumnIndex I E) : ℂ :=
  characterEllipticTerm I.dirichletInputs E (characterTwistParameter (squareClassDirichletCharacter ξ))
    (fun _ => 1) r.val z

/-- The elliptic realization of the two-character vector, in the order `ψ, ξ`. -/
def curveCharacterEllipticVector {I : CurveInvariants} (E : RationalCurve) (z : ℂ × ℂ) :
    ProjectionChar (CurveResidueClasses I E) → ProjectionChar (CurveResidueClasses I E) → ℂ :=
  fun ψ ξ => characterIndexedSum curveColumnClass (curveColumnSummand E z) ξ ψ

/-- The elliptic reflection matrix is the finite Fourier transform in the first character. -/
def sReflectionMatrix {G : Type*} [CommGroup G] [Fintype G]
    (A : ProjectionChar G → G → ℂ) (u : ProjectionChar G → ProjectionChar G → ℂ)
    (ψ ξ : ProjectionChar G) : ℂ := wReflectionMatrix A (fun ξ ψ => u ψ ξ) ξ ψ

/-- The finite Fourier transform as a continuous linear operator on the vector. -/
def sReflectionMatrixCLM {G : Type*} [CommGroup G] [Fintype G]
    (A : ProjectionChar G → G → ℂ) :
    (ProjectionChar G → ProjectionChar G → ℂ) →L[ℂ] (ProjectionChar G → ProjectionChar G → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := sReflectionMatrix A
      map_add' u v := by
        funext ψ ξ
        simp only [sReflectionMatrix, wReflectionMatrix, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' c u := by
        funext ψ ξ
        simp only [sReflectionMatrix, wReflectionMatrix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_left_comm (_ * _) c, ← Finset.mul_sum]
        ring }

@[simp] theorem sReflectionMatrixCLM_apply {G : Type*} [CommGroup G] [Fintype G]
    (A : ProjectionChar G → G → ℂ) (u : ProjectionChar G → ProjectionChar G → ℂ) :
    sReflectionMatrixCLM A u = sReflectionMatrix A u := rfl

private def sReflectionMatrixOfEntries {G : Type*} [CommGroup G] [Fintype G] :
    (ProjectionChar G → G → ℂ) →L[ℂ]
      ((ProjectionChar G → ProjectionChar G → ℂ) →L[ℂ] (ProjectionChar G → ProjectionChar G → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := sReflectionMatrixCLM
      map_add' A B := by
        apply ContinuousLinearMap.ext
        intro u
        funext ψ ξ
        simp only [add_apply, sReflectionMatrixCLM_apply, sReflectionMatrix,
          wReflectionMatrix, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' c A := by
        apply ContinuousLinearMap.ext
        intro u
        funext ψ ξ
        simp only [smul_apply, sReflectionMatrixCLM_apply, sReflectionMatrix,
          wReflectionMatrix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        simp_rw [← Finset.mul_sum]
        ring }

theorem curveCharacterEllipticVector_eq_tsum_nat {I : CurveInvariants} (E : RationalCurve)
    (z : ℂ × ℂ) (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
    curveCharacterEllipticVector E z ψ ξ =
      ∑' r, characterEllipticTerm I.dirichletInputs E (characterTwistParameter (squareClassDirichletCharacter ξ))
        (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E))) r z := by
  let f := fun r => characterEllipticTerm I.dirichletInputs E
    (characterTwistParameter (squareClassDirichletCharacter ξ))
    (fun n => squareClassDirichletCharacter ψ (n : ZMod (residueClassModulus I E))) r z
  have hsup : Function.support f ⊆ {r : ℕ | r.Coprime (residueClassModulus I E)} := by
    intro r hr
    by_contra h
    have hn : ¬ (r ≠ 0 ∧ r.Coprime (2 * I.conductor E)) :=
      fun hB => h ((coprime_residueClassModulus_iff E r).mpr hB.2)
    exact hr (by simp only [f, characterEllipticTerm, ite_eq_right hn])
  change (∑' r : CurveColumnIndex I E,
    ψ (Additive.ofMul (curveColumnClass r)) * curveColumnSummand E z ξ r) = ∑' r, f r
  refine Eq.trans ?_ (tsum_subtype_eq_of_support_subset hsup)
  apply tsum_congr
  intro r
  have hp := squareClassDirichletCharacter_apply_coe ψ (ZMod.unitOfCoprime r.val r.property)
  rw [ZMod.coe_unitOfCoprime] at hp
  have he : ψ (Additive.ofMul (curveColumnClass r)) =
      squareClassDirichletCharacter ψ (r.val : ZMod (residueClassModulus I E)) := hp.symm
  unfold curveColumnSummand f characterEllipticTerm
  rw [he]
  split_ifs <;> simp [div_eq_mul_inv, mul_assoc]

theorem curveCharacterEllipticVector_eq_rows {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) (z : ℂ × ℂ)
    (hs : 17 ≤ z.1.re) (hw : 3 ≤ z.2.re) :
    curveCharacterEllipticVector (I := I) E z = curveCharacterRows (I := I) E z.1 z.2 := by
  funext ψ ξ
  rw [curveCharacterEllipticVector_eq_tsum_nat, curveCharacterRows_eq_columns E hN hs hw]
  apply tsum_congr
  intro r
  exact characterEllipticTerm_eq_characterColumnTerm I.dirichletInputs E _ _
    (squareClassDirichletCharacter_isQuadratic ξ) (fun n => (coprime_residueClassModulus_iff E n).mpr)
    (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN) r z (by linarith)

/-- The arithmetic comparison of twists in each square class, after the fixed
auxiliary character has been absorbed into the twisting parameter. -/
structure EllipticReflectionClassData {I : CurveInvariants} (F : RationalFrickeForms I)
    (E : RationalCurve) where
  representative : ProjectionChar (CurveResidueClasses I E) → CurveResidueClasses I E → ℤ
  conductor : ProjectionChar (CurveResidueClasses I E) → CurveResidueClasses I E → ℕ
  conductor_pos : ∀ ξ C, 0 < conductor ξ C
  identification : ∀ (ξ : ProjectionChar (CurveResidueClasses I E)) (r : CurveColumnIndex I E),
    let C := curveColumnClass r
    let d := characterTwistParameter (squareClassDirichletCharacter ξ) * (squarefreePart r.val : ℤ)
    let W := twistAt E d
    let V := twistAt E (representative ξ C)
    I.conductor W = conductor ξ C * (squarefreePart r.val) ^ 2 ∧
      F.eigenvalue W = F.eigenvalue V ∧
      rationalOmittedPolynomialProduct W (2 * I.conductor E) = rationalOmittedPolynomialProduct V (2 * I.conductor E)

namespace EllipticReflectionClassData

variable {I : CurveInvariants} {F : RationalFrickeForms I} {E : RationalCurve}

/-- The actual multiplier for one auxiliary character and one local class. -/
def entry (D : EllipticReflectionClassData F E) (s : ℂ)
    (ξ : ProjectionChar (CurveResidueClasses I E)) (C : CurveResidueClasses I E) : ℂ :=
  rationalIncompleteReflectionFactor I E (D.representative ξ C) (D.conductor ξ C)
    (-F.eigenvalue (twistAt E (D.representative ξ C))) s

theorem entry_strip_bound (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    (ξ : ProjectionChar (CurveResidueClasses I E)) (C : CurveResidueClasses I E)
    {a b : ℝ} (hb : b < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖D.entry s ξ C‖ ≤ K * (1 + |s.im|) ^ k :=
  rationalIncompleteReflectionFactor_strip_bound hHasse I E (D.representative ξ C)
    (D.conductor_pos ξ C) (-F.eigenvalue (twistAt E (D.representative ξ C))) hb

set_option maxHeartbeats 500000 in
theorem entry_analytic (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    (ξ : ProjectionChar (CurveResidueClasses I E)) (C : CurveResidueClasses I E) :
    AnalyticOnNhd ℂ (fun s => D.entry s ξ C) {s | s.re < 1} := by
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ (isOpen_lt Complex.continuous_re continuous_const)
  intro s hs
  have hs' : s.re < 1 := hs
  have hQ : (D.conductor ξ C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (D.conductor_pos ξ C).ne'
  have hlevel : DifferentiableAt ℂ (fun z : ℂ => (D.conductor ξ C : ℂ) ^ (1 / 2 - z)) s :=
    (show DifferentiableAt ℂ (fun z : ℂ => 1 / 2 - z) s by fun_prop).const_cpow (Or.inl hQ)
  have harg : 0 < (1 - s + 1 / 2).re := by simp; linarith
  have hγ : DifferentiableAt ℂ (fun z : ℂ => ellipticGammaFactor (1 - z)) s := by
    unfold ellipticGammaFactor
    let v : ℂ := 1 - s + 1 / 2
    have hh : DifferentiableAt ℂ Complex.Gammaℂ v := by
      change DifferentiableAt ℂ (fun y : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-y) * Complex.Gamma y) v
      have hg : DifferentiableAt ℂ Complex.Gamma v :=
        Complex.differentiableAt_Gamma v (fun n hn => by
          have hre := congrArg Complex.re hn
          have hneg : (-(n : ℂ)).re ≤ 0 := by simp
          apply not_le_of_gt harg
          change v.re ≤ 0
          rwa [hre])
      have hconst : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      have hp : DifferentiableAt ℂ (fun y : ℂ => (2 * (Real.pi : ℂ)) ^ (-y)) v :=
        differentiableAt_id.neg.const_cpow (Or.inl hconst)
      exact (hp.const_mul (2 : ℂ)).mul hg
    have hv : DifferentiableAt ℂ (fun z : ℂ => 1 - z + 1 / 2) s := by fun_prop
    exact (hh.comp s hv).div_const _
  have hγinv : Differentiable ℂ (fun z : ℂ => (ellipticGammaFactor z)⁻¹) := by
    unfold ellipticGammaFactor
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    exact (Complex.differentiable_Gammaℂ_inv.comp (differentiable_id.add_const (1 / 2 : ℂ))).const_mul 2
  let W := twistAt E (D.representative ξ C)
  let M := 2 * I.conductor E
  have hnum : Differentiable ℂ (fun z : ℂ => rationalOmittedPolynomialProduct W M (z + 1 / 2)) :=
    (rationalOmittedPolynomialProduct_differentiable W M).comp (by fun_prop)
  have hden : Differentiable ℂ (fun z : ℂ => rationalOmittedPolynomialProduct W M (1 - z + 1 / 2)) :=
    (rationalOmittedPolynomialProduct_differentiable W M).comp (by fun_prop)
  have hne : rationalOmittedPolynomialProduct W M (1 - s + 1 / 2) ≠ 0 :=
    rationalOmittedPolynomialProduct_ne_zero_of_hasse hHasse W M (by simp; linarith)
  apply DifferentiableAt.differentiableWithinAt
  unfold entry rationalIncompleteReflectionFactor
  exact ((hlevel.mul_const _).mul (hγ.mul hγinv.differentiableAt)).mul
    (hnum.differentiableAt.div hden.differentiableAt hne)

/-- The coefficient from input `(ψ + η, ξ)` to output `(ψ, ξ)`. -/
def matrixCoefficient (D : EllipticReflectionClassData F E) (s : ℂ)
    (ξ η : ProjectionChar (CurveResidueClasses I E)) : ℂ :=
  (Fintype.card (CurveResidueClasses I E) : ℂ)⁻¹ *
    ∑ C : CurveResidueClasses I E, D.entry s ξ C * η (Additive.ofMul C)

theorem matrix_eq_sum (D : EllipticReflectionClassData F E) (s : ℂ) (u :
    ProjectionChar (CurveResidueClasses I E) → ProjectionChar (CurveResidueClasses I E) → ℂ)
    (ψ ξ : ProjectionChar (CurveResidueClasses I E)) :
    sReflectionMatrixCLM (D.entry s) u ψ ξ = ∑ η, D.matrixCoefficient s ξ η * u (ψ + η) ξ := by
  rw [sReflectionMatrixCLM_apply, sReflectionMatrix, wReflectionMatrix, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  rw [matrixCoefficient, mul_assoc, Finset.sum_mul]

theorem matrixCoefficient_analytic (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    (ξ η : ProjectionChar (CurveResidueClasses I E)) :
    AnalyticOnNhd ℂ (fun s => D.matrixCoefficient s ξ η) {s | s.re < 3 / 4} := by
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ (isOpen_lt Complex.continuous_re continuous_const)
  have h (C : CurveResidueClasses I E) :
      DifferentiableOn ℂ (fun s => D.entry s ξ C * η (Additive.ofMul C)) {s | s.re < 3 / 4} :=
    ((D.entry_analytic hHasse ξ C).differentiableOn.mono fun _ hz =>
      (show _ < (3 / 4 : ℝ) from hz).trans (by norm_num : (3 / 4 : ℝ) < 1)).mul_const _
  exact (DifferentiableOn.fun_sum (u := Finset.univ) (fun C _ => h C)).const_mul _

theorem matrixCoefficient_strip_bound (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    (ξ η : ProjectionChar (CurveResidueClasses I E)) {a b : ℝ} (hb : b < 3 / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖D.matrixCoefficient s ξ η‖ ≤ K * (1 + |s.im|) ^ k := by
  classical
  choose K hK k hbound using fun C => D.entry_strip_bound hHasse ξ C (a := a) (hb.trans (by norm_num))
  let n := (Finset.univ : Finset (CurveResidueClasses I E)).sup k
  let A : ℝ := ‖(Fintype.card (CurveResidueClasses I E) : ℂ)⁻¹‖
  refine ⟨A * ∑ C, K C, mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun C _ => hK C), n, ?_⟩
  intro s hs
  have hu (C : CurveResidueClasses I E) : ‖η (Additive.ofMul C)‖ = 1 :=
    AddChar.norm_apply (α := ℂ) (G := Additive (CurveResidueClasses I E)) η _
  have he (C : CurveResidueClasses I E) : ‖D.entry s ξ C‖ ≤ K C * (1 + |s.im|) ^ n :=
    (hbound C s hs).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (by simp) (Finset.le_sup (Finset.mem_univ C))) (hK C))
  rw [matrixCoefficient, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, hu, mul_one, Finset.sum_mul]
  exact Finset.sum_le_sum fun C _ => he C

/-- The first reflection is holomorphic as a family of linear operators. -/
theorem matrix_analytic (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound) :
    AnalyticOnNhd ℂ (fun s => sReflectionMatrixCLM (D.entry s)) {s | s.re < 3 / 4} := by
  apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ (isOpen_lt Complex.continuous_re continuous_const)
  change DifferentiableOn ℂ (sReflectionMatrixOfEntries ∘ fun s => D.entry s) _
  apply sReflectionMatrixOfEntries.differentiable.comp_differentiableOn
  apply differentiableOn_pi.2
  intro ξ
  apply differentiableOn_pi.2
  intro C
  exact (D.entry_analytic hHasse ξ C).differentiableOn.mono fun _ hz =>
    (show _ < (3 / 4 : ℝ) from hz).trans (by norm_num : (3 / 4 : ℝ) < 1)

/-- On every closed sub-strip, the first matrix has polynomial operator norm. -/
theorem matrix_strip_bound (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    {a b : ℝ} (hb : b < 3 / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖sReflectionMatrixCLM (D.entry s)‖ ≤ K * (1 + |s.im|) ^ k := by
  classical
  let G := CurveResidueClasses I E
  choose K hK k hbound using fun p : ProjectionChar G × G =>
    D.entry_strip_bound hHasse p.1 p.2 (a := a) (hb.trans (by norm_num))
  let n := (Finset.univ : Finset (ProjectionChar G × G)).sup k
  let A : ℝ := ∑ p : ProjectionChar G × G, K p
  let L := sReflectionMatrixOfEntries (G := G)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun p _ => hK p)
  refine ⟨‖L‖ * A, by positivity, n, fun s hs => ?_⟩
  have hsupp (p : ProjectionChar G × G) : ‖D.entry s p.1 p.2‖ ≤ A * (1 + |s.im|) ^ n :=
    (hbound p s hs).trans (mul_le_mul (Finset.single_le_sum (fun q _ => hK q) (Finset.mem_univ p))
      (pow_le_pow_right₀ (by simp) (Finset.le_sup (Finset.mem_univ p))) (by positivity) hA)
  have hentries : ‖D.entry s‖ ≤ A * (1 + |s.im|) ^ n :=
    (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A * (1 + |s.im|) ^ n)).2 fun ξ =>
      (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ A * (1 + |s.im|) ^ n)).2 fun C => hsupp (ξ, C)
  change ‖L (D.entry s)‖ ≤ _
  exact (L.le_opNorm _).trans ((mul_le_mul_of_nonneg_left hentries (norm_nonneg L)).trans_eq
    (mul_assoc _ _ _).symm)

private theorem summand_reflect (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    (z : ℂ × ℂ) (hs : -(1 / 2 : ℝ) < z.1.re) (hs' : z.1.re < 1)
    (ξ : ProjectionChar (CurveResidueClasses I E)) (r : CurveColumnIndex I E) :
    curveColumnSummand E z ξ r = D.entry z.1 ξ (curveColumnClass r) *
      curveColumnSummand E (LocalFactors.reflectA z) ξ r := by
  classical
  let C := curveColumnClass r
  let κ := characterTwistParameter (squareClassDirichletCharacter ξ)
  let w (j : ℕ) : ℂ := if j = r.val then 1 else 0
  have hw (v : ℂ × ℂ) : (∑' j, characterEllipticTerm I.dirichletInputs E κ w j v) =
      curveColumnSummand E v ξ r := by
    rw [tsum_eq_single r.val]
    · simp [characterEllipticTerm, curveColumnSummand, κ, w]
    · intro j hj
      simp [characterEllipticTerm, w, hj]
  have hm := characterElliptic_class_reflectA F hHasse I.dirichletInputs E κ w (D.representative ξ C)
    (D.conductor ξ C) (fun j _ _ hj => by
      have he : j = r.val := by_contra fun he => hj (ite_eq_right he)
      subst j
      exact D.identification ξ r) z hs hs'
  rw [hw, hw] at hm
  exact hm

/-- Orthogonality gives the first matrix functional equation on the common
elliptic tube when the actual arithmetic data are constant on their classes. -/
theorem vector_reflect (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    (z : ℂ × ℂ) (hs : -(1 / 2 : ℝ) < z.1.re) (hs' : z.1.re < 1)
    (hSum : ∀ ξ : ProjectionChar (CurveResidueClasses I E),
      Summable (fun r => ‖characterEllipticTerm I.dirichletInputs E
        (characterTwistParameter (squareClassDirichletCharacter ξ)) (fun _ => 1) r
        (LocalFactors.reflectA z)‖)) :
    curveCharacterEllipticVector E z = sReflectionMatrixCLM (D.entry z.1)
      (curveCharacterEllipticVector E (LocalFactors.reflectA z)) := by
  classical
  funext ψ ξ
  rw [sReflectionMatrixCLM_apply]
  change characterIndexedSum curveColumnClass (curveColumnSummand E z) ξ ψ =
    wReflectionMatrix (D.entry z.1) (characterIndexedSum curveColumnClass
      (curveColumnSummand E (LocalFactors.reflectA z))) ξ ψ
  apply characterIndexedSum_reflect (unitSquareClass_sq (residueClassModulus I E))
  · exact D.summand_reflect hHasse z hs hs'
  · intro ξ ψ
    have hAbs : Summable (fun r : CurveColumnIndex I E =>
        ‖curveColumnSummand E (LocalFactors.reflectA z) ξ r‖) := (hSum ξ).comp_injective Subtype.val_injective
    apply hAbs.of_norm_bounded
    intro r
    rw [norm_mul, AddChar.norm_apply (α := ℂ) (G := Additive (CurveResidueClasses I E)), one_mul]

/-- Uniformly over the finite dual group, the first matrix equation holds where
the reflected argument lies in the initial elliptic tube. -/
theorem vector_reflect_on_tube (D : EllipticReflectionClassData F E) (hHasse : FiniteFieldHasseBound)
    (hdiv : ∀ W, I.conductor W ∣ leastIntegralDiscriminant W) {A : ℝ} (hA : 0 ≤ A) :
    ∃ σ : ℝ, ∀ z : ℂ × ℂ, -(1 / 2 : ℝ) < z.1.re → z.1.re < 1 →
      |(LocalFactors.reflectA z).1.re| < A → σ < (LocalFactors.reflectA z).2.re →
      curveCharacterEllipticVector E z = sReflectionMatrixCLM (D.entry z.1)
        (curveCharacterEllipticVector E (LocalFactors.reflectA z)) := by
  classical
  have hsums (ξ : ProjectionChar (CurveResidueClasses I E)) :
      ∃ σ : ℝ, ∀ z : ℂ × ℂ, |z.1.re| < A → σ < z.2.re →
        Summable (fun r => ‖characterEllipticTerm I.dirichletInputs E
          (characterTwistParameter (squareClassDirichletCharacter ξ)) (fun _ => 1) r z‖) := by
    let κ := characterTwistParameter (squareClassDirichletCharacter ξ)
    have hκ : κ ≠ 0 := by
      intro h
      have hnat := characterTwistParameter_natAbs (squareClassDirichletCharacter ξ)
      rw [show characterTwistParameter (squareClassDirichletCharacter ξ) = 0 from h, Int.natAbs_zero] at hnat
      exact (squarefree_squarefreePart _).ne_zero hnat.symm
    obtain ⟨σ, _, _, hs⟩ := characterElliptic_analytic_summable_and_growth F hdiv I.dirichletInputs E hκ
      (fun _ => 1) (fun _ => by simp) hA
    refine ⟨σ, fun z h₁ h₂ => hs z ?_⟩
    simpa [Continuation.tube, Continuation.centeredReal] using And.intro h₁ h₂
  choose σ hσ using hsums
  let B : ℝ := ∑ ξ : ProjectionChar (CurveResidueClasses I E), max 0 (σ ξ)
  refine ⟨B, fun z hs hs' hA' hB => D.vector_reflect hHasse z hs hs' (fun ξ => ?_)⟩
  have hle : σ ξ ≤ B := (le_max_right 0 _).trans <|
    Finset.single_le_sum (fun η _ => le_max_left 0 (σ η)) (Finset.mem_univ ξ)
  exact hσ ξ _ hA' (hle.trans_lt hB)

end EllipticReflectionClassData

end

end AbcLFunctions.DirichletSide
