import AbcLFunctions.CharacterRowReflection
import AbcLFunctions.SectorContinuationAssembly

/-! Recover the actual signed sectors from the two-character vector. -/

namespace AbcLFunctions.DirichletSide
open scoped BigOperators
open Classical
noncomputable section

private def negativeTwistCharacter {I : CurveInvariants} (E : RationalCurve) : ProjectionChar (CurveResidueClasses I E) where
  toFun x := (((modFourSquareClassChar (four_dvd_residueClassModulus I E) x.toMul : ℤˣ) : ℤ) : ℂ)
  map_zero_eq_one' := by change (((modFourSquareClassChar _ 1 : ℤˣ) : ℤ) : ℂ) = 1; simp
  map_add_eq_mul' x y := by
    change (((modFourSquareClassChar _ (x.toMul * y.toMul) : ℤˣ) : ℤ) : ℂ) = _
    simp

def ellipticSignCharacter {I : CurveInvariants} (E : RationalCurve) (b : Bool) : ProjectionChar (CurveResidueClasses I E) :=
  if b then 0 else negativeTwistCharacter E

private theorem ellipticSignCharacter_apply {I : CurveInvariants} (E : RationalCurve) (b : Bool) (n : ℕ)
    (hn : n.Coprime (residueClassModulus I E)) :
    squareClassDirichletCharacter (ellipticSignCharacter (I := I) E b) (n : ZMod (residueClassModulus I E)) =
      twistSignSectorCharacter (if b then 1 else -1) (n : ZMod 4) := by
  have hχ := squareClassDirichletCharacter_apply_coe (m := residueClassModulus I E)
    (ellipticSignCharacter (I := I) E b) (ZMod.unitOfCoprime n hn)
  rw [ZMod.coe_unitOfCoprime] at hχ
  refine hχ.trans ?_
  have htwo := (Nat.coprime_mul_iff_right.mp ((coprime_residueClassModulus_iff E n).mp hn)).1
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [twistSignSectorCharacter_apply (Or.inr rfl) htwo]
    exact congrArg (Int.cast : ℤ → ℂ) (modFourSquareClassChar_jacobi (four_dvd_residueClassModulus I E) hn)
  · simp only [ite_true]
    rw [twistSignSectorCharacter_apply (Or.inl rfl) htwo, jacobiSym.one_left]
    simp [ellipticSignCharacter]
    rfl

abbrev CurveCharacterVector (I : CurveInvariants) (E : RationalCurve) :=
  ProjectionChar (CurveResidueClasses I E) → ProjectionChar (CurveResidueClasses I E) → ℂ

local instance sectorProjectionCharFintype {I : CurveInvariants} (E : RationalCurve) : Fintype (ProjectionChar (CurveResidueClasses I E)) :=
  @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance
    (Finite.of_fintype (CurveResidueClasses I E))

def sectorCharacterProjection {I : CurveInvariants} (E : RationalCurve) (C : CurveResidueSector I E)
    (v : CurveCharacterVector I E) : ℂ :=
  (Fintype.card (CurveResidueClasses I E) : ℂ)⁻¹ *
    ∑ ψ : ProjectionChar (CurveResidueClasses I E), ψ (Additive.ofMul C.2) * v ψ (ellipticSignCharacter E C.1)

/-- Orthogonality recovers both twisting signs from the initial two-character family,
including the negative Jacobi symbol. -/
theorem sectorCharacterProjection_eq_ellipticColumn {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) (C : CurveResidueSector I E)
    {s w : ℂ} (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) :
    sectorCharacterProjection E C (curveCharacterRows E s w) =
      ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s,w) := by
  classical
  let P := I.dirichletInputs
  let m := residueClassModulus I E
  let B := 2*I.conductor E
  let σ : ℤ := if C.1 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split <;> simp
  have hg := rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN
  let J := {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1*i.2).Coprime B}
  let f (i : J) : ℤ × ℕ := ((if C.1 then (i.val.1 : ℤ) else -(i.val.1 : ℤ)), i.val.2)
  have hfi : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Prod.ext
    · have h := congrArg (fun k : ℤ × ℕ => k.1.natAbs) hij
      cases he : C.1 <;> simpa [f,he] using h
    · exact congrArg (fun k : ℤ × ℕ => k.2) hij
  obtain ⟨M,hM,hbound⟩ := initialSeries_normalConvergence_two P E hg
  have habs : Summable (fun i : J => ‖P.term E s w (f i)‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => hbound (f i) s w (by linarith) (by linarith)) (hM.comp_injective hfi)
  rw [ellipticColumn_sectorSum_eq_character_average P E C s w habs]
  unfold sectorCharacterProjection
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  congr 1
  let η := squareClassDirichletCharacter ψ
  rw [curveCharacterRows_eq_columns E hN hs hw, characterColumnSum_eq_wSectorSeries _ _ _ _ hg hs hw]
  refine Eq.trans ?_ ((squarefreeTwistSum_eq_wSectorSeries P E η (squareClassDirichletCharacter_isQuadratic ψ)
    hσ hg hs hw).symm.trans ?_)
  · apply tsum_congr
    intro n
    have hh : (if n ≠ 0 ∧ n.Coprime B then squareClassDirichletCharacter (ellipticSignCharacter (I := I) E C.1) (n : ZMod m) else 0) = signedRowWeight B σ n := by
      unfold signedRowWeight
      by_cases hn : n ≠ 0 ∧ n.Coprime B
      · simp only [ite_eq_left hn]
        exact ellipticSignCharacter_apply E C.1 n ((coprime_residueClassModulus_iff E n).mpr hn.2)
      · simp only [ite_eq_right hn]
    rw [hh]
  · apply tsum_congr
    intro i
    have hco := coprime_residueClassModulus E (Nat.coprime_mul_iff_left.mp i.property.2.2).1
    have hξ := squareClassDirichletCharacter_apply_coe ψ (ZMod.unitOfCoprime i.val.1 hco)
    rw [ZMod.coe_unitOfCoprime] at hξ
    change η (i.val.1 : ZMod m) * P.term E s w (σ * (i.val.1 : ℤ), i.val.2) = _
    rw [show η (i.val.1 : ZMod m) = _ from hξ]
    cases h : C.1 <;> simp only [σ,h,Bool.false_eq_true,ite_false,ite_true,neg_mul,one_mul] <;> rfl

/-- The finite Fourier projection as a bounded linear functional. -/
noncomputable def sectorProjectionCLM {I : CurveInvariants} (E : RationalCurve) (C : CurveResidueSector I E) :
    CurveCharacterVector I E →L[ℂ] ℂ :=
  (Fintype.card (CurveResidueClasses I E) : ℂ)⁻¹ •
    ∑ ψ : ProjectionChar (CurveResidueClasses I E), ψ (Additive.ofMul C.2) •
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ProjectionChar (CurveResidueClasses I E) => ℂ)
        (ellipticSignCharacter E C.1)).comp (ContinuousLinearMap.proj ψ)

theorem sectorProjectionCLM_apply {I : CurveInvariants} (E : RationalCurve) (C : CurveResidueSector I E)
    (v : CurveCharacterVector I E) : sectorProjectionCLM E C v = sectorCharacterProjection E C v := by
  simp [sectorProjectionCLM, sectorCharacterProjection, sum_apply]

/-- Global continuation of the actual character family gives the actual signed sector
continuations, including their growth and all values on the initial right quadrant. -/
def actualSectorsOfCharacterContinuation {I : CurveInvariants}
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (H : ∀ E, ℂ × ℂ → CurveCharacterVector I E)
    (hH : ∀ E, Differentiable ℂ (H E)) (hg : ∀ E, Continuation.TubePolynomialGrowth (H E) Set.univ)
    (hr : ∀ E (s w : ℂ), 17 < s.re → 17 < w.re →
      H E (s,w) = LocalFactors.polarFactor (s,w) • curveCharacterRows E s w) : ActualSectorContinuations I where
  sector E C s w := sectorProjectionCLM E C (H E (s,w)) / LocalFactors.polarFactor (s,w)
  right E := by
    refine ⟨17, fun C s w hs hw => ?_⟩
    have hn := polarFactor_ne_zero_right (by linarith : 5 < s.re) (by linarith : 5 < w.re)
    rw [hr E s w hs hw, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hn, sectorProjectionCLM_apply]
    exact sectorCharacterProjection_eq_ellipticColumn E (hN E) C hs.le (by linarith)
  cleared E C z := sectorProjectionCLM E C (H E z)
  entire E C := (sectorProjectionCLM E C).differentiable.comp (hH E)
  cleared_eq E C z hz := by field_simp
  growth E C K hK hU := by
    obtain ⟨M,hM,k,h⟩ := hg E K hK hU
    refine ⟨‖sectorProjectionCLM E C‖ * M, mul_nonneg (norm_nonneg _) hM, k, fun z hz => ?_⟩
    exact ((sectorProjectionCLM E C).le_opNorm (H E z)).trans
      ((mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

end
end AbcLFunctions.DirichletSide
