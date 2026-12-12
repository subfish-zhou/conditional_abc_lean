import AbcLFunctions.FreyCharacterRightContinuation

namespace AbcLFunctions
open DirichletSide
open scoped BigOperators
noncomputable section

/-- Summing the square-class sectors at a fixed sign extracts the trivial first character. -/
theorem sum_sectorCharacterProjection_sign {I : CurveInvariants} (E : RationalCurve)
    (b : Bool) (v : CurveCharacterVector I E) :
    ∑ C : CurveResidueClasses I E, sectorCharacterProjection E (b,C) v =
      v 0 (ellipticSignCharacter E b) := by
  classical
  have ho (ψ : ProjectionChar (CurveResidueClasses I E)) :
      ∑ C : CurveResidueClasses I E, ψ (Additive.ofMul C) =
        if ψ = 0 then (Fintype.card (CurveResidueClasses I E) : ℂ) else 0 := by
    calc
      _ = ∑ a : Additive (CurveResidueClasses I E), ψ a :=
        Fintype.sum_equiv Additive.ofMul _ _ (fun _ => rfl)
      _ = _ := by simpa only [Fintype.card_additive] using
                    AddChar.sum_eq_ite (A := Additive (CurveResidueClasses I E)) (R := ℂ) ψ
  have hn : (Fintype.card (CurveResidueClasses I E) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold sectorCharacterProjection
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ho]
  simp [ite_mul, hn]

/-- The cleared continuation of the paper's double series is the mean of two actual rows. -/
theorem TateLevelFrickeForms.paper_clearedAverage_eq_rows (F : TateLevelFrickeForms)
    (E : RationalCurve) (z : ℂ × ℂ) :
    F.paperSectors.clearedAverage E z =
      (F.paperCharacterRegularization E z 0 (ellipticSignCharacter E true) +
       F.paperCharacterRegularization E z 0 (ellipticSignCharacter E false)) / 2 := by
  classical
  change (∑ C : CurveResidueSector F.bsdInvariants E,
    sectorProjectionCLM E C (F.paperCharacterRegularization E z)) / 2 = _
  simp_rw [sectorProjectionCLM_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_sectorCharacterProjection_sign]
  simp [add_comm]

/-- Away from the poles, uniform bounds on the two unregularized rows bound the paper's series. -/
theorem TateLevelFrickeForms.paper_Z_norm_le_of_sign_rows (F : TateLevelFrickeForms)
    (E : RationalCurve) (s w : ℂ) (hp : LocalFactors.polarFactor (s,w) ≠ 0) (B : ℝ)
    (hb : ∀ b : Bool, ‖F.paperCharacterRegularization E (s,w) 0 (ellipticSignCharacter E b) /
      LocalFactors.polarFactor (s,w)‖ ≤ B) : ‖F.paperDoubleDirichlet.Z E s w‖ ≤ B := by
  let p := LocalFactors.polarFactor (s,w)
  let f (b : Bool) := F.paperCharacterRegularization E (s,w) 0 (ellipticSignCharacter E b)
  have hc := F.paperSectors.clearedAverage_eq E (s,w) hp
  change F.paperSectors.clearedAverage E (s,w) = p * F.paperDoubleDirichlet.Z E s w at hc
  rw [F.paper_clearedAverage_eq_rows] at hc
  change (f true + f false)/2 = p * F.paperDoubleDirichlet.Z E s w at hc
  have hz : F.paperDoubleDirichlet.Z E s w = (f true / p + f false / p)/2 := by
    rw [← add_div]
    field_simp [show p ≠ 0 from hp] at hc ⊢
    linear_combination -hc
  rw [hz, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  exact (norm_add_le ..).trans ((add_le_add (hb true) (hb false)).trans_eq (by ring))

/-- Conjecture 2.2 on the actual signed, character-weighted continuations. -/
def TateLevelFrickeForms.projectionLindelof (F : TateLevelFrickeForms) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧
    ∀ (E : RationalCurve) (b : Bool)
      (ψ : ProjectionChar (CurveResidueClasses F.bsdInvariants E)) (t : ℝ),
      ‖F.paperCharacterRegularization E (1/2,criticalLine t) ψ (ellipticSignCharacter E b) /
        LocalFactors.polarFactor (1/2,criticalLine t)‖ ≤
        C * (curveAlgorithmicConductor E : ℝ)^ε * (1+|t|)^A

/-- Proposition 2.3 for the paper's series, with the same two constants as in
the bound on the projected rows. -/
theorem TateLevelFrickeForms.paper_proposition2_3 (F : TateLevelFrickeForms)
    (H : F.projectionLindelof) : Hypothesis12 F.paperDoubleDirichlet := by
  intro ε hε
  obtain ⟨C,hC,A,hA,h⟩ := H ε hε
  refine ⟨C,hC,A,hA,fun E t => ?_⟩
  have h₀ : criticalLine t ≠ 0 := fun he => by
    have := congrArg Complex.re he
    norm_num at this
  have h₁ : criticalLine t ≠ 1 := fun he => by
    have := congrArg Complex.re he
    norm_num at this
  rw [zero_add]
  apply F.paper_Z_norm_le_of_sign_rows E (1/2) (criticalLine t)
  · rw [central_polarFactor]
    exact mul_ne_zero (pow_ne_zero _ h₀) (pow_ne_zero _ (sub_ne_zero.mpr h₁))
  · exact fun b => h E b 0 t

end
end AbcLFunctions
