import AbcLFunctions.SectorResidueOverlap

/-! Assemble the central residue using extensions of the actual class projections. -/

namespace AbcLFunctions
open Filter
open scoped BigOperators Topology

noncomputable section

theorem ellipticSectorSum_eq_initial {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E) {s w : ℂ} (hs : 2 < s.re) (hw : 2 ≤ w.re) :
    (∑ C : CurveResidueSector I E, ellipticColumnSum I.dirichletInputs E
      (ellipticColumnSectorWeight E C) (s,w)) = ∑' i, I.dirichletInputs.term E s w i := by
  classical
  let P := I.dirichletInputs
  obtain ⟨M,hM,hbound⟩ := initialSeries_normalConvergence_two P E (rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN)
  have hsum (C : CurveResidueSector I E) (_ : C ∈ Finset.univ) :
      Summable (fun i => ellipticColumnSectorWeight E C i * P.term E s w i) := by
    refine hM.of_norm_bounded (fun i => ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ellipticColumnSectorWeight_norm_le_one E C i)).trans
      (hbound i s w hs hw)
  unfold ellipticColumnSum
  change (∑ C : CurveResidueSector I E, ∑' i, ellipticColumnSectorWeight E C i * P.term E s w i) = _
  rw [← Summable.tsum_finsetSum hsum]
  apply tsum_congr
  intro i
  by_cases hi : SeriesIndex (I.conductor E) i
  · simp [ellipticColumnSectorWeight, hi, ite_mul, P]
  · simp [ellipticColumnSectorWeight, hi, DirichletInputs.term]

/-- Continuation preserves the classwise average. Each sector need only agree with
its defining column in some common right half-plane. -/
theorem sector_average_of_actual_extensions {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (Z : CurveResidueSector I E → ℂ → ℂ → ℂ)
    (hreg : ∀ C, ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, LocalFactors.polarFactor z ≠ 0 →
      H z = LocalFactors.polarFactor z * Z C z.1 z.2) {B : ℝ}
    (hcols : ∀ C (s w : ℂ), B < s.re → B < w.re →
      Z C s w = ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s,w))
    {z : ℂ × ℂ} (hz : LocalFactors.polarFactor z ≠ 0) :
    D.Z E z.1 z.2 = (∑ C, Z C z.1 z.2) / 2 := by
  classical
  choose H hH he using hreg
  obtain ⟨F,hF,hregF⟩ := D.regularized_entire E
  obtain ⟨T,hT⟩ := D.eq_series E
  let G (z : ℂ × ℂ) := (∑ C, H C z) / 2
  have hG : Differentiable ℂ G := by
    dsimp only [G]
    have hs : Differentiable ℂ (fun z : ℂ × ℂ => ∑ C : CurveResidueSector I E, H C z) :=
      Differentiable.fun_sum (u := Finset.univ) (fun C _ => hH C)
    simpa only [div_eq_mul_inv] using hs.mul_const (2 : ℂ)⁻¹
  have hg (z : ℂ × ℂ) (h : LocalFactors.polarFactor z ≠ 0) :
      G z = LocalFactors.polarFactor z * ((∑ C, Z C z.1 z.2) / 2) := by
    simp only [G, fun C => he C z h, ← Finset.mul_sum, mul_div_assoc]
  let b := max 5 (max T B)
  have hr (s w : ℂ) (hs : b < s.re) (hw : b < w.re) : F (s,w) = G (s,w) := by
    have hs5 := (le_max_left 5 (max T B)).trans_lt hs
    have hw5 := (le_max_left 5 (max T B)).trans_lt hw
    have h := polarFactor_ne_zero_right hs5 hw5
    rw [hg _ h, hregF _ h, (hT s w ((le_max_left T B |>.trans (le_max_right 5 _)).trans_lt hs)
      ((le_max_left T B |>.trans (le_max_right 5 _)).trans_lt hw)).2]
    simp only [fun C => hcols C s w ((le_max_right T B |>.trans (le_max_right 5 _)).trans_lt hs)
      ((le_max_right T B |>.trans (le_max_right 5 _)).trans_lt hw), ellipticSectorSum_eq_initial E hN
        (by linarith : 2 < s.re) (by linarith : 2 ≤ w.re), D.inputs.term_eq I.dirichletInputs E]
  have hn (s : ℂ) (hs : b < s.re) : (fun w => F (s,w)) = (fun w => G (s,w)) :=
    entire_eq_of_eq_rightHalfPlane (hF.comp (by fun_prop)) (hG.comp (by fun_prop)) b (hr s · hs)
  have hall : (fun s => F (s,z.2)) = (fun s => G (s,z.2)) :=
    entire_eq_of_eq_rightHalfPlane (hF.comp (by fun_prop)) (hG.comp (by fun_prop)) b
      (fun s hs => congrFun (hn s hs) z.2)
  exact mul_left_cancel₀ hz ((hregF z hz).symm.trans ((congrFun hall z.1).trans (hg z hz)))

/-- Construct the residue interface from the original class continuations, their
first reflection, and an analytic continuation of the incomplete Euler product. -/
def CentralResidueClassData.ofActualSectors {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E)
    (Z : CurveResidueSector I E → ℂ → ℂ → ℂ)
    (hreg : ∀ C, ∃ H : ℂ × ℂ → ℂ, Differentiable ℂ H ∧ ∀ z, LocalFactors.polarFactor z ≠ 0 →
      H z = LocalFactors.polarFactor z * Z C z.1 z.2) {B : ℝ}
    (hcols : ∀ C (s w : ℂ), B < s.re → B < w.re →
      Z C s w = ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s,w))
    (A : ℂ → ℂ) (hA : DifferentiableOn ℂ A {s | 1/4 < s.re})
    (heuler : ∀ s : ℂ, B < s.re → A s =
      (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        DirichletSide.symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E)
          (residueClassModulus I E) s)
    (b : CurveResidueSector I E → ℂ → ℂ)
    (hb : ∀ C, ContinuousAt (b C) (1/2 : ℂ))
    (e : ℤˣ → ℝ) (χ : CurveResidueClasses I E → ℕ → ℝ)
    (he : ∀ C, b C (1/2) =
      (rootNumberByClass ((2 * I.conductor E).primeFactors)
        (integerUnitSquareClass (residueClassModulus I E))
        (modFourSquareClassChar (four_dvd_residueClassModulus I E)) e
        (residueTwistConductor I E) χ C : ℂ))
    (hfe : ∀ C (z : ℂ × ℂ), 0 < z.1.re → z.1.re < 1 → LocalFactors.polarFactor z ≠ 0 →
      Z C z.1 z.2 = b C z.1 * Z C (LocalFactors.reflectA z).1 (LocalFactors.reflectA z).2) :
    CentralResidueClassData D E (A (1/2)) where
  sector := Z
  dirichletAxis := A
  reflectionFactor := b
  baseRootNumber := e
  localCharacter := χ
  sector_average := by
    have hn : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), w ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
    filter_upwards [hn, (self_mem_nhdsWithin : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), w ≠ 1)] with w hw0 hw1
    apply sector_average_of_actual_extensions D E hN Z hreg hcols (z := (1/2,w))
    rw [central_polarFactor]
    exact mul_ne_zero (pow_ne_zero _ hw0) (pow_ne_zero _ (sub_ne_zero.mpr hw1))
  dirichletAxis_continuous := (hA.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (by norm_num [Complex.div_ofNat_re] : (1/4 : ℝ) < (1/2 : ℂ).re))).continuousAt
  reflectionFactor_continuous := hb
  dirichletAxis_center := rfl
  rootNumber_formula := he
  sector_cleared := hreg
  sector_reflection := hfe
  dirichletAxis_residue C s hs hs₁ := by
    obtain ⟨H,hH,hrel⟩ := hreg C
    exact DirichletSide.ellipticSector_axis_residue_near_center E hN C hH hrel hA (hcols C) heuler hs hs₁

end
end AbcLFunctions
