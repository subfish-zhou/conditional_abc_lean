import AbcLFunctions.PrimitiveResidueOverlap
import AbcLFunctions.EllipticSectorProjection
import SquareClassGroup

/-! The right half-plane of the classwise residue identity (3.9). -/

namespace AbcLFunctions.DirichletSide

open Filter
open scoped BigOperators Topology
open Classical

noncomputable section

private theorem squareClassDirichletCharacter_eq_one_iff {m : ℕ}
    (ψ : ProjectionChar (UnitSquareClass m)) : squareClassDirichletCharacter ψ = 1 ↔ ψ = 0 := by
  constructor
  · intro h
    ext C
    obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (unitSquareSubgroup m) (Additive.toMul C)
    change unitSquareClassMap m u = Additive.toMul C at hu
    have hval := squareClassDirichletCharacter_apply_coe ψ u
    rw [h, MulChar.one_apply_coe, hu] at hval
    exact hval.symm
  · rintro rfl
    ext u
    rw [squareClassDirichletCharacter_apply_coe, MulChar.one_apply_coe, AddChar.zero_apply]

/-- The actual elliptic restriction to a sign and a unit square class extends to
`w=1` after removing its simple pole. Every sector has the same residue. -/
theorem ellipticSector_continuation_at_one {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) (C : CurveResidueSector I E)
    {R : ℝ} (hR : 5 ≤ R) {s : ℂ} (hs : 6 * R + 20 ≤ s.re) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | ‖w‖ < R} ∧
      (∀ w : ℂ, 3 ≤ w.re → G w = (w-1) *
        ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s,w)) ∧
      G 1 = ((∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E)
          (residueClassModulus I E) s) / (Fintype.card (CurveResidueClasses I E) : ℂ) := by
  classical
  let : Finite (Additive (CurveResidueClasses I E)) := Finite.of_fintype (CurveResidueClasses I E)
  let : Fintype (ProjectionChar (CurveResidueClasses I E)) :=
    @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance ‹_›
  let m := residueClassModulus I E
  let P := I.dirichletInputs
  let σ : ℤ := if C.1 then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp [σ]; split <;> simp
  let χ (ψ : ProjectionChar (CurveResidueClasses I E)) : DirichletCharacter ℂ m :=
    squareClassDirichletCharacter ψ
  let K := (Fintype.card (CurveResidueClasses I E) : ℂ)
  let A := (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
    symmetricSquareAxisSeries (P.alpha E) (P.beta E) m s
  let g (ψ : ProjectionChar (CurveResidueClasses I E)) := clearedSignedRowSum P E (χ ψ) σ s
  have hh (ψ : ProjectionChar (CurveResidueClasses I E)) := signedColumn_continuation_at_one E hN
    (χ ψ) (squareClassDirichletCharacter_isQuadratic ψ) hσ hR hs
  let G := fun w : ℂ => K⁻¹ * ∑ ψ : ProjectionChar (CurveResidueClasses I E), ψ (Additive.ofMul C.2) * g ψ w
  refine ⟨G, (DifferentiableOn.fun_sum fun ψ _ => ((hh ψ).1).const_mul (ψ (Additive.ofMul C.2))).const_mul K⁻¹, ?_, ?_⟩
  · intro w hw
    have hs17 : 17 ≤ s.re := by linarith
    have hg := rationalPlaceGoodAt_of_algorithmicConductor_dvd E hN
    obtain ⟨M,hM,hbound⟩ := initialSeries_normalConvergence_two P E hg
    let J := {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime (2 * I.conductor E)}
    let f (i : J) : ℤ × ℕ := ((if C.1 then (i.val.1 : ℤ) else -(i.val.1 : ℤ)),i.val.2)
    have hfi : Function.Injective f := by
      intro i j hij
      apply Subtype.ext
      apply Prod.ext
      · have he := congrArg (fun k : ℤ × ℕ => k.1.natAbs) hij
        cases h : C.1 <;> simpa [f, h] using he
      · exact congrArg (fun p : ℤ × ℕ => p.2) hij
    have habs : Summable (fun i : J => ‖P.term E s w (f i)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbound (f i) s w (by linarith) (by linarith))
        (hM.comp_injective hfi)
    rw [ellipticColumn_sectorSum_eq_character_average P E C s w habs]
    dsimp only [G, K]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ψ _
    rw [show g ψ w = _ from (hh ψ).2.1 w hw, ← mul_assoc, mul_comm (ψ _) (w-1), mul_assoc]
    congr 2
    refine (signedColumnSum_eq_wSectorSeries P E (χ ψ) hσ hg hs17 hw).trans ?_
    refine (squarefreeTwistSum_eq_wSectorSeries P E (χ ψ) (squareClassDirichletCharacter_isQuadratic ψ)
      hσ hg hs17 hw).symm.trans ?_
    apply tsum_congr
    intro i
    have hco := coprime_residueClassModulus E (Nat.coprime_mul_iff_left.mp i.property.2.2).1
    have he := squareClassDirichletCharacter_apply_coe ψ (ZMod.unitOfCoprime i.val.1 hco)
    rw [ZMod.coe_unitOfCoprime] at he
    change (χ ψ) (i.val.1 : ZMod m) * P.term E s w (σ * (i.val.1 : ℤ), i.val.2) = _
    rw [show (χ ψ) (i.val.1 : ZMod m) = _ from he]
    cases h : C.1 <;> simp only [σ, h, Bool.false_eq_true, ite_false, ite_true, neg_mul, one_mul] <;> rfl
  · have hv (ψ : ProjectionChar (CurveResidueClasses I E)) : g ψ 1 = if ψ = 0 then A else 0 := by
      have he : χ ψ = 1 ↔ ψ = 0 := squareClassDirichletCharacter_eq_one_iff ψ
      exact ((hh ψ).2.2).trans (if_congr he rfl rfl)
    change K⁻¹ * (∑ ψ : ProjectionChar (CurveResidueClasses I E), ψ (Additive.ofMul C.2) * g ψ 1) = A / K
    simp only [hv, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      AddChar.zero_apply, one_mul]
    rw [div_eq_mul_inv, mul_comm]

/-- The classwise identity (3.9) near the central crossing. The continuation of
the actual elliptic sector and holomorphy of the axis value imply its residue;
no sector residue or iterated limit is an input. -/
theorem ellipticSector_axis_residue_near_center {I : CurveInvariants} (E : RationalCurve)
    (hN : curveAlgorithmicConductor E ∣ 2 * I.conductor E) (C : CurveResidueSector I E)
    {Z : ℂ → ℂ → ℂ} {H : ℂ × ℂ → ℂ} (hH : Differentiable ℂ H)
    (hreg : ∀ z, LocalFactors.polarFactor z ≠ 0 → H z = LocalFactors.polarFactor z * Z z.1 z.2)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A {s | 1/4 < s.re}) {B : ℝ}
    (hcolumn : ∀ s w : ℂ, B < s.re → B < w.re →
      Z s w = ellipticColumnSum I.dirichletInputs E (ellipticColumnSectorWeight E C) (s,w))
    (hvalue : ∀ s : ℂ, B < s.re → A s =
      (∏ p ∈ (2 * I.conductor E).primeFactors, (1 - (p : ℂ)⁻¹)) *
        symmetricSquareAxisSeries (I.dirichletInputs.alpha E) (I.dirichletInputs.beta E)
          (residueClassModulus I E) s)
    {s : ℂ} (hs : ‖2*s-1‖ < (1/2 : ℝ)) (hs₁ : s ≠ 1/2) :
    Tendsto (fun w : ℂ => (w-1) * Z s w) (𝓝[≠] (1 : ℂ))
      (𝓝 (A s / (Fintype.card (CurveResidueClasses I E) : ℂ))) := by
  let t := max B 5 + 1
  let R := t + 1
  have ht : max B 5 < t := lt_add_one _
  have ht5 := (le_max_right B 5).trans_lt ht
  have hR : 5 ≤ R := by dsimp [R]; linarith
  have hsRe : 1/4 < s.re := by
    have h := (abs_lt.mp ((Complex.abs_re_le_norm (2*s-1)).trans_lt hs)).1
    norm_num [Complex.sub_re, Complex.mul_re] at h
    linarith
  refine continue_dirichletAxis_residue hH hreg (hA.div_const _)
    (B := max B (6*R+20)) ?_ s hsRe (fun h => by norm_num [h] at hsRe) hs₁
  intro u hu
  have huB := (le_max_left B _).trans_lt hu
  have huR := (le_max_right B _).trans_lt hu
  have hu1 : 1 < u.re := by linarith
  obtain ⟨G,hG,hmatch,hG₁⟩ := ellipticSector_continuation_at_one E hN C hR huR.le
  rw [hvalue u huB, ← hG₁]
  refine residue_of_disk_overlap hH hreg (fun h => by norm_num [h] at hu1)
    (fun h => by norm_num [h,Complex.div_ofNat_re] at hu1) (by linarith : 1 < R) hG
    (z := (t : ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]; exact lt_add_one _) ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show max B 5 < (t : ℂ).re from ht)] with w hw
  have hw5 := (le_max_right B 5).trans_lt hw
  have hv : 1 < (LocalFactors.polarCoordinate (u,w)).re := by
    simp [LocalFactors.polarCoordinate,Complex.mul_re]
    linarith
  have hw₀ : w ≠ 0 := fun h => by norm_num [h] at hw5
  have hw₁ : w ≠ 1 := fun h => by norm_num [h] at hw5
  have hv₀ : LocalFactors.polarCoordinate (u,w) ≠ 0 := fun h => by norm_num [h] at hv
  have hv₁ : LocalFactors.polarCoordinate (u,w) ≠ 1 := fun h => by simp [h] at hv
  exact ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero hw₀ (sub_ne_zero.mpr hw₁.symm)) hv₀)
    (sub_ne_zero.mpr hv₁.symm), (hmatch w (by linarith)).trans
      (congrArg ((w-1)*·) (hcolumn u w huB ((le_max_left B 5).trans_lt hw)).symm)⟩

end
end AbcLFunctions.DirichletSide
