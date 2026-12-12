import AbcLFunctions.DoubleDirichlet
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Field.Basic

/-! Cancellation at the intersection of the two polar divisors in Lemma 3.3. -/

open Filter Set
open scoped Topology

namespace AbcLFunctions

theorem central_polarFactor (w : ℂ) :
    LocalFactors.polarFactor ((1 / 2 : ℂ), w) = w ^ 2 * (w - 1) ^ 2 := by
  simp only [LocalFactors.polarFactor, LocalFactors.polarCoordinate]
  ring

/-- The regularization on the central slice, with the nonvanishing factor `w²` removed. -/
theorem DoubleDirichlet.central_regularization {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G ({0}ᶜ : Set ℂ) ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 → G w = (w - 1) ^ 2 * D.Z E (1 / 2) w := by
  obtain ⟨F, hF, heq⟩ := D.regularized_entire E
  let S : ℂ → ℂ := fun w => F ((1 / 2 : ℂ), w)
  have hS : Differentiable ℂ S :=
    hF.comp (Differentiable.prodMk (differentiable_const (1 / 2 : ℂ)) differentiable_id)
  refine ⟨fun w => S w / w ^ 2, ?_, ?_⟩
  · intro w hw
    exact (hS.analyticAt w).div (analyticAt_id.pow 2) (pow_ne_zero _ hw)
  · intro w hw₀ hw₁
    have hd : LocalFactors.polarFactor ((1 / 2 : ℂ), w) ≠ 0 := by
      rw [central_polarFactor]
      exact mul_ne_zero (pow_ne_zero _ hw₀) (pow_ne_zero _ (sub_ne_zero.mpr hw₁))
    dsimp [S]
    rw [heq _ hd, central_polarFactor]
    field_simp

/-- The finite residue limit removes the double pole and makes subtraction of the simple
principal part holomorphic on the central slice away from zero. -/
theorem DoubleDirichlet.central_laurent {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve) (ρ : ℂ)
    (hρ : Tendsto (fun w : ℂ => (w - 1) * D.Z E (1 / 2) w) (𝓝[≠] 1) (𝓝 ρ)) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H ({0}ᶜ : Set ℂ) ∧
      ∀ w : ℂ, w ≠ 0 → w ≠ 1 → D.Z E (1 / 2) w = H w + ρ / (w - 1) := by
  obtain ⟨G, hG, hreg⟩ := D.central_regularization E
  have h₁ : (1 : ℂ) ∈ ({0}ᶜ : Set ℂ) := by simp
  have hne₀ : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), w ≠ 0 :=
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero)
  have hne₁ : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), w ≠ 1 := self_mem_nhdsWithin
  have ht : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] 1) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ => w - 1) := continuous_id.sub continuous_const
    have hc' : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] 1) (𝓝 ((1 : ℂ) - 1)) :=
      hc.continuousAt.continuousWithinAt
    simpa only [sub_self] using hc'
  have hlimG : Tendsto G (𝓝[≠] 1) (𝓝 0) := by
    have h := ht.mul hρ
    rw [zero_mul] at h
    refine h.congr' ?_
    filter_upwards [hne₀, hne₁] with w hw₀ hw₁
    rw [hreg w hw₀ hw₁, pow_two, mul_assoc]
  have hG₁ : G 1 = 0 :=
    tendsto_nhds_unique (hG _ h₁).continuousAt.continuousWithinAt hlimG
  let A := dslope G (1 : ℂ)
  have hA : AnalyticOnNhd ℂ A ({0}ᶜ : Set ℂ) := hG.dslope 1
  have hA_eq (w : ℂ) (hw₀ : w ≠ 0) (hw₁ : w ≠ 1) :
      A w = (w - 1) * D.Z E (1 / 2) w := by
    have hl := sub_smul_dslope G 1 w
    change (w - 1) * A w = G w - G 1 at hl
    rw [hreg w hw₀ hw₁, hG₁, sub_zero, pow_two, mul_assoc] at hl
    exact mul_left_cancel₀ (sub_ne_zero.mpr hw₁) hl
  have hA₁ : A 1 = ρ := by
    have hlimA : Tendsto A (𝓝[≠] (1 : ℂ)) (𝓝 ρ) := by
      refine hρ.congr' ?_
      filter_upwards [hne₀, hne₁] with w hw₀ hw₁
      exact (hA_eq w hw₀ hw₁).symm
    exact tendsto_nhds_unique (hA _ h₁).continuousAt.continuousWithinAt hlimA
  refine ⟨dslope A 1, hA.dslope 1, fun w hw₀ hw₁ => ?_⟩
  have hl := sub_smul_dslope A 1 w
  change (w - 1) * dslope A 1 w = A w - A 1 at hl
  rw [hA_eq w hw₀ hw₁, hA₁] at hl
  have hdiv : (w - 1) * (ρ / (w - 1)) = ρ := by
    field_simp
  apply mul_left_cancel₀ (sub_ne_zero.mpr hw₁)
  rw [mul_add, hl, hdiv, sub_add_cancel]

/-- At the transverse intersection, the diagonal first derivative is the sum
of the two partial derivatives. This avoids an iterated limit of the unregularized series. -/
theorem diagonal_hasDerivAt {F : ℂ × ℂ → ℂ} {r₁ r₂ : ℂ}
    (hF : DifferentiableAt ℂ F (0, 0))
    (h₁ : HasDerivAt (fun t : ℂ => F (t, 0)) r₁ 0)
    (h₂ : HasDerivAt (fun t : ℂ => F (0, t)) r₂ 0) :
    HasDerivAt (fun t : ℂ => F (t, t)) (r₁ + r₂) 0 := by
  let L := fderiv ℂ F (0, 0)
  have hL : HasFDerivAt F L (0, 0) := hF.hasFDerivAt
  have hid : HasDerivAt (fun t : ℂ => t) (1 : ℂ) 0 := hasDerivAt_id 0
  have hc : HasDerivAt (fun _ : ℂ => (0 : ℂ)) (0 : ℂ) 0 := hasDerivAt_const 0 0
  have hparam1 : HasDerivAt (fun t : ℂ => (t, (0 : ℂ))) ((1 : ℂ), (0 : ℂ)) 0 :=
    HasDerivAt.prodMk hid hc
  have hparam2 : HasDerivAt (fun t : ℂ => ((0 : ℂ), t)) ((0 : ℂ), (1 : ℂ)) 0 :=
    HasDerivAt.prodMk hc hid
  have hparamDiag : HasDerivAt (fun t : ℂ => (t, t)) ((1 : ℂ), (1 : ℂ)) 0 :=
    HasDerivAt.prodMk hid hid
  have hleft : HasDerivAt (fun t : ℂ => F (t, 0)) (L (1, 0)) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hparam1 rfl
  have hright : HasDerivAt (fun t : ℂ => F (0, t)) (L (0, 1)) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hparam2 rfl
  have hdiag : HasDerivAt (fun t : ℂ => F (t, t)) (L (1, 1)) 0 :=
    hL.comp_hasDerivAt_of_eq 0 hparamDiag rfl
  rw [← hleft.unique h₁, ← hright.unique h₂, ← L.map_add]
  simpa using hdiag

/-- The residue of the diagonal slice is the sum of the residues of the two
divisors, given the derivatives of the cleared numerator along the axes. -/
theorem residue_of_transverse_poles {F : ℂ × ℂ → ℂ} {Z : ℂ → ℂ} {r₁ r₂ : ℂ}
    (hF : DifferentiableAt ℂ F (0, 0)) (hzero : F (0, 0) = 0)
    (h₁ : HasDerivAt (fun t : ℂ => F (t, 0)) r₁ 0)
    (h₂ : HasDerivAt (fun t : ℂ => F (0, t)) r₂ 0)
    (hdiag : ∀ᶠ t : ℂ in 𝓝[≠] 0, F (t, t) = t ^ 2 * Z t) :
    Tendsto (fun t : ℂ => t * Z t) (𝓝[≠] 0) (𝓝 (r₁ + r₂)) := by
  refine (hasDerivAt_iff_tendsto_slope.mp (diagonal_hasDerivAt hF h₁ h₂)).congr' ?_
  filter_upwards [hdiag, (self_mem_nhdsWithin : ∀ᶠ t : ℂ in 𝓝[≠] 0, t ≠ 0)] with t hdt ht
  rw [slope_def_field, sub_zero, hzero, sub_zero, hdt]
  field_simp

end AbcLFunctions
