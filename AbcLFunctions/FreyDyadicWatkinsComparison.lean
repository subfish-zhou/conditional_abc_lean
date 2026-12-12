import AbcLFunctions.FreyDyadicLowerSwan
import AbcLFunctions.FreyOddTameWatkins

namespace AbcLFunctions
open Classical WeierstrassCurve.Affine
open scoped TensorProduct Pointwise
noncomputable section

variable (t : AbcTriple)
private abbrev T := primeAdicTateModule 3 (freyGeometricPoints t 2)
private abbrev V := quadraticTensors ℚ_[3] (ℚ_[3] ⊗[ℤ_[3]] T t)
private abbrev layer := dyadicLowerRamification (freyDyadicThreePowerField t ℚ_[2] 1)

private def symAction (g : PadicAlgCl 2 ≃ₐ[ℚ_[2]] PadicAlgCl 2) :=
  SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℚ_[3] _) ∘ₗ
    ((primeAdicTateLinearMap (q := 3)
      (Point.map g.toAlgHom : freyGeometricPoints t 2 →+ freyGeometricPoints t 2)).baseChange ℚ_[3]))

/-- Vectors in the rational symmetric square fixed by every absolute inertia element. -/
def freyDyadicInertiaInvariants : Submodule ℚ_[3] (V t) :=
  ⨅ (g : PadicAlgCl 2 ≃ₐ[ℚ_[2]] PadicAlgCl 2)
    (_ : padicDecompositionElement 2 g ∈ (padicAlgClIntegers 2).inertiaSubgroup ℚ_[2]),
    LinearMap.eqLocus ((symAction t g).toLinearMap.comp (V t).subtype) (V t).subtype

/-- The inertia codimension plus the lower-numbered sum on the three-division field. -/
def freyDyadicArtinSum : ℝ :=
  ((Module.finrank ℚ_[3] (V t) - Module.finrank ℚ_[3] (freyDyadicInertiaInvariants t) : ℕ) : ℝ) +
    ∑' j : ℕ, (Nat.card (layer t (j+1)) : ℝ) / Nat.card (layer t 0) *
      ((Module.finrank ℚ_[3] (V t) -
        Module.finrank ℚ_[3] (Representation.invariants (freyDyadicLowerAction t j)) : ℕ) : ℝ)

theorem freyDyadicArtinSum_le : freyDyadicArtinSum t ≤ 861 := by
  have h := (Nat.sub_le (Module.finrank ℚ_[3] (V t))
    (Module.finrank ℚ_[3] (freyDyadicInertiaInvariants t))).trans
      (freyDyadicSymmetricSquare_finrank_le_three t)
  unfold freyDyadicArtinSum
  exact (add_le_add (show (_ : ℝ) ≤ 3 by exact_mod_cast h)
    (freyDyadicLowerSwanSum_le t)).trans (by norm_num)

/-- The conductor comparison identifies an integer exponent with the actual
inertia codimension and finite wild sum. Its uniform bound then follows internally. -/
theorem theorem1_3_of_watkins_dyadic_comparison (F : TateLevelFrickeForms)
    (e : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} → ℕ)
    (hcomp : ∀ t, (e t : ℝ) = freyDyadicArtinSum t.val)
    (bad : {t : AbcTriple // ¬ IsIntegral ℤ (freyJ t)} → ℕ → List ℂ)
    (hd : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors →
      (bad t p).length ≤ 3)
    (hn : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors →
      ∀ r ∈ bad t p, ‖r‖ ≤ 1)
    (hW : ∀ t, let Q := freyAdjointLevelAtTwo t.val (e t)
      142 ≤ Q → 0.033 / Real.log (Q:ℝ) ≤ ‖F.restoredAdjointValue (freyCurve t.val) (bad t)‖)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  apply theorem1_3_of_watkins_at_two F 861 e _ bad hd hn hW hBSD hLin
  intro t
  exact_mod_cast (hcomp t).trans_le (freyDyadicArtinSum_le t.val)

end
end AbcLFunctions
