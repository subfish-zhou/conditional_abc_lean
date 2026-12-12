import AbcLFunctions.FixedJResidue

/-! Uniform residue estimates on the nonexceptional rational CM j-fibres. -/

namespace AbcLFunctions
open WeierstrassCurve
noncomputable section

/-- The rational CM j-invariants other than 0 and 1728. -/
def nonexceptionalCMJ : Finset ℚ :=
  {-262537412640768000, -147197952000, -884736000, -12288000, -884736,
    -32768, -3375, 8000, 54000, 287496, 16581375}

local instance (E : RationalCurve) : E.val.IsElliptic := E.property

/-- One constant covers all eleven j-invariants and every rational curve in
each fibre. The curve may have arbitrarily large conductor. -/
theorem TateLevelFrickeForms.residue_lower_nonexceptionalCMJ (F : TateLevelFrickeForms)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, E.val.j ∈ nonexceptionalCMJ →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E :=
  F.residue_lower_finite_j nonexceptionalCMJ (by decide) (by decide) hδ

end
end AbcLFunctions
