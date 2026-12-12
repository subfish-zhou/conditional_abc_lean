import AbcLFunctions.FreyGeometricTamagawa
import EllipticTwistGrowthBridge
import AbcLFunctions.RationalBSDGroups

/-! Theorem 1.3 at the arithmetic conductor level, with the Tamagawa
factors defined as indices of local elliptic-curve point groups. -/

namespace AbcLFunctions

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

noncomputable section

local instance (E : RationalCurve) : NeZero (curveAlgorithmicConductor E) :=
  ⟨curveAlgorithmicConductor_ne_zero E⟩

/-- The modularity input at the specified level, including coefficients at bad primes. -/
structure TateLevelFrickeForms where
  form : ∀ E : RationalCurve, Gamma0WeightTwo (curveAlgorithmicConductor E)
  eigenvalue : RationalCurve → ℂ
  coeff_eq : ∀ E n, (qExpansion 1 (form E)).coeff n = (E.val.LFunction n : ℂ)
  fricke_eq : ∀ E, (form E : ℍ → ℂ) ∣[(2 : ℤ)] TauCeti.frickeGL ℝ (curveAlgorithmicConductor E) =
    eigenvalue E • (form E : ℍ → ℂ)

/-- Both the conductor and the Tamagawa factors are fixed. The Hasse–Weil
continuation is constructed from the form. The order functions are explicit parameters in BSD. -/
def TateLevelFrickeForms.invariants (F : TateLevelFrickeForms)
    (sha tors : RationalCurve → ℕ) (htors : ∀ E, 0 < tors E) : CurveInvariants where
  conductor := curveAlgorithmicConductor
  conductor_pos E := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  lFunction E := ModularForm.L (by decide : (0 : ℤ) < 2) (F.form E)
  lFunction_entire E := (cuspForm_L_eq_elliptic_series E _ (F.form E) (F.coeff_eq E)).1
  lFunction_eq_series E := (cuspForm_L_eq_elliptic_series E _ (F.form E) (F.coeff_eq E)).2
  shaOrder := sha
  torsionOrder := tors
  torsionOrder_pos := htors
  tamagawaProduct := rationalGeometricTamagawaProduct

def TateLevelFrickeForms.toRationalFrickeForms (F : TateLevelFrickeForms)
    (sha tors : RationalCurve → ℕ) (htors : ∀ E, 0 < tors E) :
    RationalFrickeForms (F.invariants sha tors htors) :=
  ⟨F.form, F.eigenvalue, F.coeff_eq, F.fricke_eq⟩

theorem TateLevelFrickeForms.freyEstimates (F : TateLevelFrickeForms)
    (sha tors : RationalCurve → ℕ) (htors : ∀ E, 0 < tors E) :
    FreyEstimates (F.invariants sha tors htors) :=
  FreyEstimates.of_tateConductor_geometricTamagawa (F.invariants sha tors htors)
    (fun _ _ _ => rfl)

/-- The residual analytic hypotheses for the actual conductor-level family. The
Frey estimates and the compact growth of all incomplete twists are proved internally. -/
theorem theorem1_3_of_tateLevelFrickeForms (F : TateLevelFrickeForms)
    (sha tors : RationalCurve → ℕ) (htors : ∀ E, 0 < tors E)
    (D : DoubleDirichlet (F.invariants sha tors htors))
    (ρ : RationalCurve → ℝ) (hρ : ∀ E, CentralResidueClassData D E (ρ E : ℂ))
    (hOrder : CentralFiniteOrder D)
    (R : SymmetricSquareLocalData (fun t => curveAlgorithmicConductor (freyCurve t)) (fun t => ρ (freyCurve t)))
    (hAdj : ∀ t, 0 < R.adjConductor t)
    (hOddAdj : ∀ t p, p ∈ (t.a * t.b * t.c).primeFactors.erase 2 → p ^ 2 ∣ R.adjConductor t)
    (hBSD : (F.invariants sha tors htors).Hypothesis11) (hLindelof : Hypothesis12 D) : AbcConjecture :=
  theorem1_3 (FirstMomentInputs.ofFrickeForms (F.toRationalFrickeForms sha tors htors)
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant ρ hρ hOrder)
    R hAdj hOddAdj (F.freyEstimates sha tors htors) hBSD hLindelof

/-- Internal arithmetic data used to apply the existing first-moment proof. -/
def TateLevelFrickeForms.bsdInvariants (F : TateLevelFrickeForms) : CurveInvariants :=
  F.invariants rationalShaOrder (fun E => max 1 (rationalTorsionOrder E))
    (fun _ => zero_lt_one.trans_le (le_max_left _ _))

/-- Hypothesis 1.1 at the actual groups. The denominator here is the cardinality of
the rational torsion subgroup itself. -/
structure TateLevelFrickeForms.Hypothesis11 (F : TateLevelFrickeForms) : Prop where
  bsd : ∀ E, F.bsdInvariants.centralValue E ≠ 0 →
    F.bsdInvariants.centralValue E =
      (rationalShaOrder E : ℝ) * minimalDifferentialPeriod E * rationalGeometricTamagawaProduct E /
        (rationalTorsionOrder E : ℝ) ^ 2
  goldfeldSzpiro : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ E,
    F.bsdInvariants.centralValue E ≠ 0 →
      (rationalShaOrder E : ℝ) ≤ C * (curveAlgorithmicConductor E : ℝ) ^ (1/2 + ε)

/-- At every curve where the formula is used the torsion order and the Sha order are
nonzero, so the natural cardinal convention also gives the finiteness of both groups. -/
theorem TateLevelFrickeForms.finite_bsd_groups {F : TateLevelFrickeForms} (h : F.Hypothesis11)
    (E : RationalCurve) (hne : F.bsdInvariants.centralValue E ≠ 0) :
    Finite (rationalShaGroup E) ∧ Finite (rationalTorsionGroup E) := by
  have H := h.bsd E hne
  constructor
  · apply rationalShaGroup_finite_of_order_ne_zero
    intro hz
    exact hne (by simpa only [hz, Nat.cast_zero, zero_mul, zero_div] using H)
  · apply rationalTorsionGroup_finite_of_order_ne_zero
    intro hz
    exact hne (by simpa only [hz, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero] using H)

theorem TateLevelFrickeForms.bsdInvariants_hypothesis11 {F : TateLevelFrickeForms} (h : F.Hypothesis11) :
    F.bsdInvariants.Hypothesis11 := by
  refine ⟨fun E hne => ?_, h.goldfeldSzpiro⟩
  have H := h.bsd E hne
  have ht : 1 ≤ rationalTorsionOrder E := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro hz
    exact hne (by simpa only [hz, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), div_zero] using H)
  change F.bsdInvariants.centralValue E = _ / ((max 1 (rationalTorsionOrder E) : ℕ) : ℝ)^2
  rw [max_eq_right ht]
  exact H

/-- Conditional endpoint with both BSD groups and the geometric Tamagawa product fixed.
All remaining mathematical inputs occur explicitly before the two numbered hypotheses. -/
theorem theorem1_3_geometric (F : TateLevelFrickeForms) (D : DoubleDirichlet F.bsdInvariants)
    (ρ : RationalCurve → ℝ) (hρ : ∀ E, CentralResidueClassData D E (ρ E : ℂ))
    (hOrder : CentralFiniteOrder D)
    (R : SymmetricSquareLocalData (fun t => curveAlgorithmicConductor (freyCurve t)) (fun t => ρ (freyCurve t)))
    (hAdj : ∀ t, 0 < R.adjConductor t)
    (hOddAdj : ∀ t p, p ∈ (t.a * t.b * t.c).primeFactors.erase 2 → p ^ 2 ∣ R.adjConductor t)
    (hBSD : F.Hypothesis11) (hLindelof : Hypothesis12 D) : AbcConjecture :=
  theorem1_3_of_tateLevelFrickeForms F _ _ _ D ρ hρ hOrder R hAdj hOddAdj
    (F.bsdInvariants_hypothesis11 hBSD) hLindelof

end
end AbcLFunctions
