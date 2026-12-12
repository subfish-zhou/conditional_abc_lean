import AbcLFunctions.ActualRankinSquareEuler
import AbcLFunctions.ActualAdjointGrowth
import AbcLFunctions.AdjointRamifiedFactors
import AbcLFunctions.AdjointReflectedGrowth
import AbcLFunctions.ActualAnalyticMain
import AbcLFunctions.CurveArtinConductors

/-! Construction of the full normalized adjoint data from the local factors,
the Artin conductor and the reflection on the common strip. -/
namespace AbcLFunctions
open Set
noncomputable section

def AdjointRamifiedFactors.rightBranch {F : TateLevelFrickeForms} {E : RationalCurve}
    (R : AdjointRamifiedFactors F.bsdInvariants E) (S : ActualSectorContinuations F.bsdInvariants) : ℂ → ℂ :=
  actualAdjointRight (S.doubleDirichlet F.conductor_dvd_twice) F E (F.conductor_dvd_twice E) R.root R.bad_norm

/-- Reflection of the fixed right branch on the overlap of the two continuations. -/
def AdjointOverlapReflection (F : TateLevelFrickeForms) (S : ActualSectorContinuations F.bsdInvariants)
    (E : RationalCurve) (Q : ℕ) (R : AdjointRamifiedFactors F.bsdInvariants E) (ε : ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 →
    R.rightBranch (F := F) S s = adjointReflected Q ε (R.rightBranch (F := F) S) s

/-- The local conductor, the omitted Euler factors, and their unit root number. -/
structure SymmetricSquareReflectionData (I : CurveInvariants) (E : RationalCurve)
    (reflects : ℕ → AdjointRamifiedFactors I E → ℂ → Prop) where
  artin : CurveArtinConductors E
  ramified : AdjointRamifiedFactors I E
  epsilon : ℂ
  epsilon_norm : ‖epsilon‖ = 1
  reflection : reflects artin.conductor ramified epsilon

/-- The finite local data and the scalar functional equation for the right branch
constructed from the double Dirichlet series. -/
abbrev CurveSymmetricSquareInput (F : TateLevelFrickeForms)
    (S : ActualSectorContinuations F.bsdInvariants) (E : RationalCurve) :=
  SymmetricSquareReflectionData F.bsdInvariants E (AdjointOverlapReflection F S E)

namespace CurveSymmetricSquareInput
variable {F : TateLevelFrickeForms} {S : ActualSectorContinuations F.bsdInvariants} {E : RationalCurve}
    (A : CurveSymmetricSquareInput F S E)

private theorem exists_continuation :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z : ℂ, 0 < z.re → H z = A.ramified.rightBranch (F := F) S z) ∧
      ∀ z : ℂ, z.re < 1 → H z = adjointReflected A.artin.conductor A.epsilon H z := by
  have hpos : (0:ℝ) < A.artin.conductor := by exact_mod_cast Nat.pos_of_ne_zero A.artin.conductor_ne_zero
  exact exists_entire_adjoint_of_overlap_with_reflection hpos A.epsilon (A.ramified.rightBranch (F := F) S)
    (actualAdjointRight_spec (S.doubleDirichlet F.conductor_dvd_twice) F E (F.conductor_dvd_twice E) A.ramified.root A.ramified.bad_norm).1 A.reflection

def continuation : ℂ → ℂ := A.exists_continuation.choose

/-- Extract the real central value, the roots, the entire continuation and its
strip growth from the double series and the reflection on the critical strip. -/
def adjointData : AdjointLData (A.artin.conductor : ℝ) (A.continuation 1).re := by
  let H := A.continuation
  let R := actualAdjointRoots (I := F.bsdInvariants) E A.ramified.root
  have spec := A.exists_continuation.choose_spec
  change Differentiable ℂ H ∧ _ at spec
  have hH := spec.1
  have hright := spec.2.1
  have hleft := spec.2.2
  have matchRight := (actualAdjointRight_spec (S.doubleDirichlet F.conductor_dvd_twice) F E
    (F.conductor_dvd_twice E) A.ramified.root A.ramified.bad_norm).2
  let B := matchRight.choose
  have hB := matchRight.choose_spec
  have hmatch (s : ℂ) (hs : max B 1 < s.re) :
      H s = ∏' p : Nat.Primes, symmetricSquareEulerFactor R p s :=
    (hright s (zero_lt_one.trans ((le_max_right B 1).trans_lt hs))).trans (hB s ((le_max_left B 1).trans_lt hs))
  have hp (s : ℂ) (hs : max B 1 < s.re) : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p s) (H s) := by
    rw [hmatch s hs]
    exact (multipliable_symmetricSquareEulerFactor R A.ramified.degree_le A.ramified.root_norm
      ((le_max_right B 1).trans_lt hs)).hasProd
  have hg := actual_adjoint_right_strip_growth S F.conductor_dvd_twice E H hH R A.ramified.root_norm
    (fun p _ hc => actualAdjointRoots_at_unomitted E A.ramified.root hc) hp
  have hpos : (0:ℝ) < A.artin.conductor := by exact_mod_cast Nat.pos_of_ne_zero A.artin.conductor_ne_zero
  exact AdjointLData.ofActualEulerProduct (I := F.bsdInvariants) E A.ramified.root A.ramified.local_cases
    (A.artin.conductor : ℝ) H hH hmatch ⟨A.epsilon,A.epsilon_norm,fun s hs => hleft s (by linarith)⟩
    (adjoint_strip_exponential_of_reflection hpos A.epsilon H (fun s hs => hleft s (by linarith [hs.2])) hg)

theorem adjointData_root {p : ℕ} (hp : p.Coprime (2*F.bsdInvariants.conductor E)) :
    A.adjointData.root p = [1,F.bsdInvariants.dirichletInputs.alpha E p^2,F.bsdInvariants.dirichletInputs.beta E p^2] :=
  actualAdjointRoots_at_unomitted E A.ramified.root hp

end CurveSymmetricSquareInput
end
end AbcLFunctions
