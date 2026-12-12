import AbcLFunctions.HasseSatake
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound

namespace AbcLFunctions

theorem finiteFieldHasseBound : FiniteFieldHasseBound := by
  intro F _ _ W _
  exact W.hasse_bound

theorem rationalLFunction_prime_sq_le (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    (E.val.LFunction p : ℝ) ^ 2 ≤ 4 * (p : ℝ) :=
  rationalLFunction_prime_sq_le_of_hasse finiteFieldHasseBound E hp

/-- The actual Satake data, using the Hasse bound for the canonical reduction. -/
noncomputable def CurveInvariants.satakeData (I : CurveInvariants) : SatakeData I :=
  rationalSatakeData finiteFieldHasseBound I

/-- The actual incomplete twist functions and local correction data. -/
noncomputable def CurveInvariants.dirichletInputs (I : CurveInvariants) : DirichletInputs I :=
  DirichletInputs.ofSatake I.satakeData

end AbcLFunctions
