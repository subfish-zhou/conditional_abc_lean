import AbcLFunctions.SeriesReality
import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic

/-! Rational Weierstrass models, quadratic twists, and the abc conjecture. -/

namespace AbcLFunctions

open UniqueFactorizationMonoid

/-- A positive, pairwise coprime solution of `a + b = c`. -/
structure AbcTriple where
  a : ℕ
  b : ℕ
  c : ℕ
  a_pos : 0 < a
  b_pos : 0 < b
  add_eq : a + b = c
  coprime_ab : a.Coprime b
  coprime_ac : a.Coprime c
  coprime_bc : b.Coprime c

namespace AbcTriple

lemma c_pos (t : AbcTriple) : 0 < t.c := by
  rw [← t.add_eq]
  exact Nat.add_pos_left t.a_pos t.b

/-- The product of the distinct primes dividing `abc`. -/
noncomputable def rad (t : AbcTriple) : ℕ := radical (t.a * t.b * t.c)

lemma rad_eq_prod (t : AbcTriple) :
    t.rad = ∏ p ∈ (t.a * t.b * t.c).primeFactors, p :=
  Nat.radical_eq_prod_primeFactors

lemma one_le_rad (t : AbcTriple) : 1 ≤ t.rad := Nat.radical_pos _

end AbcTriple

/-- The uniform Masser–Oesterlé abc inequality in the paper. -/
def AbcConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ t : AbcTriple, (t.c : ℝ) ≤ C * (t.rad : ℝ) ^ (1 + ε)

/-- Elliptic curves represented by nonsingular rational Weierstrass models. -/
abbrev RationalCurve := { W : WeierstrassCurve ℚ // W.IsElliptic }

/-- The equation `y² = x(x - a)(x + b)`. -/
def freyModel (a b : ℚ) : WeierstrassCurve ℚ := ⟨0, b - a, 0, -(a * b), 0⟩

theorem freyModel_discriminant (a b : ℚ) :
    (freyModel a b).Δ = 16 * (a * b * (a + b)) ^ 2 := by
  simp only [freyModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

def freyCurve (t : AbcTriple) : RationalCurve := by
  refine ⟨freyModel t.a t.b, ⟨isUnit_iff_ne_zero.mpr ?_⟩⟩
  rw [freyModel_discriminant]
  have ha : (0 : ℚ) < t.a := by exact_mod_cast t.a_pos
  have hb : (0 : ℚ) < t.b := by exact_mod_cast t.b_pos
  positivity

/-- Complete the square and twist the resulting monic cubic by `d`. -/
def twistModel (W : WeierstrassCurve ℚ) (d : ℚ) : WeierstrassCurve ℚ :=
  ⟨0, d * (W.b₂ / 4), 0, d ^ 2 * (W.b₄ / 2), d ^ 3 * (W.b₆ / 4)⟩

theorem twistModel_discriminant (W : WeierstrassCurve ℚ) (d : ℚ) :
    (twistModel W d).Δ = d ^ 6 * W.Δ := by
  simp only [twistModel, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

def quadraticTwist (E : RationalCurve) (d : ℤ) (hd : d ≠ 0) : RationalCurve := by
  refine ⟨twistModel E.val d, ⟨isUnit_iff_ne_zero.mpr ?_⟩⟩
  rw [twistModel_discriminant]
  exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hd)) E.property.isUnit.ne_zero

theorem freyTwist_discriminant (t : AbcTriple) (d : ℤ) (hd : d ≠ 0) :
    (quadraticTwist (freyCurve t) d hd).val.Δ =
      16 * (d : ℚ) ^ 6 * ((t.a : ℚ) * t.b * t.c) ^ 2 := by
  change (twistModel (freyModel t.a t.b) d).Δ = _
  rw [twistModel_discriminant, freyModel_discriminant, ← Nat.cast_add, t.add_eq]
  ring

/-- Analytic Hasse–Weil L-functions extending the formal Mathlib Euler product. All invariants are
indexed by Weierstrass models, and the arithmetic estimates later quantify over all Frey models. -/
structure CurveInvariants where
  conductor : RationalCurve → ℕ
  conductor_pos : ∀ E, 0 < conductor E
  lFunction : RationalCurve → ℂ → ℂ
  lFunction_entire : ∀ E, Differentiable ℂ (lFunction E)
  lFunction_eq_series : ∀ E s, 2 < s.re → lFunction E s = E.val.LSeries s
  shaOrder : RationalCurve → ℕ
  tamagawaProduct : RationalCurve → ℕ
  torsionOrder : RationalCurve → ℕ
  torsionOrder_pos : ∀ E, 0 < torsionOrder E

namespace CurveInvariants

def centralValue (I : CurveInvariants) (E : RationalCurve) : ℝ := (I.lFunction E 1).re

theorem centralValue_real (I : CurveInvariants) (E : RationalCurve) :
    (I.lFunction E 1).im = 0 := by
  apply entire_lSeries_real (I.lFunction_entire E)
    (fun n => (E.val.LFunction n : ℝ)) 2 0 _ 1
  intro s hs
  simpa only [Complex.ofReal_zero, add_zero, Complex.ofReal_intCast, WeierstrassCurve.LSeries,
    Function.comp_def]
    using I.lFunction_eq_series E s hs

lemma lFunction_one (I : CurveInvariants) (E : RationalCurve) :
    I.lFunction E 1 = (I.centralValue E : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [I.centralValue_real E]

end CurveInvariants
end AbcLFunctions
