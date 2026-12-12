import AbcLFunctions.Curves
import AbcLFunctions.LocalFactors
import AbcLFunctions.TwistExtraction
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.RingTheory.PowerSeries.Inverse

/-! The series (1.2), the Lindelöf-type bounds, and the smoothed first moment. -/

open scoped BigOperators
open MeasureTheory
open Classical

namespace AbcLFunctions

noncomputable section

/-- The completion of the twist family at zero is used only to index total functions. -/
def twistAt (E : RationalCurve) (d : ℤ) : RationalCurve :=
  if hd : d = 0 then E else quadraticTwist E d hd

lemma twistAt_of_ne_zero (E : RationalCurve) {d : ℤ} (hd : d ≠ 0) :
    twistAt E d = quadraticTwist E d hd := by simp [twistAt, hd]

/-- The incomplete unitary-normalized twist L-series in its initial half-plane. -/
def incompleteLSeries (I : CurveInvariants) (E : RationalCurve) (d : ℤ) (s : ℂ) : ℂ :=
  LSeries (fun n : ℕ => if n.Coprime (2 * I.conductor E) then
    ((twistAt E d).val.LFunction n : ℂ) else 0) (s + 1 / 2)

/-- The index set of (1.2), including the coprimality condition on `m`. -/
def SeriesIndex (N : ℕ) (i : ℤ × ℕ) : Prop :=
  TwistAdmissible N i.1 ∧ 0 < i.2 ∧ i.2.Coprime (2 * N)

/-- The formal power series in (2.2), expanded at the origin. -/
def localCorrectionSeries (p : ℕ) (α β γ u : ℂ) : PowerSeries ℂ :=
  let v : PowerSeries ℂ := PowerSeries.X
  let C := PowerSeries.C (R := ℂ)
  let numerator :=
    (1 + C (u ^ 2) * v) * (1 + C (γ ^ 2 * u ^ 2 / p) * v) -
      C (γ * (α + β) * u * (1 + u ^ 2) / (Real.sqrt p : ℂ)) * v
  let denominator :=
    (1 - v) * (1 - C (α ^ 2 * u ^ 2) * v) * (1 - C (β ^ 2 * u ^ 2) * v) *
      (1 - C (u ^ 4) * v)
  numerator * PowerSeries.invOfUnit denominator 1

structure DirichletInputs (I : CurveInvariants) where
  alpha : RationalCurve → ℕ → ℂ
  beta : RationalCurve → ℕ → ℂ
  satake_product : ∀ E p, p.Prime → p.Coprime (2 * I.conductor E) → alpha E p * beta E p = 1
  satake_norm : ∀ E p, p.Prime → p.Coprime (2 * I.conductor E) →
    ‖alpha E p‖ = 1 ∧ ‖beta E p‖ = 1
  satake_trace : ∀ E (p : ℕ), p.Prime → p.Coprime (2 * I.conductor E) →
    (Real.sqrt p : ℂ) * (alpha E p + beta E p) = (E.val.LFunction p : ℂ)
  incompleteL : RationalCurve → ℤ → ℂ → ℂ
  incompleteL_entire : ∀ E d, TwistAdmissible (I.conductor E) d →
    Differentiable ℂ (incompleteL E d)
  incompleteL_eq_series : ∀ E d s, TwistAdmissible (I.conductor E) d → 2 < s.re →
    incompleteL E d s = incompleteLSeries I E d s

namespace DirichletInputs

variable {I : CurveInvariants} (P : DirichletInputs I)

theorem incompleteL_central_real (E : RationalCurve) (d : ℤ)
    (hd : TwistAdmissible (I.conductor E) d) : (P.incompleteL E d (1 / 2)).im = 0 := by
  let a : ℕ → ℝ := fun n => if n.Coprime (2 * I.conductor E) then
    ((twistAt E d).val.LFunction n : ℝ) else 0
  have hhalf : (↑(1 / 2 : ℝ) : ℂ) = 1 / 2 := by
    push_cast
    rfl
  rw [← hhalf]
  apply entire_lSeries_real (P.incompleteL_entire E d hd) a 2 (1 / 2) _ (1 / 2)
  intro s hs
  rw [P.incompleteL_eq_series E d s hd hs]
  unfold incompleteLSeries
  rw [hhalf]
  congr 1
  funext n
  dsimp only [a]
  split <;> simp_all

/-- The product over `p^j ∥ m` of the correction coefficients. -/
def correction (E : RationalCurve) (d : ℤ) (m : ℕ) (s : ℂ) : ℂ :=
  ∏ p ∈ m.primeFactors, PowerSeries.coeff (m.factorization p)
    (localCorrectionSeries p (P.alpha E p) (P.beta E p) (jacobiSym d p)
      ((p : ℂ) ^ ((1 / 2 : ℂ) - s)))

/-- The functional equation of the correction product in (2.3). -/
theorem correction_functionalEquation (E : RationalCurve) (d : ℤ) {m : ℕ}
    (hm : m ≠ 0) (s : ℂ) :
    P.correction E d m s = (m : ℂ) ^ (2 * (1 - 2 * s)) * P.correction E d m (1 - s) := by
  have hprod (z : ℂ) : P.correction E d m z =
      ∏ p ∈ m.primeFactors, PowerSeries.coeff (m.factorization p)
        (LocalFactors.correctionSeries (Real.sqrt p : ℂ) (P.alpha E p) (P.beta E p)
          (jacobiSym d p) ((p : ℂ) ^ ((1 / 2 : ℂ) - z))) := by
    unfold correction
    apply Finset.prod_congr rfl
    intro p _
    exact congrArg (PowerSeries.coeff (m.factorization p))
      (LocalFactors.correctionSeries_eq_invOfUnit p _ _ _ _).symm
  rw [hprod s, hprod (1 - s)]
  have h := LocalFactors.correctionProduct_functionalEquation m.primeFactors
    (fun p => (Real.sqrt p : ℂ)) (P.alpha E) (P.beta E) (fun p => jacobiSym d p)
    m.factorization s (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [← Nat.prod_primeFactors_pow_factorization hm] at h
  exact h

def term (E : RationalCurve) (s w : ℂ) (i : ℤ × ℕ) : ℂ :=
  if SeriesIndex (I.conductor E) i then
    P.incompleteL E i.1 s * P.correction E i.1 i.2 s /
      ((i.1.natAbs * i.2 ^ 2 : ℕ) : ℂ) ^ w
  else 0

def incompleteCentral (E : RationalCurve) (d : ℤ) : ℝ :=
  (P.incompleteL E d (1 / 2)).re

end DirichletInputs

/-- The continued double Dirichlet series, agreeing with (1.2) in an initial tube. -/
structure DoubleDirichlet (I : CurveInvariants) where
  inputs : DirichletInputs I
  Z : RationalCurve → ℂ → ℂ → ℂ
  eq_series : ∀ E, ∃ B : ℝ, ∀ s w : ℂ, B < s.re → B < w.re →
    Summable (inputs.term E s w) ∧ Z E s w = (∑' i, inputs.term E s w i) / 2
  regularized_entire : ∀ E, ∃ F : ℂ × ℂ → ℂ, Differentiable ℂ F ∧ ∀ z,
    LocalFactors.polarFactor z ≠ 0 → F z = LocalFactors.polarFactor z * Z E z.1 z.2

def criticalLine (t : ℝ) : ℂ := ⟨1 / 2, t⟩

@[simp] theorem criticalLine_re (t : ℝ) : (criticalLine t).re = 1 / 2 := rfl

/-- (4.2), specialized to Hypothesis 1.2 at `θ = 0`. -/
def LindelofBound {I : CurveInvariants} (D : DoubleDirichlet I) (θ : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ E t,
    ‖D.Z E (1 / 2) (criticalLine t)‖ ≤ C * (I.conductor E : ℝ) ^ (θ + δ) * (1 + |t|) ^ A

abbrev Hypothesis12 {I : CurveInvariants} (D : DoubleDirichlet I) : Prop := LindelofBound D 0

/-- Proposition 2.3. The bounds for both signs retain the same constants when averaged. -/
theorem proposition2_3 {I : CurveInvariants} (D : DoubleDirichlet I) (θ : ℝ)
    (positive negative : RationalCurve → ℂ → ℂ)
    (average : ∀ E t,
      D.Z E (1 / 2) (criticalLine t) =
        (positive E (criticalLine t) + negative E (criticalLine t)) / 2)
    (bound : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ E t,
      let B := C * (I.conductor E : ℝ) ^ (θ + δ) * (1 + |t|) ^ A
      ‖positive E (criticalLine t)‖ ≤ B ∧ ‖negative E (criticalLine t)‖ ≤ B) :
    LindelofBound D θ := by
  intro δ hδ
  obtain ⟨C, hC, A, hA, h⟩ := bound δ hδ
  refine ⟨C, hC, A, hA, fun E t => ?_⟩
  have ⟨hp, hn⟩ := h E t
  rw [average E t, norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
  have hsum := norm_add_le (positive E (criticalLine t)) (negative E (criticalLine t))
  linarith

/-- The weight in (3.4), using real parts of the central correction coefficients. -/
def smoothedWeight {I : CurveInvariants} (D : DoubleDirichlet I)
    (h : ℝ → ℝ) (E : RationalCurve) (X : ℝ) (i : ℤ × ℕ) : ℝ :=
  (D.inputs.correction E i.1 i.2 (1 / 2)).re *
    h ((i.1.natAbs : ℝ) * (i.2 : ℝ) ^ (2 : ℕ) / X) / 2

/-- All eligible indices under `2X`; the ceil box contains every index that can contribute. -/
def smoothedIndices (N : ℕ) (X : ℝ) : Finset (ℤ × ℕ) :=
  let H := ⌈2 * X⌉₊
  ((Finset.Icc (-(H : ℤ)) (H : ℤ)) ×ˢ Finset.range (H + 1)).filter
    (fun i => SeriesIndex N i ∧
      (i.1.natAbs : ℝ) * (i.2 : ℝ) ^ (2 : ℕ) < 2 * X)

theorem mem_smoothedIndices_iff {N : ℕ} {X : ℝ} {i : ℤ × ℕ} :
    i ∈ smoothedIndices N X ↔ SeriesIndex N i ∧
      (i.1.natAbs : ℝ) * (i.2 : ℝ) ^ (2 : ℕ) < 2 * X := by
  unfold smoothedIndices
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hi => ⟨?_, hi⟩⟩
  have hd : (1 : ℝ) ≤ i.1.natAbs := by
    exact_mod_cast (show 1 ≤ i.1.natAbs from Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1.1))
  have hm : (1 : ℝ) ≤ i.2 := by exact_mod_cast hi.1.2.1
  have hceil := hi.2.le.trans (Nat.le_ceil (2 * X))
  have hdbox : i.1.natAbs ≤ ⌈2 * X⌉₊ := by
    exact_mod_cast (show (i.1.natAbs : ℝ) ≤ (⌈2 * X⌉₊ : ℝ) from
      le_trans (le_mul_of_one_le_right (by positivity) (by nlinarith)) hceil)
  have hmbox : i.2 ≤ ⌈2 * X⌉₊ := by
    exact_mod_cast (show (i.2 : ℝ) ≤ (⌈2 * X⌉₊ : ℝ) from
      (show (i.2 : ℝ) ≤ (i.2 : ℝ)^2 by nlinarith).trans
        ((le_mul_of_one_le_left (by positivity) hd).trans hceil))
  have hdabs : |i.1| ≤ (⌈2 * X⌉₊ : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hdbox
  exact Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr (abs_le.mp hdabs), Finset.mem_range.mpr (by omega)⟩

def smoothedMoment {I : CurveInvariants} (D : DoubleDirichlet I) (h : ℝ → ℝ)
    (h_nonneg : ∀ x, 0 ≤ h x)
    (correction_nonneg : ∀ E i, SeriesIndex (I.conductor E) i →
      0 ≤ (D.inputs.correction E i.1 i.2 (1 / 2)).re) :
    TwistMoment I.conductor where
  indices E X := smoothedIndices (I.conductor E) X
  weight := smoothedWeight D h
  weight_nonneg := by
    intro E X i hi
    have heligible := (mem_smoothedIndices_iff.mp hi).1
    exact div_nonneg (mul_nonneg (correction_nonneg E i heligible) (h_nonneg _)) (by norm_num)
  weight_support := by
    intro E X i hi _
    have h := mem_smoothedIndices_iff.mp hi
    exact ⟨h.1.1, h.1.2.1, h.2⟩

/-- The Mellin transform of the smoothing function in §3.3. -/
def smoothingMellin (h : ℝ → ℝ) (w : ℂ) : ℂ := mellin (fun x => (h x : ℂ)) w

end
end AbcLFunctions
