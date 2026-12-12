import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic

/-! The analytic transfer in Proposition 3.5, in coordinates centered at `w = 1/2`. -/

namespace AbcLFunctions
namespace RankinSelberg

open Complex.HadamardThreeLines
open scoped Topology

def line (t : ℝ) : ℂ := ⟨0, t⟩

@[simp] lemma line_re (t : ℝ) : (line t).re = 0 := rfl

@[simp] lemma line_im (t : ℝ) : (line t).im = t := rfl

@[simp] lemma line_zero : line 0 = 0 := rfl

lemma norm_line (t : ℝ) : ‖line t‖ = |t| := by
  have h : line t = (t : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [line, Complex.mul_re, Complex.mul_im]
  rw [h, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]

/-- The Laurent comparison (3.16). Here `A` is the holomorphic continuation of
`z * ζˢ(1 + 2z)` in coordinates centered at `w = 1/2`. -/
theorem centralLaurentComparison {Z R A : ℂ → ℂ}
    (hZ : DifferentiableAt ℂ Z 0) (hR : DifferentiableAt ℂ R 0)
    (hA : DifferentiableAt ℂ A 0) (hA0 : A 0 ≠ 0)
    (hfactor : (fun z => z * Z z) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => A z * R z)) :
    R 0 = 0 ∧ Z 0 = A 0 * deriv R 0 := by
  have hL := (hasDerivAt_id' (0 : ℂ)).mul hZ.hasDerivAt
  have hRight := hA.hasDerivAt.mul hR.hasDerivAt
  have hEq := (hL.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    hRight.continuousAt).mp hfactor
  have hVal : 0 = A 0 * R 0 := by simpa using hEq.eq_of_nhds
  have hR0 : R 0 = 0 := (mul_eq_zero.mp hVal.symm).resolve_left hA0
  have hDeriv := (hRight.congr_of_eventuallyEq hEq).deriv
  rw [hL.deriv] at hDeriv
  exact ⟨hR0, by simpa [hR0] using hDeriv⟩

variable {ι : Type*} (N : ι → ℝ)

/-- A uniform bound on the central line with conductor loss `θ`. -/
def LineBound (f : ι → ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
    ∀ i t, ‖f i (line t)‖ ≤ C * N i ^ (θ + ε) * (1 + |t|) ^ A

/-- The two estimates for the incomplete zeta factor. The logarithmic growth in the paper
can be replaced here by any fixed polynomial bound on the vertical aspect. -/
structure ZetaBounds (ζ : ι → ℝ → ℂ) : Prop where
  nonzero : ∀ i t, t ≠ 0 → ζ i t ≠ 0
  upper : ∀ ε : ℝ, 0 < ε → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
    ∀ i t, t ≠ 0 → |t| * ‖ζ i t‖ ≤ C * N i ^ ε * (1 + |t|) ^ A
  inverse : ∀ ε : ℝ, 0 < ε → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
    ∀ i t, t ≠ 0 → ‖(ζ i t)⁻¹‖ ≤ C * N i ^ ε * (1 + |t|) ^ A

variable {N} {Z R : ι → ℂ → ℂ} {ζ : ι → ℝ → ℂ} {θ : ℝ}

/-- Transfer of (1.3) to (3.17), including the point where the zeta factor has a pole. -/
theorem rankinBound_of_doubleBound (hN : ∀ i, 1 ≤ N i)
    (hζ : ZetaBounds N ζ)
    (hprod : ∀ i t, t ≠ 0 → Z i (line t) = ζ i t * R i (line t))
    (hzero : ∀ i, R i 0 = 0)
    (hZ : LineBound N Z θ) : LineBound N R θ := by
  intro ε hε
  obtain ⟨C, A, hC, hA, hCZ⟩ := hZ (ε / 2) (by positivity)
  obtain ⟨D, B, hD, hB, hDζ⟩ := hζ.inverse (ε / 2) (by positivity)
  refine ⟨D * C, B + A, by positivity, by positivity, fun i t => ?_⟩
  by_cases ht : t = 0
  · simp only [ht, line_zero, hzero, norm_zero]
    have := hN i
    positivity
  have hz := hζ.nonzero i t ht
  have hEq : R i (line t) = (ζ i t)⁻¹ * Z i (line t) := by
    rw [hprod i t ht, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  have hpos : 0 < N i := lt_of_lt_of_le zero_lt_one (hN i)
  calc
    ‖R i (line t)‖ = ‖(ζ i t)⁻¹‖ * ‖Z i (line t)‖ := by rw [hEq, norm_mul]
    _ ≤ (D * N i ^ (ε / 2) * (1 + |t|) ^ B) *
        (C * N i ^ (θ + ε / 2) * (1 + |t|) ^ A) := by
          exact mul_le_mul (hDζ i t ht) (hCZ i t) (norm_nonneg _) (by positivity)
    _ = D * C * N i ^ (θ + ε) * (1 + |t|) ^ (B + A) := by
          rw [show θ + ε = ε / 2 + (θ + ε / 2) by ring,
            Real.rpow_add hpos (ε / 2) (θ + ε / 2),
            Real.rpow_add (by positivity : 0 < 1 + |t|) B A]
          ring

/-- The reverse transfer at heights bounded away from the pole, with a constant depending on
the chosen distance. -/
theorem doubleBound_away_of_rankinBound (hN : ∀ i, 1 ≤ N i)
    (hζ : ZetaBounds N ζ)
    (hprod : ∀ i t, t ≠ 0 → Z i (line t) = ζ i t * R i (line t))
    (hR : LineBound N R θ) :
    ∀ ε : ℝ, 0 < ε → ∀ r : ℝ, 0 < r → ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧
      ∀ i t, r ≤ |t| → ‖Z i (line t)‖ ≤ C * N i ^ (θ + ε) * (1 + |t|) ^ A := by
  intro ε hε r hr
  obtain ⟨C, A, hC, hA, hCR⟩ := hR (ε / 2) (by positivity)
  obtain ⟨D, B, hD, hB, hDζ⟩ := hζ.upper (ε / 2) (by positivity)
  refine ⟨D / r * C, B + A, by positivity, by positivity, fun i t ht => ?_⟩
  have hn : 0 < N i := lt_of_lt_of_le zero_lt_one (hN i)
  have ht' : t ≠ 0 := by intro he; simp [he] at ht; linarith
  have hz : ‖ζ i t‖ ≤ D / r * N i ^ (ε / 2) * (1 + |t|) ^ B := by
    have h' : ‖ζ i t‖ ≤ (D * N i ^ (ε / 2) * (1 + |t|) ^ B) / r := by
      apply (le_div_iff₀ hr).2
      simpa [mul_comm r] using
        (mul_le_mul_of_nonneg_right ht (norm_nonneg (ζ i t))).trans (hDζ i t ht')
    convert h' using 1; ring
  calc
    ‖Z i (line t)‖ = ‖ζ i t‖ * ‖R i (line t)‖ := by rw [hprod i t ht', norm_mul]
    _ ≤ (D / r * N i ^ (ε / 2) * (1 + |t|) ^ B) *
        (C * N i ^ (θ + ε / 2) * (1 + |t|) ^ A) :=
          mul_le_mul hz (hCR i t) (norm_nonneg _) (by positivity)
    _ = D / r * C * N i ^ (θ + ε) * (1 + |t|) ^ (B + A) := by
          rw [show θ + ε = ε / 2 + (θ + ε / 2) by ring,
            Real.rpow_add hn (ε / 2) (θ + ε / 2),
            Real.rpow_add (by positivity : 0 < 1 + |t|) B A]
          ring

/-- Analytic inputs for removing the factor `1 / |t|` near the pole.
The regularized function is the paper's `F_E` after shifting the center to zero.
The damping and lower circle bounds express the two estimates on the regularizing multiplier. -/
structure StripInputs (N : ι → ℝ) (Z : ι → ℂ → ℂ) (θ : ℝ) where
  regularized : ι → ℂ → ℂ
  analytic_strip : ∀ i, DiffContOnCl ℂ (regularized i) (verticalStrip (-(5 / 4)) (5 / 4))
  bounded_strip : ∀ i, BddAbove ((norm ∘ regularized i) '' verticalClosedStrip (-(5 / 4)) (5 / 4))
  outer_bound : ∃ C : ℝ, 0 < C ∧ ∀ i z, z.re = -(5 / 4) ∨ z.re = 5 / 4 →
    ‖regularized i z‖ ≤ C * N i ^ (θ + 10)
  analytic_disc : ∀ i r, 0 < r → r ≤ 1 / 4 → DiffContOnCl ℂ (Z i) (Metric.ball 0 r)
  damping : ∀ A : ℝ, 0 ≤ A → ∃ K : ℝ, 0 < K ∧ ∀ i t,
    ‖regularized i (line t)‖ * (1 + |t|) ^ A ≤ K * (|t| * ‖Z i (line t)‖)
  circle_lower : ∀ r : ℝ, 0 < r → r ≤ 1 / 4 → ∃ k : ℝ, 0 < k ∧ ∀ i (z : ℂ), ‖z‖ = r →
    k * r * ‖Z i z‖ ≤ ‖regularized i z‖

private lemma interp_rpow {K n : ℝ} (hK : 0 < K) (hN : 0 < n) (a b t : ℝ) :
    (K * n ^ a) ^ (1 - t) * (K * n ^ b) ^ t = K * n ^ (a * (1 - t) + b * t) := by
  rw [Real.mul_rpow hK.le (by positivity : 0 ≤ n ^ a),
    Real.mul_rpow hK.le (by positivity : 0 ≤ n ^ b),
    ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le]
  calc
    _ = (K ^ (1 - t) * K ^ t) * (n ^ (a * (1 - t)) * n ^ (b * t)) := by ring
    _ = _ := by rw [← Real.rpow_add hK, ← Real.rpow_add hN, sub_add_cancel, Real.rpow_one]

/-- Hadamard interpolation from the central line and either of the two outer lines. -/
private theorem stripInterpolation (hN : ∀ i, 1 ≤ N i) (S : StripInputs N Z θ) {a : ℝ}
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (hmid : ∀ i (z : ℂ), z.re = 0 → ‖S.regularized i z‖ ≤ C * N i ^ (θ + a)) :
    ∃ K : ℝ, 0 < K ∧ ∀ i z, |z.re| ≤ 5 / 4 →
      ‖S.regularized i z‖ ≤ K * N i ^ (θ + a + 8 * |z.re|) := by
  obtain ⟨D, hD, hou⟩ := S.outer_bound
  let K := max C D
  have hK : 0 < K := lt_of_lt_of_le hC (le_max_left _ _)
  refine ⟨K, hK, fun i z hz => ?_⟩
  have hpos : 0 < N i := lt_of_lt_of_le zero_lt_one (hN i)
  have hm' : ∀ w : ℂ, w.re = 0 → ‖S.regularized i w‖ ≤ K * N i ^ (θ + a) :=
    fun w hw => (hmid i w hw).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hu' : ∀ w : ℂ, w.re = -(5 / 4) ∨ w.re = 5 / 4 →
      ‖S.regularized i w‖ ≤ K * N i ^ (θ + 10) :=
    fun w hw => (hou i w hw).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hzr := abs_le.mp hz
  by_cases hsign : 0 ≤ z.re
  · have hclosed : verticalClosedStrip 0 (5 / 4) ⊆ verticalClosedStrip (-(5 / 4)) (5 / 4) := by
      intro w hw
      exact ⟨by have h := hw.1; linarith, hw.2⟩
    have hinter := norm_le_interp_of_mem_verticalClosedStrip'
      (f := S.regularized i) (z := z) (l := 0) (u := 5 / 4)
      (a := K * N i ^ (θ + a)) (b := K * N i ^ (θ + 10))
      (by norm_num) ⟨hsign, hzr.2⟩
      ((S.analytic_strip i).mono (fun _ hw => ⟨by have h := hw.1; linarith, hw.2⟩))
      ((S.bounded_strip i).mono (Set.image_mono hclosed))
      (fun w hw => hm' w hw) (fun w hw => hu' w (Or.inr hw))
    rw [interp_rpow hK hpos] at hinter
    rw [abs_of_nonneg hsign]
    refine hinter.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hN i) ?_) hK.le)
    rw [show (θ + a) * (1 - (z.re - 0) / (5 / 4 - 0)) +
        (θ + 10) * ((z.re - 0) / (5 / 4 - 0)) =
        θ + a + 8 * z.re - (4 / 5) * a * z.re by ring]
    exact sub_le_self _ (by positivity)
  · have hneg : z.re ≤ 0 := le_of_not_ge hsign
    have hclosed : verticalClosedStrip (-(5 / 4)) 0 ⊆ verticalClosedStrip (-(5 / 4)) (5 / 4) := by
      intro w hw
      exact ⟨hw.1, by have h := hw.2; linarith⟩
    have hinter := norm_le_interp_of_mem_verticalClosedStrip'
      (f := S.regularized i) (z := z) (l := -(5 / 4)) (u := 0)
      (a := K * N i ^ (θ + 10)) (b := K * N i ^ (θ + a))
      (by norm_num) ⟨hzr.1, hneg⟩
      ((S.analytic_strip i).mono (fun _ hw => ⟨hw.1, by have h := hw.2; linarith⟩))
      ((S.bounded_strip i).mono (Set.image_mono hclosed))
      (fun w hw => hu' w (Or.inl hw)) (fun w hw => hm' w hw)
    rw [interp_rpow hK hpos] at hinter
    rw [abs_of_nonpos hneg]
    refine hinter.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hN i) ?_) hK.le)
    rw [show (θ + 10) * (1 - (z.re - -(5 / 4)) / (0 - -(5 / 4))) +
        (θ + a) * ((z.re - -(5 / 4)) / (0 - -(5 / 4))) =
        θ + a + 8 * -z.re + (4 / 5) * a * z.re by ring]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg)

/-- Apply the maximum modulus principle on a small disk after interpolating the regularization. -/
private theorem discBound (hN : ∀ i, 1 ≤ N i) (S : StripInputs N Z θ) {a K : ℝ}
    (hK : 0 < K)
    (hstrip : ∀ i z, |z.re| ≤ 5 / 4 →
      ‖S.regularized i z‖ ≤ K * N i ^ (θ + a + 8 * |z.re|))
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ i t, |t| ≤ r →
      ‖Z i (line t)‖ ≤ C * N i ^ (θ + a + 8 * r) := by
  obtain ⟨k, hk, hkl⟩ := S.circle_lower r hr hr'
  refine ⟨K / (k * r), by positivity, fun i t ht => ?_⟩
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
    (S.analytic_disc i r hr hr')
  · intro z hz
    rw [frontier_ball 0 hr.ne'] at hz
    have hz' : ‖z‖ = r := mem_sphere_zero_iff_norm.mp hz
    have hzr : |z.re| ≤ r := (Complex.abs_re_le_norm _).trans hz'.le
    have hExp : θ + a + 8 * |z.re| ≤ θ + a + 8 * r := by linarith
    have hbound := (hkl i z hz').trans
      ((hstrip i z (hzr.trans (hr'.trans (by norm_num)))).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (hN i) hExp) hK.le))
    have hf : ‖Z i z‖ ≤ (K * N i ^ (θ + a + 8 * r)) / (k * r) :=
      (le_div_iff₀ (mul_pos hk hr)).2 (by simpa [mul_comm (k * r)] using hbound)
    convert hf using 1; ring
  · rw [closure_ball 0 hr.ne', mem_closedBall_zero_iff, norm_line]
    exact ht

/-- Reverse implication in Proposition 3.5. The small-height part is obtained by Hadamard's
three-lines theorem and the maximum modulus principle. -/
theorem doubleBound_of_rankinBound (hN : ∀ i, 1 ≤ N i)
    (hζ : ZetaBounds N ζ) (S : StripInputs N Z θ)
    (hprod : ∀ i t, t ≠ 0 → Z i (line t) = ζ i t * R i (line t))
    (hR : LineBound N R θ) :
    LineBound N Z θ := by
  intro ε hε
  let δ := ε / 3
  let r := min (1 / 4 : ℝ) (δ / 8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hr : 0 < r := lt_min (by norm_num) (by positivity)
  have hr' : r ≤ 1 / 4 := min_le_left _ _
  have hrδ : r ≤ δ / 8 := min_le_right _ _
  obtain ⟨C, A, hC, hA, hCR⟩ := hR δ hδ
  obtain ⟨D, B, hD, hB, hDζ⟩ := hζ.upper δ hδ
  obtain ⟨K, hK, hG⟩ := S.damping (B + A) (by positivity)
  have hmid : ∀ i (z : ℂ), z.re = 0 →
      ‖S.regularized i z‖ ≤ (K * (D * C)) * N i ^ (θ + 2 * δ) := by
    intro i z hz
    have hz' : line z.im = z := by apply Complex.ext <;> simp [hz]
    rw [← hz']
    let t := z.im
    have htbase : 0 < 1 + |t| := by positivity
    have hN' : 0 < N i := lt_of_lt_of_le zero_lt_one (hN i)
    have hprod' : |t| * ‖Z i (line t)‖ ≤
        (D * C) * N i ^ (θ + 2 * δ) * (1 + |t|) ^ (B + A) := by
      by_cases ht : t = 0
      · simp only [ht, abs_zero, zero_mul]; positivity
      calc
        |t| * ‖Z i (line t)‖ = (|t| * ‖ζ i t‖) * ‖R i (line t)‖ := by
          rw [hprod i t ht, norm_mul, mul_assoc]
        _ ≤ (D * N i ^ δ * (1 + |t|) ^ B) * (C * N i ^ (θ + δ) * (1 + |t|) ^ A) :=
          mul_le_mul (hDζ i t ht) (hCR i t) (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [show θ + 2 * δ = δ + (θ + δ) by ring, Real.rpow_add hN' δ (θ + δ),
            Real.rpow_add htbase B A]
          ring
    have hg := (hG i t).trans (mul_le_mul_of_nonneg_left hprod' hK.le)
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos htbase (B + A))
    convert hg using 1; ring
  obtain ⟨L, hL, hwide⟩ := stripInterpolation hN S (show 0 ≤ 2 * δ by positivity)
    (show 0 < K * (D * C) by positivity) hmid
  obtain ⟨M, hM, hsmall⟩ := discBound hN S hL hwide hr hr'
  obtain ⟨W, V, hW, hV, hlarge⟩ := doubleBound_away_of_rankinBound hN hζ hprod hR ε hε r hr
  refine ⟨max W M, V, lt_of_lt_of_le hW (le_max_left _ _), hV, fun i t => ?_⟩
  by_cases ht : r ≤ |t|
  · exact (hlarge i t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by have := hN i; positivity)) (by positivity))
  · have hN' : 0 < N i := lt_of_lt_of_le zero_lt_one (hN i)
    have hpoly := Real.one_le_rpow (show 1 ≤ 1 + |t| by linarith [abs_nonneg t]) hV
    calc
      ‖Z i (line t)‖ ≤ M * N i ^ (θ + 2 * δ + 8 * r) := hsmall i t (le_of_not_ge ht)
      _ ≤ max W M * N i ^ (θ + ε) := by
        exact mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_le (hN i)
          (by dsimp [δ] at *; linarith)) (by positivity) (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpoly

/-- The equivalence is uniform over any chosen family of curves. -/
theorem proposition3_5 (hN : ∀ i, 1 ≤ N i) (hζ : ZetaBounds N ζ) (S : StripInputs N Z θ)
    (hprod : ∀ i t, t ≠ 0 → Z i (line t) = ζ i t * R i (line t))
    (hzero : ∀ i, R i 0 = 0) :
    LineBound N Z θ ↔ LineBound N R θ :=
  ⟨rankinBound_of_doubleBound hN hζ hprod hzero, doubleBound_of_rankinBound hN hζ S hprod⟩

/-- The nonvanishing part of the regularizer in §3.5, in shifted coordinates. -/
noncomputable def gaussianFactor (z : ℂ) : ℂ :=
  Complex.exp (z ^ 2) * (z + 1 / 2) ^ 2 * (1 / 2 - z) ^ 2

lemma gaussianFactor_lineBound (A : ℝ) (hA : 0 ≤ A) (t : ℝ) :
    ‖gaussianFactor (line t)‖ * (1 + |t|) ^ A ≤ Real.exp ((A + 4) ^ 2 / 4) := by
  let T := |t|
  have hT : 0 ≤ T := abs_nonneg _
  have hbase : 0 < 1 + T := by positivity
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
  have hp : ‖line t + 1 / 2‖ ≤ 1 + T := by
    have hp := norm_add_le (line t) (1 / 2 : ℂ)
    rw [norm_line, hhalf] at hp
    dsimp [T]
    linarith
  have hm : ‖(1 / 2 : ℂ) - line t‖ ≤ 1 + T := by
    have hm := norm_sub_le (1 / 2 : ℂ) (line t)
    rw [norm_line, hhalf] at hm
    dsimp [T]
    linarith
  have hexp : ‖Complex.exp (line t ^ 2)‖ = Real.exp (-(T ^ 2)) := by
    rw [Complex.norm_exp, pow_two, Complex.mul_re]
    simp only [T, line_re, line_im, zero_mul, zero_sub, pow_two]
    rw [← pow_two t, ← pow_two |t|, sq_abs]
  change ‖gaussianFactor (line t)‖ * (1 + T) ^ A ≤ _
  calc
    _ = Real.exp (-(T ^ 2)) * ‖line t + 1 / 2‖ ^ (2 : ℕ) *
        ‖(1 / 2 : ℂ) - line t‖ ^ (2 : ℕ) * (1 + T) ^ A := by
      simp [gaussianFactor, norm_pow, hexp]
    _ ≤ Real.exp (-(T ^ 2)) * (1 + T) ^ (2 : ℕ) * (1 + T) ^ (2 : ℕ) *
        (1 + T) ^ A := by gcongr
    _ = Real.exp (-(T ^ 2) + Real.log (1 + T) * (A + 4)) := by
      rw [show (4 : ℝ) = 2 + 2 by norm_num]
      rw [Real.exp_add, ← Real.rpow_def_of_pos hbase, Real.rpow_add hbase A (2 + 2),
        Real.rpow_add hbase (2 : ℝ) 2]
      norm_num [Real.rpow_natCast]
      ring
    _ ≤ Real.exp ((A + 4) ^ 2 / 4) := by
      apply Real.exp_le_exp.mpr
      have hlog : Real.log (1 + T) ≤ T := by
        linarith [Real.log_le_sub_one_of_pos hbase]
      nlinarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ A + 4 by positivity),
        sq_nonneg (T - (A + 4) / 2)]

lemma gaussianFactor_circleLower {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    Real.exp (-(1 / 16)) * (1 / 4 : ℝ) ^ (4 : ℕ) ≤ ‖gaussianFactor z‖ := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num [norm_div]
  have hp : (1 / 4 : ℝ) ≤ ‖z + 1 / 2‖ := by
    have hp := norm_sub_norm_le (1 / 2 : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, add_comm (1 / 2 : ℂ), hhalf] at hp
    linarith
  have hm : (1 / 4 : ℝ) ≤ ‖(1 / 2 : ℂ) - z‖ := by
    have hm := norm_sub_norm_le (1 / 2 : ℂ) z
    rw [hhalf] at hm
    linarith
  have hre : -(1 / 16 : ℝ) ≤ (z ^ 2).re := by
    have hr := Complex.abs_re_le_norm (z ^ 2)
    rw [norm_pow] at hr
    have hs : ‖z‖ ^ (2 : ℕ) ≤ (1 / 4 : ℝ) ^ (2 : ℕ) := by gcongr
    have := neg_abs_le (z ^ 2).re
    linarith
  have he : Real.exp (-(1 / 16)) ≤ ‖Complex.exp (z ^ 2)‖ := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr hre
  calc
    _ = Real.exp (-(1 / 16)) * (1 / 4 : ℝ) ^ (2 : ℕ) * (1 / 4 : ℝ) ^ (2 : ℕ) := by ring
    _ ≤ ‖gaussianFactor z‖ := by
      simp only [gaussianFactor, norm_mul, norm_pow]
      gcongr

/-- Supply the paper's Gaussian multiplier to the strip argument.
The identity is required on the closed quarter-disc and on the central line,
so the holomorphic regularization may use its continued values at the other poles. -/
def StripInputs.ofGaussian (F : ι → ℂ → ℂ)
    (hfactor : ∀ i z, z.re = 0 ∨ ‖z‖ ≤ 1 / 4 → F i z = gaussianFactor z * z * Z i z)
    (hstrip : ∀ i, DiffContOnCl ℂ (F i) (verticalStrip (-(5 / 4)) (5 / 4)))
    (hbounded : ∀ i, BddAbove ((norm ∘ F i) '' verticalClosedStrip (-(5 / 4)) (5 / 4)))
    (houter : ∃ C : ℝ, 0 < C ∧ ∀ i z, z.re = -(5 / 4) ∨ z.re = 5 / 4 →
      ‖F i z‖ ≤ C * N i ^ (θ + 10))
    (hdisc : ∀ i r, 0 < r → r ≤ 1 / 4 → DiffContOnCl ℂ (Z i) (Metric.ball 0 r)) :
    StripInputs N Z θ where
  regularized := F
  analytic_strip := hstrip
  bounded_strip := hbounded
  outer_bound := houter
  analytic_disc := hdisc
  damping := by
    intro A hA
    refine ⟨Real.exp ((A + 4) ^ 2 / 4), Real.exp_pos _, fun i t => ?_⟩
    rw [hfactor i (line t) (Or.inl (line_re t)), norm_mul, norm_mul, norm_line]
    calc
      _ = (‖gaussianFactor (line t)‖ * (1 + |t|) ^ A) * (|t| * ‖Z i (line t)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (gaussianFactor_lineBound A hA t) (by positivity)
  circle_lower := by
    intro r hr hquarter
    refine ⟨Real.exp (-(1 / 16)) * (1 / 4 : ℝ) ^ (4 : ℕ), by positivity, fun i z hz => ?_⟩
    have hsmall : ‖z‖ ≤ 1 / 4 := hz.trans_le hquarter
    rw [hfactor i z (Or.inr hsmall), norm_mul, norm_mul, hz]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (gaussianFactor_circleLower hsmall) hr.le) (norm_nonneg _)

end RankinSelberg
end AbcLFunctions
