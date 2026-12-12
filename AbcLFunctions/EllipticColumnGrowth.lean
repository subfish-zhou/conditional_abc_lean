import AbcLFunctions.ContinuationGrowth
import AbcLFunctions.DirichletRowGrowth
import SeveralComplexVariables.Analyticity

open Complex Set

namespace AbcLFunctions

noncomputable section

/-- The actual s-first column expansion of (2.9), with fixed bounded weights
on the twisting and correction indices. Indicators give its square-class
projections. -/
def ellipticColumnSum {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (weight : ℤ × ℕ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∑' i, weight i * P.term E z.1 z.2 i

/-- The full-strip bound for the one-variable incomplete twists supplies
a polynomially weighted summable majorant for the actual s-first columns. -/
theorem ellipticColumn_verticalStrip_majorant {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (weight : ℤ × ℕ → ℂ) (hWeight : ∀ i, ‖weight i‖ ≤ 1)
    {A C ρ σ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (k : ℕ)
    (hL : ∀ s : ℂ, |s.re| ≤ A → ∀ d, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ ρ * (1 + ‖s‖) ^ k)
    (hσ : 6 + 2 * A ≤ σ) (hρ : ρ + 1 < σ) :
    ∃ F : ℤ × ℕ → ℝ, Summable F ∧ (∀ i, 0 ≤ F i) ∧
      ∀ i (s w : ℂ), |s.re| ≤ A → σ ≤ w.re →
        ‖weight i * P.term E s w i‖ ≤ F i * (1 + ‖s‖) ^ k := by
  classical
  let b : ℤ → ℝ := fun d => C * (d.natAbs : ℝ) ^ (ρ - σ)
  let c : ℕ → ℝ := fun m => 1 / (m : ℝ) ^ (2 : ℕ)
  have hcast (d : ℤ) : (d.natAbs : ℝ) = |(d : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb : Summable b := by
    have h := (Real.summable_abs_int_rpow (b := σ - ρ) (by linarith)).mul_left C
    simpa only [b, hcast, neg_sub] using h
  have hc : Summable c := Real.summable_one_div_nat_pow.mpr (by decide)
  have hb₀ (d : ℤ) : 0 ≤ b d := by dsimp [b]; positivity
  have hc₀ (m : ℕ) : 0 ≤ c m := by dsimp [c]; positivity
  refine ⟨fun i => b i.1 * c i.2, hb.mul_of_nonneg hc hb₀ hc₀,
    fun i => mul_nonneg (hb₀ _) (hc₀ _), fun i s w hs hw => ?_⟩
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hWeight i)).trans ?_
  by_cases hi : SeriesIndex (I.conductor E) i
  · let d : ℝ := i.1.natAbs
    let m : ℝ := i.2
    have hd1 : 1 ≤ d := by
      dsimp [d]
      exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1)
    have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast (show 1 ≤ i.2 from hi.2.1)
    have hd : 0 < d := zero_lt_one.trans_le hd1
    have hm : 0 < m := zero_lt_one.trans_le hm1
    have hP := correction_norm_le_of_re_lower P E hA (abs_le.mp hs).1 hi
    have hbase : ((i.1.natAbs * i.2 ^ (2 : ℕ) : ℕ) : ℂ) =
        ((d * m ^ (2 : ℕ) : ℝ) : ℂ) := by push_cast; rfl
    rw [DirichletInputs.term, ite_eq_left hi, norm_div, norm_mul, hbase,
      norm_cpow_eq_rpow_re_of_pos (by positivity), Real.mul_rpow hd.le (by positivity)]
    have hpow : (m ^ (2 : ℕ)) ^ w.re = m ^ (2 * w.re) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul hm.le, Real.rpow_natCast]
    rw [hpow]
    calc
      _ ≤ (C * d ^ ρ * (1 + ‖s‖) ^ k * m ^ (10 + 4 * A)) / (d ^ w.re * m ^ (2 * w.re)) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (hL s hs _ hi.1) hP (norm_nonneg _) (by positivity)) (by positivity)
      _ = C * d ^ (ρ - w.re) * m ^ (10 + 4 * A - 2 * w.re) * (1 + ‖s‖) ^ k := by
        rw [Real.rpow_sub hd, Real.rpow_sub hm]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hd w.re), ne_of_gt (Real.rpow_pos_of_pos hm (2 * w.re))]
      _ ≤ _ := by
        change _ ≤ C * d ^ (ρ - σ) * (1 / m ^ (2 : ℕ)) * (1 + ‖s‖) ^ k
        rw [show 1 / m ^ (2 : ℕ) = m ^ (-2 : ℝ) by rw [Real.rpow_neg hm.le, Real.rpow_two, one_div]]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)) hC)
          (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by positivity) (by positivity)
  · simp only [DirichletInputs.term, ite_eq_right hi, norm_zero]
    exact mul_nonneg (mul_nonneg (hb₀ _) (hc₀ _)) (by positivity)

open Continuation in
/-- The s-first columns are jointly analytic on their full initial tube and
polynomially bounded there, given the one-variable elliptic strip estimate. -/
theorem ellipticColumn_analytic_and_growth_of_twist_strip {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) (weight : ℤ × ℕ → ℂ) (hWeight : ∀ i, ‖weight i‖ ≤ 1)
    {A C ρ σ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (k : ℕ)
    (hL : ∀ s : ℂ, |s.re| ≤ A → ∀ d, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ ρ * (1 + ‖s‖) ^ k)
    (hσ : 6 + 2 * A ≤ σ) (hρ : ρ + 1 < σ) :
    let U : Set (ℝ × ℝ) := {p | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2}
    AnalyticOnNhd ℂ (ellipticColumnSum P E weight) (tube U) ∧
      TubePolynomialGrowth (ellipticColumnSum P E weight) U := by
  obtain ⟨F, hF, hF₀, hbound⟩ := ellipticColumn_verticalStrip_majorant P E weight hWeight hA hC k hL hσ hρ
  let V : Set (ℂ × ℂ) := {z | |z.1.re| < A ∧ σ < z.2.re}
  have hV : IsOpen V := (isOpen_lt (continuous_abs.comp (continuous_re.comp continuous_fst)) continuous_const).inter
    (isOpen_lt continuous_const (continuous_re.comp continuous_snd))
  have hdef : tube {p : ℝ × ℝ | |p.1 + 1 / 2| < A ∧ σ < p.2 + 1 / 2} = V := by
    ext z
    simp [tube, centeredReal, V]
  constructor
  · rw [hdef]
    apply DifferentiableOn.analyticOnNhd_of_finiteDimensional _ hV
    intro z hz
    let T := ‖z‖ + 1
    let W := V ∩ {x : ℂ × ℂ | ‖x‖ < T}
    have hW : IsOpen W := hV.inter (isOpen_lt continuous_norm continuous_const)
    have hzW : z ∈ W := ⟨hz, by dsimp [T]; linarith⟩
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableOn.differentiableAt _ (hW.mem_nhds hzW)
    exact differentiableOn_tsum_of_uniform_majorant (hF.mul_right ((1 + T) ^ k)) hW
      (fun i => (term_differentiable_joint P E i).const_mul (weight i)) (fun i x hx => by
        refine (hbound i x.1 x.2 hx.1.1.le hx.1.2.le).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add_right ((norm_fst_le x).trans hx.2.le) 1) _) (hF₀ i))
  · intro K _ hK
    refine ⟨∑' i, F i, tsum_nonneg hF₀, k, fun z hz => ?_⟩
    have hz' : z ∈ V := hdef ▸ (show z ∈ tube _ from hK hz)
    have hmaj := hF.mul_right ((1 + ‖z.1‖) ^ k)
    have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun i => hbound i z.1 z.2 hz'.1.le hz'.2.le) hmaj
    calc
      _ ≤ ∑' i, ‖weight i * P.term E z.1 z.2 i‖ := norm_tsum_le_tsum_norm hs
      _ ≤ ∑' i, F i * (1 + ‖z.1‖) ^ k :=
        hs.tsum_le_tsum (fun i => hbound i z.1 z.2 hz'.1.le hz'.2.le) hmaj
      _ = (∑' i, F i) * (1 + ‖z.1‖) ^ k := tsum_mul_right
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (add_le_add_right (norm_fst_le z) 1) _) (tsum_nonneg hF₀)

end

end AbcLFunctions
