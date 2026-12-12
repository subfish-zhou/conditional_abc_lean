import AbcLFunctions.CentralSlice
import AbcLFunctions.InitialSeries
import AbcLFunctions.MellinInversion
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Phragmén–Lindelöf on the central slice. The right boundary comes from
the absolutely convergent Dirichlet series, and the left from Hypothesis 1.2. -/

open Asymptotics Filter Set
open scoped Topology

namespace AbcLFunctions

/-- A finite exponential order on bounded central vertical strips, away from
the bounded part containing the pole. -/
def CentralFiniteOrder {I : CurveInvariants} (D : DoubleDirichlet I) : Prop :=
  ∀ (E : RationalCurve) (b : ℝ), 1 < b →
    ∃ (C K : ℝ) (m : ℕ), 0 ≤ C ∧ 0 ≤ K ∧ ∀ w : ℂ,
      w.re ∈ Icc (1 / 2 : ℝ) b → 1 ≤ |w.im| →
      ‖D.Z E (1 / 2) w‖ ≤ C * Real.exp (K * |w.im| ^ m)

/-- Each absolute summand depends on the real part of the second argument. -/
theorem DirichletInputs.norm_term_eq_of_re_eq {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (s w w' : ℂ) (hw : w.re = w'.re) (i : ℤ × ℕ) :
    ‖P.term E s w i‖ = ‖P.term E s w' i‖ := by
  classical
  by_cases hi : SeriesIndex (I.conductor E) i
  · have hpos : 0 < i.1.natAbs * i.2 ^ 2 :=
      mul_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1)) (pow_pos hi.2.1 _)
    have hposR : (0 : ℝ) < (i.1.natAbs * i.2 ^ 2 : ℕ) := by exact_mod_cast hpos
    simp only [DirichletInputs.term, ite_eq_left hi, norm_div]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hposR,
      Complex.norm_cpow_eq_rpow_re_of_pos hposR, hw]
  · simp only [DirichletInputs.term, ite_eq_right hi]

/-- All sufficiently far right boundary lines of the central slice are
uniformly bounded in height. -/
theorem DoubleDirichlet.central_right_boundary_bound {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve)
    (hcompact : ∀ A : ℝ, 0 < A → ∃ C κ : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ A → ∀ d, TwistAdmissible (I.conductor E) d →
      ‖D.inputs.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ κ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b : ℝ, B < b → ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ,
      w.re = b → ‖D.Z E (1 / 2) w‖ ≤ C := by
  obtain ⟨C, κ, hC, hcompact'⟩ := hcompact 1 zero_lt_one
  have hcentre := hcompact' (1 / 2 : ℂ) (by norm_num) (by norm_num [norm_div])
  obtain ⟨B₀, hfar⟩ := central_far_right_of_uniform_twist_bounds D E hcompact
  let B := max (max 1 B₀) (κ + 1)
  have hB₁ : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hB₀ : B₀ ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hBκ : κ + 1 ≤ B := le_max_right _ _
  refine ⟨B, hB₁, fun b hb => ?_⟩
  let a := fun i : ℤ × ℕ => ‖D.inputs.term E (1 / 2) (b : ℂ) i‖
  have ha : Summable a := centralTermsSummable_of_convexity D.inputs E hC hcentre (b : ℂ)
    (by simpa using (hB₁.trans hb.le)) (by simpa using hBκ.trans_lt hb)
  refine ⟨(∑' i, a i) / 2, div_nonneg (tsum_nonneg fun _ => norm_nonneg _) (by norm_num), fun w hw => ?_⟩
  have heq i : ‖D.inputs.term E (1 / 2) w i‖ = a i :=
    D.inputs.norm_term_eq_of_re_eq E (1 / 2) w (b : ℂ) (by simpa using hw) i
  have hs : Summable (fun i => ‖D.inputs.term E (1 / 2) w i‖) := ha.congr (fun i => (heq i).symm)
  rw [hfar w (hw ▸ hB₀.trans_lt hb), norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr heq)

set_option maxHeartbeats 1500000 in
/-- The entire regularization and finite exponential order suffice for a
polynomial bound in the central strip once both boundary estimates hold. -/
theorem DoubleDirichlet.central_polynomial_strip {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve) {b L A R : ℝ}
    (hb : 1 < b) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hleft : ∀ w : ℂ, w.re = 1 / 2 → ‖D.Z E (1 / 2) w‖ ≤ L * (1 + |w.im|) ^ A)
    (hright : ∀ w : ℂ, w.re = b → ‖D.Z E (1 / 2) w‖ ≤ R)
    (horder : CentralFiniteOrder D) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w : ℂ, w.re ∈ Icc (1 / 2 : ℝ) b → 1 ≤ |w.im| →
      ‖D.Z E (1 / 2) w‖ ≤ C * (1 + |w.im|) ^ A := by
  obtain ⟨G, hG, hreg⟩ := D.central_regularization E
  obtain ⟨k, hk⟩ := exists_nat_ge A
  let f := fun w : ℂ => G w / (w + 1) ^ (k + 2 : ℕ)
  let U := Complex.re ⁻¹' Ioo (1 / 2 : ℝ) b
  let C₀ : ℝ := max (9 * L * (2 : ℝ) ^ k) (9 * R)
  have hC₀ : 0 ≤ C₀ := (by positivity : (0 : ℝ) ≤ 9 * R).trans (le_max_right _ _)
  have hnorm (w : ℂ) (hw : (1 / 2 : ℝ) ≤ w.re) : 1 ≤ ‖w + 1‖ := by
    have hz := Complex.abs_re_le_norm (w + 1)
    rw [Complex.add_re, Complex.one_re] at hz
    exact (show (1 : ℝ) ≤ |w.re + 1| by rw [abs_of_nonneg (by linarith)]; linarith).trans hz
  have hfAt (w : ℂ) (hw : (1 / 2 : ℝ) ≤ w.re) : DifferentiableAt ℂ f w := by
    have hw₀ : w ≠ 0 := fun hz => by rw [hz, Complex.zero_re] at hw; norm_num at hw
    have h₁ : w + 1 ≠ 0 := by
      intro h; have h' := hnorm w hw; rw [h, norm_zero] at h'; norm_num at h'
    exact (hG w (by simpa using hw₀)).differentiableAt.div
      (((differentiable_id.add_const (1 : ℂ)).pow (k + 2)).differentiableAt) (pow_ne_zero _ h₁)
  have hab : (1 / 2 : ℝ) < b := lt_trans (by norm_num) hb
  have hfd : DiffContOnCl ℂ f U := by
    constructor
    · intro w hw
      exact (hfAt w hw.1.le).differentiableWithinAt
    · have hclosure : closure U = Complex.re ⁻¹' Icc (1 / 2 : ℝ) b := by
        simp only [U, Complex.closure_preimage_re, closure_Ioo hab.ne]
      intro w hw
      rw [hclosure] at hw
      exact (hfAt w hw.1).continuousAt.continuousWithinAt
  have hf_norm (w : ℂ) (hw : (1 / 2 : ℝ) ≤ w.re) (hw₁ : w ≠ 1) :
      ‖f w‖ ≤ 9 * ‖D.Z E (1 / 2) w‖ / ‖w + 1‖ ^ k := by
    have hw₀ : w ≠ 0 := fun hz => by rw [hz, Complex.zero_re] at hw; norm_num at hw
    have hdist : ‖w - 1‖ ≤ 3 * ‖w + 1‖ := calc
      _ = ‖(w + 1) - (2 : ℂ)‖ := by congr 1; ring
      _ ≤ ‖w + 1‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by norm_num; linarith [hnorm w hw]
    dsimp only [f]
    rw [hreg w hw₀ hw₁, norm_div, norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ (3 * ‖w + 1‖) ^ 2 * ‖D.Z E (1 / 2) w‖ / ‖w + 1‖ ^ (k + 2) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hdist _) (norm_nonneg _)) (by positivity)
      _ = _ := by
        rw [pow_add]
        have hp : 0 < ‖w + 1‖ := zero_lt_one.trans_le (hnorm w hw)
        field_simp
        ring
  have hfleft (w : ℂ) (hw : w.re = 1 / 2) : ‖f w‖ ≤ C₀ := by
    have hw₁ : w ≠ 1 := fun hz => by norm_num [hz] at hw
    have hr := hnorm w hw.ge
    have hden : 0 < ‖w + 1‖ ^ k := pow_pos (zero_lt_one.trans_le hr) _
    have him : |w.im| ≤ ‖w + 1‖ := by simpa using Complex.abs_im_le_norm (w + 1)
    have hpow : (1 + |w.im|) ^ A ≤ (2 : ℝ) ^ k * ‖w + 1‖ ^ k := calc
      _ ≤ (1 + |w.im|) ^ (k : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (abs_nonneg _)) hk
      _ ≤ (2 * ‖w + 1‖) ^ k := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := mul_pow _ _ _
    refine (hf_norm w hw.ge hw₁).trans ?_
    calc
      _ ≤ 9 * (L * ((2 : ℝ) ^ k * ‖w + 1‖ ^ k)) / ‖w + 1‖ ^ k :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((hleft w hw).trans (mul_le_mul_of_nonneg_left hpow hL)) (by norm_num)) hden.le
      _ = 9 * L * (2 : ℝ) ^ k := by field_simp
      _ ≤ C₀ := le_max_left _ _
  have hfright (w : ℂ) (hw : w.re = b) : ‖f w‖ ≤ C₀ := by
    have hw' : (1 / 2 : ℝ) ≤ w.re := hw ▸ hab.le
    have hw₁ : w ≠ 1 := fun hz => by rw [hz, Complex.one_re] at hw; linarith
    refine (hf_norm w hw' hw₁).trans ?_
    calc
      _ ≤ 9 * ‖D.Z E (1 / 2) w‖ := div_le_self (by positivity) (one_le_pow₀ (hnorm w hw'))
      _ ≤ 9 * R := mul_le_mul_of_nonneg_left (hright w hw) (by norm_num)
      _ ≤ C₀ := le_max_right _ _
  obtain ⟨C, K, m, hC, hK, hgrowth⟩ := horder E b hb
  let rate := Real.pi / (2 * (b - 1 / 2))
  have hrate : 0 < rate := div_pos Real.pi_pos (by linarith)
  have hrate' : rate < Real.pi / (b - 1 / 2) := by
    dsimp only [rate]
    have hden : 0 < b - 1 / 2 := sub_pos.mpr hab
    rw [mul_comm, div_mul_eq_div_div]
    exact div_lt_self (div_pos Real.pi_pos hden) (by norm_num)
  have hlim : Tendsto (fun z : ℂ => |z.im|) (comap (abs ∘ Complex.im) atTop) atTop := tendsto_comap
  have hB : f =O[comap (abs ∘ Complex.im) atTop ⊓ 𝓟 U]
      (fun z => Real.exp (1 * Real.exp (rate * |z.im|))) := by
    apply isBigO_iff.mpr
    refine ⟨9 * C, ?_⟩
    rw [eventually_inf_principal]
    have hpow := ((isLittleO_pow_exp_pos_mul_atTop m hrate).const_mul_left K).bound zero_lt_one
    filter_upwards [hlim.eventually hpow, hlim.eventually (eventually_ge_atTop (1 : ℝ))] with w hw ht hU
    have hU' : w.re ∈ Icc (1 / 2 : ℝ) b := Ioo_subset_Icc_self hU
    have hw₁ : w ≠ 1 := fun hz => by norm_num [hz] at ht
    have hKp : 0 ≤ K * |w.im| ^ m := by positivity
    rw [Real.norm_of_nonneg hKp, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul] at hw
    rw [one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      _ ≤ 9 * ‖D.Z E (1 / 2) w‖ / ‖w + 1‖ ^ k := hf_norm w hU'.1 hw₁
      _ ≤ 9 * ‖D.Z E (1 / 2) w‖ :=
        div_le_self (by positivity) (one_le_pow₀ (hnorm w hU'.1))
      _ ≤ 9 * (C * Real.exp (K * |w.im| ^ m)) :=
        mul_le_mul_of_nonneg_left (hgrowth w hU' ht) (by norm_num)
      _ ≤ 9 * C * Real.exp (Real.exp (rate * |w.im|)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hw) (by positivity)
  refine ⟨C₀ * (b + 1) ^ (k + 2 : ℕ), ((k + 2 : ℕ) : ℝ), by positivity, by positivity, fun w hw ht => ?_⟩
  have hf_bound := PhragmenLindelof.vertical_strip hfd ⟨rate, hrate', 1, hB⟩ hfleft hfright hw.1 hw.2
  have hbnd : ‖w + 1‖ ≤ (b + 1) * (1 + |w.im|) := calc
    _ ≤ |(w + 1).re| + |(w + 1).im| := Complex.norm_le_abs_re_add_abs_im _
    _ = (w.re + 1) + |w.im| := by
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
      rw [abs_of_nonneg (by linarith [hw.1])]
    _ ≤ (b + 1) + |w.im| := by linarith [hw.2]
    _ ≤ _ := by nlinarith [mul_nonneg (zero_le_one.trans hb.le) (abs_nonneg w.im)]
  have hw₀ : w ≠ 0 := fun hz => by have h := hw.1; norm_num [hz] at h
  have hw₁ : w ≠ 1 := fun hz => by norm_num [hz] at ht
  have hwsub : 1 ≤ ‖w - 1‖ := by
    have h := Complex.abs_im_le_norm (w - 1)
    exact ht.trans (by simpa using h)
  have hGnorm : ‖G w‖ ≤ C₀ * ‖w + 1‖ ^ (k + 2) := by
    change ‖G w / (w + 1) ^ (k + 2 : ℕ)‖ ≤ C₀ at hf_bound
    rw [norm_div, norm_pow] at hf_bound
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le (hnorm w hw.1)) _)).mp hf_bound
  have hZnorm : ‖D.Z E (1 / 2) w‖ ≤ ‖G w‖ := by
    rw [hreg w hw₀ hw₁, norm_mul, norm_pow]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hwsub)
  rw [Real.rpow_natCast]
  calc
    _ ≤ C₀ * ‖w + 1‖ ^ (k + 2) := hZnorm.trans hGnorm
    _ ≤ C₀ * ((b + 1) * (1 + |w.im|)) ^ (k + 2) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbnd _) hC₀
    _ = _ := by rw [mul_pow, mul_assoc]

/-- Hypothesis 1.2 provides the left boundary estimate. Absolute convergence
provides a bounded right boundary, which can be taken beyond any given strip. -/
theorem DoubleDirichlet.strip_growth_of_finite_order {I : CurveInvariants}
    (D : DoubleDirichlet I) {θ : ℝ} (hLindelof : LindelofBound D θ)
    (hcompact : ∀ (E : RationalCurve) A, 0 < A → ∃ C κ : ℝ, 0 ≤ C ∧ ∀ s : ℂ,
      (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ A → ∀ d, TwistAdmissible (I.conductor E) d →
      ‖D.inputs.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ κ)
    (horder : CentralFiniteOrder D) (E : RationalCurve) (b : ℝ) (hb : 1 < b) :
    ∃ C A : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ ∀ w : ℂ, w.re ∈ Icc (1 / 2 : ℝ) b → 1 ≤ |w.im| →
      ‖D.Z E (1 / 2) w‖ ≤ C * (1 + |w.im|) ^ A := by
  obtain ⟨C, hC, A, _, hL⟩ := hLindelof 1 zero_lt_one
  obtain ⟨B, hB₁, hbound⟩ := D.central_right_boundary_bound E (hcompact E)
  let b' := max b B + 1
  have hb' : b < b' := (le_max_left _ _).trans_lt (lt_add_one _)
  have hB : B < b' := (le_max_right _ _).trans_lt (lt_add_one _)
  obtain ⟨R, hR, hright⟩ := hbound b' hB
  have hleft (w : ℂ) (hw : w.re = 1 / 2) :
      ‖D.Z E (1 / 2) w‖ ≤ (C * (I.conductor E : ℝ) ^ (θ + 1)) * (1 + |w.im|) ^ A := by
    have h : criticalLine w.im = w := Complex.ext hw.symm rfl
    simpa only [h] using hL E w.im
  have hCN : 0 ≤ C * (I.conductor E : ℝ) ^ (θ + 1) := by positivity
  obtain ⟨C', A', hC', hA', hh⟩ :=
    D.central_polynomial_strip E (hb.trans hb') hCN hR hleft hright horder
  exact ⟨C', A', hC', hA', fun w hw ht => hh w ⟨hw.1, hw.2.trans hb'.le⟩ ht⟩

end AbcLFunctions
