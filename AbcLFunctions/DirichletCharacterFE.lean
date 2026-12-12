import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.Analysis.Complex.CauchyIntegral

/-! The actual Dirichlet-character factor in the (w)-functional equation of §2.3. -/

open Complex
open scoped BigOperators Classical

namespace AbcLFunctions.DirichletSide

noncomputable section

variable {q : ℕ} [NeZero q]

/-- The product that deletes the Euler factors at the finite set of primes `S`. -/
def omittedEuler (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℂ) : ℂ :=
  ∏ p ∈ S, (1 - χ (p : ZMod q) * (p : ℂ) ^ (-w))

/-- The incomplete primitive Dirichlet L-function used in (2.10). -/
def incompleteL (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℂ) : ℂ :=
  DirichletCharacter.LFunction χ w * omittedEuler χ S w

omit [NeZero q] in
theorem omittedEuler_differentiable (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    Differentiable ℂ (omittedEuler χ S) := by
  unfold omittedEuler
  intro w
  refine DifferentiableAt.fun_finsetProd fun p hp => ?_
  have hnonzero : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS p hp).ne_zero
  exact (differentiableAt_const (1 : ℂ)).sub
    ((differentiableAt_id.neg.const_cpow (Or.inl hnonzero)).const_mul _)

omit [NeZero q] in
theorem omittedEuler_ne_zero (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {w : ℂ} (hw : 0 < w.re) :
    omittedEuler χ S w ≠ 0 := by
  unfold omittedEuler
  refine Finset.prod_ne_zero_iff.mpr fun p hp => sub_ne_zero.mpr ?_
  let z := χ (p : ZMod q) * (p : ℂ) ^ (-w)
  have hpow : ‖(p : ℂ) ^ (-w)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos (hS p hp).pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (hS p hp).one_lt) (neg_lt_zero.mpr hw)
  have hz : ‖z‖ < 1 := by
    dsimp only [z]
    rw [norm_mul]
    calc
      _ ≤ 1 * ‖(p : ℂ) ^ (-w)‖ :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)
      _ < 1 := by simpa using hpow
  change (1 : ℂ) ≠ z
  intro heq
  rw [← heq, norm_one] at hz
  exact (lt_irrefl _ hz)

/-- Deleting primes of `B` is exactly the L-function of the character
induced to modulus `q * B`. -/
theorem incompleteL_eq_changeLevel {B : ℕ} [NeZero B]
    (χ : DirichletCharacter ℂ q) {w : ℂ} (hw : w ≠ 1) :
    incompleteL χ B.primeFactors w =
      DirichletCharacter.LFunction (DirichletCharacter.changeLevel (dvd_mul_right q B) χ) w := by
  rw [DirichletCharacter.LFunction_changeLevel (dvd_mul_right q B) χ (Or.inr hw)]
  unfold incompleteL omittedEuler
  congr 1
  rw [Nat.primeFactors_mul (NeZero.ne q) (NeZero.ne B)]
  apply Finset.prod_subset Finset.subset_union_right
  intro p hp hpB
  have hpQ := (Finset.mem_union.mp hp).resolve_right hpB
  have hpQdvd := Nat.dvd_of_mem_primeFactors hpQ
  have hnu : ¬ IsUnit (p : ZMod q) := by
    rw [ZMod.isUnit_iff_coprime]
    exact ((Nat.prime_of_mem_primeFactors hpQ).coprime_iff_not_dvd).not.mpr (not_not.mpr hpQdvd)
  rw [χ.map_nonunit hnu, zero_mul, sub_zero]

/-- The Archimedean ratio written with an entire reciprocal factor. -/
def gammaRatio (χ : DirichletCharacter ℂ q) (w : ℂ) : ℂ :=
  DirichletCharacter.gammaFactor χ (1 - w) * (DirichletCharacter.gammaFactor χ w)⁻¹

omit [NeZero q] in
theorem gammaFactor_ne_zero_of_re_pos (χ : DirichletCharacter ℂ q) {w : ℂ}
    (hw : 0 < w.re) : DirichletCharacter.gammaFactor χ w ≠ 0 := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def]
    exact Gammaℝ_ne_zero_of_re_pos hw
  · rw [h.gammaFactor_def]
    apply Gammaℝ_ne_zero_of_re_pos
    simp only [add_re, one_re]
    linarith

omit [NeZero q] in
theorem differentiable_gammaFactor_inv (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (fun w => (DirichletCharacter.gammaFactor χ w)⁻¹) := by
  rcases χ.even_or_odd with h | h
  · simp only [h.gammaFactor_def]
    exact differentiable_Gammaℝ_inv
  · simp only [h.gammaFactor_def]
    exact differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)

private theorem differentiableAt_Gammaℝ_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Gammaℝ z := by
  unfold Gammaℝ
  refine ((differentiableAt_id.neg.div_const _).const_cpow (Or.inl ?_)).mul ?_
  · exact ofReal_ne_zero.mpr Real.pi_ne_zero
  · have hp : 0 < (z / 2).re := by
      rw [div_ofNat_re]
      positivity
    refine (differentiableAt_Gamma _ fun n h => ?_).comp z (differentiableAt_id.div_const _)
    have heq := congrArg Complex.re h
    rw [neg_re, natCast_re] at heq
    linarith [Nat.cast_nonneg (α := ℝ) n]

omit [NeZero q] in
theorem differentiableAt_gammaFactor_of_re_pos (χ : DirichletCharacter ℂ q) {w : ℂ}
    (hw : 0 < w.re) : DifferentiableAt ℂ (DirichletCharacter.gammaFactor χ) w := by
  change DifferentiableAt ℂ (fun z => DirichletCharacter.gammaFactor χ z) w
  rcases χ.even_or_odd with h | h
  · simp only [h.gammaFactor_def]
    exact differentiableAt_Gammaℝ_of_re_pos hw
  · simp only [h.gammaFactor_def]
    have hw1 : 0 < (w + 1).re := by simp only [add_re, one_re]; linarith
    exact (differentiableAt_Gammaℝ_of_re_pos hw1).comp w (differentiableAt_id.add_const _)

/-- The factor (A_{psi,C}(w)) before deriving its independence of the
squarefree representative. The explicit `rootNumber χ` is retained. -/
def reflectionMultiplier (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (Q : ℕ) (w : ℂ) : ℂ :=
  (Q : ℂ) ^ ((1 / 2 : ℂ) - w) * DirichletCharacter.rootNumber χ * gammaRatio χ w *
    (omittedEuler χ S w / omittedEuler χ S (1 - w))

/-- The reflection multiplier sees only the parity, root number, and values at the
omitted primes, apart from the fixed part of the conductor. -/
theorem reflectionMultiplier_eq_of_same_data {q' : ℕ} [NeZero q']
    (χ : DirichletCharacter ℂ q) (χ' : DirichletCharacter ℂ q') (S : Finset ℕ) (Q : ℕ)
    (hparity : χ.Even ↔ χ'.Even)
    (hε : DirichletCharacter.rootNumber χ = DirichletCharacter.rootNumber χ')
    (hlocal : ∀ p ∈ S, χ (p : ZMod q) = χ' (p : ZMod q')) (w : ℂ) :
    reflectionMultiplier χ S Q w = reflectionMultiplier χ' S Q w := by
  have hγ (s : ℂ) : DirichletCharacter.gammaFactor χ s =
      DirichletCharacter.gammaFactor χ' s := by
    simp only [DirichletCharacter.gammaFactor, hparity]
  have he (s : ℂ) : omittedEuler χ S s = omittedEuler χ' S s := by
    unfold omittedEuler
    exact Finset.prod_congr rfl fun p hp => by rw [hlocal p hp]
  simp only [reflectionMultiplier, hε, gammaRatio, hγ, he]

omit [NeZero q] in
theorem imaginary_part_zero_of_quadratic (χ : DirichletCharacter ℂ q)
    (hquad : χ.IsQuadratic) (n : ℕ) : (χ (n : ZMod q)).im = 0 := by
  rcases hquad (n : ZMod q) with h | h | h <;> simp [h]

/-- The matrix-entry factors are holomorphic in the entire half-plane where they
are used in the (w)-reflection. -/
theorem reflectionMultiplier_analyticOnNhd (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) {Q : ℕ} (hQ : Q ≠ 0) :
    AnalyticOnNhd ℂ (reflectionMultiplier χ S Q) {w | w.re < 1} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_re continuous_const)
  intro w hw
  have hw' : 0 < (1 - w).re := by
    change w.re < 1 at hw
    simp only [sub_re, one_re]
    linarith
  have hreflect : DifferentiableAt ℂ (fun z : ℂ => 1 - z) w :=
    (differentiableAt_const (1 : ℂ)).sub differentiableAt_id
  have hGamma : DifferentiableAt ℂ (gammaRatio χ) w :=
    ((differentiableAt_gammaFactor_of_re_pos χ hw').comp w hreflect).mul
      (differentiable_gammaFactor_inv χ w)
  have hEuler := omittedEuler_differentiable χ S hS
  have hratio : DifferentiableAt ℂ (fun z => omittedEuler χ S z / omittedEuler χ S (1 - z)) w :=
    (hEuler w).div ((hEuler (1 - w)).comp w hreflect) (omittedEuler_ne_zero χ S hS hw')
  have hpower : DifferentiableAt ℂ (fun z : ℂ => (Q : ℂ) ^ ((1 / 2 : ℂ) - z)) w :=
    ((differentiableAt_const ((1 / 2 : ℂ))).sub differentiableAt_id).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr hQ))
  exact (((hpower.mul_const _).mul hGamma).mul hratio).differentiableWithinAt

/-- The exact primitive functional equation for an incomplete quadratic Dirichlet
L-function, with a conductor written as `Q * n₀`. -/
theorem incompleteL_reflect (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hquad : χ.IsQuadratic) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {Q n₀ : ℕ} (hcond : q = Q * n₀) {w : ℂ}
    (hw₀ : 0 < w.re) (hw₁ : w.re < 1) :
    incompleteL χ S w = reflectionMultiplier χ S Q w *
      (n₀ : ℂ) ^ ((1 / 2 : ℂ) - w) * incompleteL χ S (1 - w) := by
  have hdual : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hquad.sq_eq_one)
  have hw' : 0 < (1 - w).re := by simp only [sub_re, one_re]; linarith
  have hwne : w ≠ 0 := fun h => by simp [h] at hw₀
  have hw'ne : 1 - w ≠ 0 := fun h => by simp [h] at hw'
  have hgamma := gammaFactor_ne_zero_of_re_pos χ hw'
  have hComplete : DirichletCharacter.completedLFunction χ (1 - w) =
      DirichletCharacter.LFunction χ (1 - w) * DirichletCharacter.gammaFactor χ (1 - w) :=
    ((eq_div_iff hgamma).mp (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _
      (Or.inl hw'ne))).symm
  have h := hχ.completedLFunction_one_sub (1 - w)
  rw [sub_sub_cancel, hdual, hComplete] at h
  have hpower : (q : ℂ) ^ (1 - w - 1 / 2) =
      (Q : ℂ) ^ ((1 / 2 : ℂ) - w) * (n₀ : ℂ) ^ ((1 / 2 : ℂ) - w) := by
    rw [show (1 - w - 1 / 2 : ℂ) = 1 / 2 - w by ring,
      hcond, Nat.cast_mul, natCast_mul_natCast_cpow]
  rw [hpower] at h
  unfold incompleteL reflectionMultiplier gammaRatio
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (Or.inl hwne), h]
  field_simp [omittedEuler_ne_zero χ S hS hw', gammaFactor_ne_zero_of_re_pos χ hw₀]

/-- The pole-cleared incomplete L-function. At `w = 1` the value is supplied
by the explicit trivial-character residue, so the resulting function is entire. -/
def regularizedIncompleteL (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (w : ℂ) : ℂ :=
  (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q w
    else (w - 1) * DirichletCharacter.LFunction χ w) * omittedEuler χ S w

theorem regularizedIncompleteL_apply_of_ne_one (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    {w : ℂ} (hw : w ≠ 1) :
    regularizedIncompleteL χ S w = (w - 1) * incompleteL χ S w := by
  unfold regularizedIncompleteL incompleteL
  split_ifs with h
  · subst χ
    rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hw]
    ring
  · ring

theorem regularizedIncompleteL_entire (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : Differentiable ℂ (regularizedIncompleteL χ S) := by
  have hc := omittedEuler_differentiable χ S hS
  change Differentiable ℂ (fun w =>
    (if χ = 1 then DirichletCharacter.LFunctionTrivChar₁ q w
      else (w - 1) * DirichletCharacter.LFunction χ w) * omittedEuler χ S w)
  by_cases hχ : χ = 1
  · simpa only [ite_eq_left hχ] using
      (DirichletCharacter.differentiable_LFunctionTrivChar₁ q).fun_mul hc
  · simp only [ite_eq_right hχ]
    have hsub : Differentiable ℂ (fun w : ℂ => w - 1) := differentiable_id.sub_const _
    exact (hsub.fun_mul (DirichletCharacter.differentiable_LFunction hχ)).fun_mul hc

end

end AbcLFunctions.DirichletSide
