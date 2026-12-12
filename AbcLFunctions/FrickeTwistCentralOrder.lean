import AbcLFunctions.LocalEulerNonvanishing
import AbcLFunctions.HasseSatakeVerified
import AbcLFunctions.RamifiedGoodTwist
import AbcLFunctions.IncompleteFromFull
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Analysis.Analytic.Order

/-! Finite Euler factors of a character twist preserve the central vanishing order. -/

namespace AbcLFunctions

open ArithmeticFunction Polynomial
open scoped BigOperators LSeries.notation

noncomputable section

private def weightedCoefficients {q : ℕ} (χ : DirichletCharacter ℂ q)
    (A : ArithmeticFunction ℤ) : ℕ → ℂ := fun n => χ (n : ZMod q) * (A n : ℂ)

private lemma weightedCoefficients_mul {q : ℕ} (χ : DirichletCharacter ℂ q)
    (A B : ArithmeticFunction ℤ) :
    LSeries.convolution (weightedCoefficients χ A) (weightedCoefficients χ B) =
      weightedCoefficients χ (A * B) := by
  have h := χ.mul_convolution_distrib ((↑A : ArithmeticFunction ℂ) : ℕ → ℂ)
    ((↑B : ArithmeticFunction ℂ) : ℕ → ℂ)
  rw [ArithmeticFunction.coe_mul, ← ArithmeticFunction.intCoe_mul] at h
  exact h

private lemma weightedCoefficients_summable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (A : ArithmeticFunction ℤ) {z : ℂ} (h : LSeriesSummable (fun n => (A n : ℂ)) z) :
    LSeriesSummable (weightedCoefficients χ A) z := χ.LSeriesSummable_mul h

private lemma weighted_local_eval {q p : ℕ} (χ : DirichletCharacter ℂ q) (hp : p.Prime)
    (P : ℤ[X]) (z : ℂ) :
    let A := ArithmeticFunction.ofPowerSeries p (P : PowerSeries ℤ)
    LSeriesSummable (weightedCoefficients χ A) z ∧ LSeries (weightedCoefficients χ A) z =
      P.eval₂ (Int.castRingHom ℂ) (χ (p : ZMod q) * (p : ℂ) ^ (-z)) := by
  dsimp only
  let A := ArithmeticFunction.ofPowerSeries p (P : PowerSeries ℤ)
  let T := (Finset.range (P.natDegree+1)).image (fun k => p^k)
  have hzero : ∀ n ∉ T, LSeries.term (weightedCoefficients χ A) z n = 0 := by
    intro n hn
    have hA : A n = 0 := by
      by_cases h : ∃ k, p ^ k = n
      · obtain ⟨k, rfl⟩ := h
        have hdeg : P.natDegree < k := by
          by_contra! hle
          exact hn (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
        rw [show A (p ^ k) = P.coeff k by
          dsimp only [A]; rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt, Polynomial.coeff_coe]]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
      · dsimp only [A]
        rw [ArithmeticFunction.ofPowerSeries_apply hp.one_lt, Function.extend_apply' _ _ _ h]
        rfl
    simp [LSeries.term, weightedCoefficients, hA]
  have hsum : HasSum (LSeries.term (weightedCoefficients χ A) z) (∑ n ∈ T, LSeries.term (weightedCoefficients χ A) z n) := hasSum_sum_of_ne_finset_zero hzero
  refine ⟨hsum.summable, ?_⟩
  change LSeries (weightedCoefficients χ A) z = _
  unfold LSeries
  rw [tsum_eq_sum hzero, Finset.sum_image (Nat.pow_right_injective hp.one_lt).injOn,
    Polynomial.eval₂_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero)]
  simp only [weightedCoefficients, A, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt,
    Polynomial.coeff_coe, Int.coe_castRingHom, Nat.cast_pow, map_pow, div_eq_mul_inv, mul_pow]
  rw [← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_neg, ← mul_neg, Complex.cpow_nat_mul]
  ring

/-- Finite reciprocal factors of the character-twisted Hasse–Weil series. -/
def characterOmittedFactors {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : RationalCurve) (M : ℕ) (z : ℂ) : ℂ :=
  ∏ v ∈ rationalOmittedPlaces M, (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
    (χ (rationalPlacePrime v : ZMod q) * (rationalPlacePrime v : ℂ)^(-z))

private theorem weighted_product_eval {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : RationalCurve) (S : Finset RationalEulerPlace) (z : ℂ) :
    let B := ∏ v ∈ S, ArithmeticFunction.ofPowerSeries (rationalPlacePrime v)
      (rationalPlacePolynomial E v : PowerSeries ℤ)
    LSeriesSummable (weightedCoefficients χ B) z ∧
      LSeries (weightedCoefficients χ B) z = ∏ v ∈ S,
        (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
          (χ (rationalPlacePrime v : ZMod q) * (rationalPlacePrime v : ℂ)^(-z)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have he : weightedCoefficients χ 1 = LSeries.delta := by
      funext n
      by_cases h : n = 1 <;> simp [weightedCoefficients, LSeries.delta, h]
    rw [he, LSeries_delta]
    exact ⟨(hasSum_sum_of_ne_finset_zero (s := ({1} : Finset ℕ)) (fun n hn =>
      by rw [LSeries.term_delta, ite_eq_right (by simpa using hn)] )).summable, rfl⟩
  | insert v S hv ih =>
    have hp := weighted_local_eval χ (rationalPlacePrime_prime v) (rationalPlacePolynomial E v) z
    simp only [Finset.prod_insert hv, ← weightedCoefficients_mul]
    exact ⟨hp.1.convolution ih.1, (LSeries_convolution' hp.1 ih.1).trans (congrArg₂ (· * ·) hp.2 ih.2)⟩

theorem characterOmittedFactors_differentiable {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : RationalCurve) (M : ℕ) : Differentiable ℂ (characterOmittedFactors χ E M) := by
  unfold characterOmittedFactors
  apply Differentiable.fun_finsetProd
  intro v _
  simp only [Polynomial.eval₂_eq_sum_range]
  apply Differentiable.fun_sum
  intro k _
  have : NeZero (rationalPlacePrime v : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (rationalPlacePrime_prime v).ne_zero⟩
  exact (differentiable_const _).mul (((differentiable_const _).mul
    ((differentiable_const_cpow_of_neZero _).comp differentiable_id.neg)).pow k)

theorem characterOmittedFactors_one_ne_zero {q : ℕ} (χ : DirichletCharacter ℂ q)
    (E : RationalCurve) (M : ℕ) : characterOmittedFactors χ E M 1 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro v _
  let p := rationalPlacePrime v
  have hp : p.Prime := rationalPlacePrime_prime v
  have hpR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hpC : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let a := χ (p : ZMod q)
  change (rationalPlacePolynomial E v).eval₂ _ (a * (p:ℂ) ^ (-(1:ℂ))) ≠ 0
  by_cases h : a = 0
  · rw [h, zero_mul, Polynomial.eval₂_at_zero]
    simp [rationalPlacePolynomial_coeff_zero]
  have hn : ‖a‖ = 1 := by
    by_cases hu : IsUnit (p : ZMod q)
    · exact χ.unit_norm_eq_one hu.unit
    · exact (h (χ.map_nonunit hu)).elim
  let t : ℂ := 1 - Complex.log a / (Real.log p : ℂ)
  have hl : Real.log p ≠ 0 := (Real.log_pos hpR).ne'
  have hlC : (Real.log p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl
  have ht : t.re = 1 := by
    simp only [t, Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, Complex.log_re, hn, Real.log_one, zero_div, sub_zero]
  have he : (p:ℂ)^(-t) = a * (p:ℂ)^(-(1:ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hpC, Complex.cpow_def_of_ne_zero hpC,
      ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity : (0:ℝ) ≤ p)]
    rw [show (Real.log p : ℂ)*(-t) = Complex.log a + (Real.log p : ℂ)*(-1) by
      dsimp only [t]; field_simp [hlC]; ring, Complex.exp_add, Complex.exp_log h]
  rw [← he]
  exact rationalPlacePolynomial_eval_ne_zero_of_hasse finiteFieldHasseBound E v (by rw [ht]; norm_num)

set_option maxHeartbeats 1500000 in
/-- Comparison on the classical Dirichlet half-plane extends to the center,
even if the full coefficients at the finitely many omitted primes differ. -/
theorem characterTwist_eq_of_unramified_coefficients {q : ℕ}
    (χ : DirichletCharacter ℂ q) (I : CurveInvariants) (E W : RationalCurve)
    {M : ℕ} (hM : M ≠ 0)
    (hcoeff : ∀ n : ℕ, n.Coprime M → χ (n : ZMod q) * (E.val.LFunction n : ℂ) = W.val.LFunction n)
    (G : ℂ → ℂ) (hG : Differentiable ℂ G) {B : ℝ}
    (hright : ∀ s : ℂ, B < s.re →
      G s = LSeries (fun n : ℕ => χ (n : ZMod q) * (E.val.LFunction n : ℂ)) s) :
    G * characterOmittedFactors χ E M = I.lFunction W * rationalOmittedPolynomialProduct W M := by
  let P := characterOmittedFactors χ E M
  let H := rationalOmittedPolynomialProduct W M
  have hP := characterOmittedFactors_differentiable χ E M
  have hH := rationalOmittedPolynomialProduct_differentiable W M
  have hglobal : G * P = I.lFunction W * H := by
    apply entire_eq_of_eq_rightHalfPlane (hG.mul hP) ((I.lFunction_entire W).mul hH) (max B 4)
    intro z hz
    have hz4 := (le_max_right B 4).trans_lt hz
    have hp := weighted_product_eval χ E (rationalOmittedPlaces M) z
    change LSeriesSummable (weightedCoefficients χ (rationalOmittedPolynomialSeries E M)) z ∧
      LSeries (weightedCoefficients χ (rationalOmittedPolynomialSeries E M)) z = P z at hp
    have hG' := weightedCoefficients_summable χ _ (rationalLFunction_summable E hz4)
    have he : G z * P z = LSeries (weightedCoefficients χ (coprimeTruncation E.val.LFunction M)) z := by
      rw [hright z ((le_max_left B 4).trans_lt hz)]
      change LSeries (weightedCoefficients χ E.val.LFunction) z * _ = _
      rw [show P z = LSeries (weightedCoefficients χ (rationalOmittedPolynomialSeries E M)) z from hp.2.symm,
        ← LSeries_convolution' hG' hp.1, weightedCoefficients_mul, rationalLFunction_mul_omitted E hM]
    have hw := rationalLFunction_summable W hz4
    have hwp := rationalOmittedPolynomialSeries_eval W M z
    have he' : I.lFunction W z * H z = LSeries (fun n => (coprimeTruncation W.val.LFunction M n : ℂ)) z := by
      rw [I.lFunction_eq_series W z (by linarith), WeierstrassCurve.LSeries]
      change LSeries ((↑W.val.LFunction : ArithmeticFunction ℂ) : ℕ → ℂ) z * _ = _
      have hW : LSeriesSummable ((↑W.val.LFunction : ArithmeticFunction ℂ) : ℕ → ℂ) z := hw
      have hK : LSeriesSummable ((↑(rationalOmittedPolynomialSeries W M) : ArithmeticFunction ℂ) : ℕ → ℂ) z := hwp.1
      rw [show H z = LSeries ((↑(rationalOmittedPolynomialSeries W M) : ArithmeticFunction ℂ) : ℕ → ℂ) z
          from hwp.2.symm, ← ArithmeticFunction.LSeries_mul' hW hK,
          ← ArithmeticFunction.intCoe_mul, rationalLFunction_mul_omitted W hM]
      rfl
    change G z * P z = I.lFunction W z * H z
    rw [he, he']
    apply congrArg (LSeries · z)
    funext n
    change χ (n : ZMod q) * (((if n.Coprime M then E.val.LFunction n else 0) : ℤ) : ℂ) =
      (((if n.Coprime M then W.val.LFunction n else 0) : ℤ) : ℂ)
    by_cases hn : n.Coprime M
    · simpa only [ite_eq_left hn] using hcoeff n hn
    · simp only [ite_eq_right hn, Int.cast_zero, mul_zero]
  exact hglobal

theorem characterTwist_center_order_of_unramified_coefficients {q : ℕ}
    (χ : DirichletCharacter ℂ q) (I : CurveInvariants) (E W : RationalCurve)
    {M : ℕ} (hM : M ≠ 0)
    (hcoeff : ∀ n : ℕ, n.Coprime M → χ (n : ZMod q) * (E.val.LFunction n : ℂ) = W.val.LFunction n)
    (G : ℂ → ℂ) (hG : Differentiable ℂ G) {B : ℝ}
    (hright : ∀ s : ℂ, B < s.re →
      G s = LSeries (fun n : ℕ => χ (n : ZMod q) * (E.val.LFunction n : ℂ)) s) :
    analyticOrderAt G 1 = analyticOrderAt (I.lFunction W) 1 := by
  have hP := characterOmittedFactors_differentiable χ E M
  have hH := rationalOmittedPolynomialProduct_differentiable W M
  have h := congrArg (analyticOrderAt · 1)
    (characterTwist_eq_of_unramified_coefficients χ I E W hM hcoeff G hG hright)
  rw [analyticOrderAt_mul (hG.analyticAt _) (hP.analyticAt _),
    analyticOrderAt_mul ((I.lFunction_entire W).analyticAt _) (hH.analyticAt _),
    (hP.analyticAt _).analyticOrderAt_eq_zero.mpr (characterOmittedFactors_one_ne_zero χ E M),
    (hH.analyticAt _).analyticOrderAt_eq_zero.mpr
      (rationalOmittedPolynomialProduct_ne_zero_of_hasse finiteFieldHasseBound W M (by norm_num)),
    add_zero, add_zero] at h
  exact h

theorem characterTwist_eq_incomplete {q : ℕ} (χ : DirichletCharacter ℂ q)
    (I : CurveInvariants) (E : RationalCurve) {D : ℤ} (hd : D ≠ 0) (hs : Squarefree D.natAbs)
    {M : ℕ} (hM : M ≠ 0) (h₂ : 2 ∣ M)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime M → rationalPlaceGoodAt E v)
    (hχ : ∀ p : ℕ, p.Prime → p.Coprime M → χ (p : ZMod q) = (jacobiSym D p : ℂ))
    (G : ℂ → ℂ) (hG : Differentiable ℂ G) {B : ℝ}
    (hright : ∀ s : ℂ, B < s.re →
      G s = LSeries (fun n : ℕ => χ (n : ZMod q) * (E.val.LFunction n : ℂ)) s) :
    G * characterOmittedFactors χ E M =
      I.lFunction (twistAt E D) * rationalOmittedPolynomialProduct (twistAt E D) M := by
  apply characterTwist_eq_of_unramified_coefficients χ I E _ hM _ G hG hright
  intro n hn
  by_cases hn₀ : n = 0
  · simp [hn₀]
  have hχn : χ (n : ZMod q) = (jacobiSym D n : ℂ) := by
    have hf : ∀ p ∈ n.primeFactorsList, p ≠ 0 :=
      fun p hp => (Nat.prime_of_mem_primeFactorsList hp).ne_zero
    have hJn : jacobiSym D n = (n.primeFactorsList.map fun p => jacobiSym D p).prod := by
      conv_lhs => rw [← Nat.prod_primeFactorsList hn₀]
      exact jacobiSym.list_prod_right hf
    rw [hJn, Int.cast_list_prod, List.map_map]
    conv_lhs => rw [← Nat.prod_primeFactorsList hn₀]
    rw [Nat.cast_list_prod, map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    exact hχ p (Nat.prime_of_mem_primeFactorsList hp) (hn.coprime_dvd_left (Nat.dvd_of_mem_primeFactorsList hp))
  rw [twistAt_of_ne_zero E hd, rationalLFunction_quadraticTwist_eq_jacobi_mul E hd hs h₂ hn hgood, Int.cast_mul, hχn]

theorem characterTwist_center_order {q : ℕ} (χ : DirichletCharacter ℂ q)
    (I : CurveInvariants) (E : RationalCurve) {D : ℤ} (hd : D ≠ 0) (hs : Squarefree D.natAbs)
    {M : ℕ} (hM : M ≠ 0) (h₂ : 2 ∣ M)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime M → rationalPlaceGoodAt E v)
    (hχ : ∀ p : ℕ, p.Prime → p.Coprime M → χ (p : ZMod q) = (jacobiSym D p : ℂ))
    (G : ℂ → ℂ) (hG : Differentiable ℂ G) {B : ℝ}
    (hright : ∀ s : ℂ, B < s.re →
      G s = LSeries (fun n : ℕ => χ (n : ZMod q) * (E.val.LFunction n : ℂ)) s) :
    analyticOrderAt G 1 = analyticOrderAt (I.lFunction (twistAt E D)) 1 := by
  have h := congrArg (analyticOrderAt · 1) (characterTwist_eq_incomplete χ I E hd hs
    hM h₂ hgood hχ G hG hright)
  have hP := characterOmittedFactors_differentiable χ E M
  have hH := rationalOmittedPolynomialProduct_differentiable (twistAt E D) M
  rw [analyticOrderAt_mul (hG.analyticAt _) (hP.analyticAt _),
    analyticOrderAt_mul ((I.lFunction_entire _).analyticAt _) (hH.analyticAt _),
    (hP.analyticAt _).analyticOrderAt_eq_zero.mpr (characterOmittedFactors_one_ne_zero χ E M),
    (hH.analyticAt _).analyticOrderAt_eq_zero.mpr
      (rationalOmittedPolynomialProduct_ne_zero_of_hasse finiteFieldHasseBound _ M (by norm_num)),
    add_zero, add_zero] at h
  exact h

end
end AbcLFunctions
