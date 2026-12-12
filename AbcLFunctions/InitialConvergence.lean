import AbcLFunctions.InitialSeries
import AbcLFunctions.TwistPrimeExpansion

/-! Normal convergence on the initial tube in Lemma 2.1. -/

namespace AbcLFunctions

open ArithmeticFunction DirichletSide

set_option maxHeartbeats 750000 in
theorem norm_incompleteTwistCoefficients_le_divisorCard {I : CurveInvariants}
    (P : DirichletInputs I) (E : RationalCurve) {d : ℤ}
    (hd : TwistAdmissible (I.conductor E) d)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v) (n : ℕ) :
    ‖incompleteTwistCoefficients I E d n‖ ≤ n.divisors.card := by
  by_cases hn : n = 0
  · subst n
    simp
  let a := incompleteTwistCoefficients I E d
  have hlocal (p k : ℕ) (hp : p.Prime) : ‖a (p ^ k)‖ ≤ (k : ℝ) + 1 := by
    by_cases hcop : p.Coprime (2 * I.conductor E)
    · obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
      rw [← primeExpansion_coeff hp,
        primeExpansion_incompleteTwistCoefficients P E hd.1 hd.2.1 v hcop (hgood v hcop),
        BivariateEulerMatch.coeff_columnXFactor]
      obtain ⟨hα, hβ⟩ := P.satake_norm E (rationalPlacePrime v) hp hcop
      have hγ : ‖(jacobiSym d (rationalPlacePrime v) : ℂ)‖ ≤ 1 := by
        rcases jacobiSym.trichotomy d (rationalPlacePrime v) with h | h | h <;>
          rw [h] <;> norm_num
      calc
        _ ≤ ∑ ij ∈ Finset.antidiagonal k,
            ‖((jacobiSym d (rationalPlacePrime v) : ℂ) * P.alpha E (rationalPlacePrime v)) ^ ij.1 *
              ((jacobiSym d (rationalPlacePrime v) : ℂ) * P.beta E (rationalPlacePrime v)) ^ ij.2‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _ ∈ Finset.antidiagonal k, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro ij _
          simp only [norm_mul, norm_pow, hα, hβ, mul_one]
          exact (mul_le_of_le_one_left (by positivity)
            (pow_le_one₀ (norm_nonneg _) hγ)).trans (pow_le_one₀ (norm_nonneg _) hγ)
        _ = _ := by simp
    · by_cases hk : k = 0
      · subst k
        change ‖incompleteTwistCoefficients I E d 1‖ ≤ _
        simp [(incompleteTwistCoefficients_isMultiplicative I E d).map_one]
      · have hpow : ¬ (p ^ k).Coprime (2 * I.conductor E) :=
          fun h => hcop ((Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hk) p _).mp h)
        dsimp only [a, incompleteTwistCoefficients, toArithmeticFunction, coe_mk]
        rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), ite_eq_right hpow, norm_zero]
        positivity
  change ‖a n‖ ≤ _
  rw [IsMultiplicative.multiplicative_factorization _ (incompleteTwistCoefficients_isMultiplicative I E d) hn]
  simp only [Finsupp.prod, Nat.support_factorization, norm_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp =>
        hlocal p _ (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by simp [Nat.card_divisors hn, Nat.cast_prod]

open Filter Set Complex in
open scoped Topology in
/-- The incomplete elliptic twists are uniformly bounded in every closed
half-plane strictly to the right of one. The constant depends only on its
distance from the line of absolute convergence. -/
theorem norm_incompleteL_le_of_one_lt {I : CurveInvariants} (P : DirichletInputs I)
    {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : RationalCurve),
      (∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
        rationalPlaceGoodAt E v) → ∀ (s : ℂ), σ ≤ s.re →
      ∀ d, TwistAdmissible (I.conductor E) d → ‖P.incompleteL E d s‖ ≤ C := by
  let δ := (σ - 1) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A, hA, hdiv⟩ := cardDivisors_le_rpow hδ
  let u : ℕ → ℝ := fun n => A * (n : ℝ) ^ (δ - σ)
  have hu : Summable u := (Real.summable_nat_rpow.mpr (by dsimp [δ]; linarith : δ - σ < -1)).mul_left A
  refine ⟨∑' n, u n, tsum_nonneg (fun _ => by dsimp [u]; positivity), ?_⟩
  intro E hgood s hs d hd
  let a := incompleteTwistCoefficients I E d
  have hcoeff (n : ℕ) : ‖a n‖ ≤ A * (n : ℝ)^δ :=
    (norm_incompleteTwistCoefficients_le_divisorCard P E hd hgood n).trans (hdiv n)
  have hconv := LSeries.abscissaOfAbsConv_le_of_le_const_mul_rpow
    (f := fun n => a n) (x := δ) ⟨A, fun n _ => hcoeff n⟩
  let U := {z : ℂ | δ + 1 < z.re}
  have han : AnalyticOnNhd ℂ (LSeries (fun n => a n)) U := by
    intro z hz
    exact LSeries_analyticOnNhd _ _ (hconv.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
  let x : ℝ := max (δ+1) 2 + 1
  have hx : (x : ℂ) ∈ U := by
    change δ+1 < max (δ+1) 2 + 1
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hx₂ : 2 < (x : ℂ).re := (le_max_right _ _).trans_lt (lt_add_one _)
  have near : P.incompleteL E d =ᶠ[𝓝 (x : ℂ)] LSeries (fun n => a n) := by
    have hopen : IsOpen {z : ℂ | (2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (show (x : ℂ) ∈ {z : ℂ | (2 : ℝ) < z.re} from hx₂)] with z hz
    exact (P.incompleteL_eq_series E d z hd hz).trans (incompleteTwistCoefficients_LSeries I E d z).symm
  have heq : EqOn (P.incompleteL E d) (LSeries fun n => a n) U :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun z _ => (P.incompleteL_entire E d hd).analyticAt z) han
      (convex_halfSpace_re_gt (δ+1)).isPreconnected hx near
  rw [heq (show s ∈ U by change δ+1 < s.re; dsimp [δ]; linarith)]
  have hnorm (n : ℕ) : ‖LSeries.term (fun n => a n) s n‖ ≤ u n := by
    apply (LSeries.norm_term_le_of_re_le_re _ (s := (σ : ℂ)) (by simpa using hs) n).trans
    by_cases hn : n = 0
    · subst n
      simp [u]
      positivity
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.ofReal_re]
    exact (div_le_div_of_nonneg_right (hcoeff n) (by positivity)).trans_eq
      (by dsimp [u]; rw [mul_div_assoc, ← Real.rpow_sub hp])
  have habs := Summable.of_nonneg_of_le (fun n => norm_nonneg _) hnorm hu
  exact (norm_tsum_le_tsum_norm habs).trans (habs.tsum_le_tsum hnorm hu)

/-- A bound on the incomplete elliptic twist on the initial tube, uniform in the
curve, the retained good primes, the twist and the imaginary part. -/
theorem norm_incompleteL_le_initial {I : CurveInvariants} (P : DirichletInputs I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : RationalCurve)
      (_hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
        rationalPlaceGoodAt E v) (s : ℂ), 2 < s.re →
      ∀ d, TwistAdmissible (I.conductor E) d → ‖P.incompleteL E d s‖ ≤ C := by
  obtain ⟨C, hC, hbound⟩ := norm_incompleteL_le_of_one_lt P (σ := 2) (by norm_num)
  exact ⟨C, hC, fun E hgood s hs d hd => hbound E hgood s hs.le d hd⟩

/-- The actual double series is normally convergent on the same initial tube
`Re s > 2, Re w > 2` used in the paper. -/
theorem initialSeries_normalConvergence_two {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v) :
    ∃ B : ℤ × ℕ → ℝ, Summable B ∧ ∀ i (s w : ℂ),
      2 < s.re → 2 ≤ w.re → ‖P.term E s w i‖ ≤ B i := by
  obtain ⟨C, hC, hL⟩ := norm_incompleteL_le_initial P
  obtain ⟨B, hB, hdom⟩ := initialSeries_normalConvergence_of_two_le P E
    (U := {s : ℂ | 2 < s.re}) (ρ := 0) (σ := 2) hC
    (fun _ hs => (by norm_num : (1 / 2 : ℝ) ≤ 2).trans hs.le)
    (fun s hs d hd => by simpa using hL E hgood s hs d hd) le_rfl (by norm_num)
  exact ⟨B, hB, fun i s w hs hw => hdom i s hs w hw⟩

theorem initialSeries_differentiableOn_two {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ => (∑' i, P.term E z.1 z.2 i) / 2)
      ({s : ℂ | 2 < s.re} ×ˢ {s : ℂ | 2 < s.re}) := by
  obtain ⟨u, hu, hmaj⟩ := initialSeries_normalConvergence_two P E hgood
  have hopen : IsOpen {s : ℂ | 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := differentiableOn_tsum_of_uniform_majorant hu (hopen.prod hopen)
    (term_differentiable_joint P E) (fun i z hz => hmaj i z.1 z.2 hz.1 hz.2.le)
  simpa only [div_eq_mul_inv] using hd.mul_const ((2 : ℂ)⁻¹)

end AbcLFunctions
