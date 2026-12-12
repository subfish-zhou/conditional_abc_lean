import AbcLFunctions.HasseSatakeVerified
import AbcLFunctions.InitialConvergence

/-! The full coefficient bound used before the quadratic large sieve in §4.2. -/
namespace AbcLFunctions
open PowerSeries DirichletSide
noncomputable section

private theorem local_factorization (E : RationalCurve) (v : RationalEulerPlace) :
    ∃ a b : ℂ, ‖a‖ ≤ Real.sqrt (rationalPlacePrime v) ∧ ‖b‖ ≤ Real.sqrt (rationalPlacePrime v) ∧
      PowerSeries.map (Int.castRingHom ℂ) (rationalPlacePolynomial E v : PowerSeries ℤ) =
        (1 - C a * X) * (1 - C b * X) := by
  let p := rationalPlacePrime v
  have hp : 0 < (p : ℝ) := by exact_mod_cast (rationalPlacePrime_prime v).pos
  have hq : 1 ≤ Real.sqrt p := (Real.one_le_sqrt).mpr (by exact_mod_cast (rationalPlacePrime_prime v).one_le)
  by_cases hg : rationalPlaceGoodAt E v
  · obtain ⟨α, β, hmul, hα, hβ, htrace, _⟩ := satake_pair_of_hasse hp
      (rationalLFunction_prime_sq_le E (rationalPlacePrime_prime v))
    let q : ℂ := (Real.sqrt p : ℝ)
    have hn : ‖q‖ = Real.sqrt p := Complex.norm_of_nonneg (Real.sqrt_nonneg _)
    refine ⟨q*α, q*β, by rw [norm_mul, hn, hα, mul_one], by rw [norm_mul, hn, hβ, mul_one], ?_⟩
    have hpoly : rationalPlacePolynomial E v =
        1 - Polynomial.C (E.val.LFunction p) * Polynomial.X +
          Polynomial.C (p : ℤ) * Polynomial.X ^ 2 := by
      dsimp [p]
      rw [rationalLFunction_prime_of_goodReduction E v hg]
      unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
      unfold rationalPlaceGoodAt at hg
      rw [ite_eq_left hg, rationalPlace_residue_card]
    have hsum : q*α + q*β = (E.val.LFunction p : ℂ) := by
      rw [← mul_add]; simpa using htrace
    have hprod : (q*α)*(q*β) = (p : ℂ) := by
      rw [show (q*α)*(q*β) = q^2*(α*β) by ring, hmul, mul_one]
      simp [q, ← Complex.ofReal_pow, Real.sq_sqrt]
    rw [hpoly]
    push_cast
    simp only [map_sub, map_mul, map_one, map_add, map_pow, PowerSeries.map_C, PowerSeries.map_X,
      Int.coe_castRingHom, Int.cast_natCast]
    rw [← hsum, ← hprod]
    simp only [map_add, map_mul]
    ring
  · unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
    unfold rationalPlaceGoodAt at hg
    rw [ite_eq_right hg]
    split_ifs
    · exact ⟨1,0,by simpa using hq,by simp,by simp⟩
    · exact ⟨-1,0,by simpa using hq,by simp,by simp⟩
    · exact ⟨0,0,by simp,by simp,by simp⟩

private theorem prime_power_bound (E : RationalCurve) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ‖(E.val.LFunction (p^k) : ℂ)‖ ≤ ((k : ℝ)+1) * (Real.sqrt p)^k := by
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
  obtain ⟨a,b,ha,hb,hab⟩ := local_factorization E v
  let P := (rationalPlacePolynomial E v : PowerSeries ℤ)
  let φ := PowerSeries.map (Int.castRingHom ℂ)
  have h0 : P.constantCoeff = 1 := (Polynomial.constantCoeff_coe _).trans
    (rationalPlacePolynomial_coeff_zero E v)
  have hi : φ (PowerSeries.invOfUnit P 1) = BivariateEulerMatch.columnXFactor a b := by
    have hL : φ P * φ (PowerSeries.invOfUnit P 1) = 1 := by
      rw [← map_mul, PowerSeries.mul_invOfUnit _ _ h0, map_one]
    have hR : φ P * BivariateEulerMatch.columnXFactor a b = 1 := by
      rw [show φ P = _ from hab, columnXFactor_mul_polynomial]
    calc
      _ = φ (PowerSeries.invOfUnit P 1) * (φ P * BivariateEulerMatch.columnXFactor a b) := by rw [hR,mul_one]
      _ = (φ P * φ (PowerSeries.invOfUnit P 1)) * BivariateEulerMatch.columnXFactor a b := by ac_rfl
      _ = _ := by rw [hL,one_mul]
  have h := congrArg (coeff k) hi
  rw [BivariateEulerMatch.coeff_columnXFactor] at h
  rw [rationalLFunction_primePower]
  change ‖((coeff k (PowerSeries.invOfUnit P 1) : ℤ) : ℂ)‖ ≤ _
  dsimp only [φ] at h
  rw [PowerSeries.coeff_map, Int.coe_castRingHom] at h
  dsimp only at h
  rw [h]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.antidiagonal k, (Real.sqrt (rationalPlacePrime v))^k := by
      apply Finset.sum_le_sum
      intro ij hij
      rw [norm_mul,norm_pow,norm_pow,← Finset.mem_antidiagonal.mp hij, pow_add]
      gcongr
    _ = _ := by simp

/-- The Ramanujan divisor estimate for all integral Hasse–Weil coefficients,
including the Euler factors over 2 and all primes dividing the conductor. -/
theorem norm_rationalLFunction_le_divisors_sqrt (E : RationalCurve) (n : ℕ) :
    ‖(E.val.LFunction n : ℂ)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ (rationalLFunction_isMultiplicative E) hn]
  simp only [Finsupp.prod,Nat.support_factorization,Int.cast_prod,norm_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ)+1) * (Real.sqrt p)^(n.factorization p) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => prime_power_bound E (Nat.prime_of_mem_primeFactors hp) _)
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      congr 1
      · simp [Nat.card_divisors hn, Nat.cast_prod]
      · have hh : (∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p)) = (n : ℝ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
        rw [← hh,Real.sqrt_prod _ (fun _ _ => by positivity)]
        apply Finset.prod_congr rfl
        intro p _
        rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_natCast,
          ← Real.rpow_mul (Nat.cast_nonneg _),← Real.rpow_natCast (p:ℝ),
          ← Real.rpow_mul (Nat.cast_nonneg _),mul_comm]

/-- Coefficients of the full Hasse–Weil series in unitary normalization. -/
def rationalUnitaryCoeff (E : RationalCurve) (n : ℕ) : ℂ :=
  (E.val.LFunction n : ℂ) / (Real.sqrt n : ℝ)

theorem norm_rationalUnitaryCoeff_le_divisors (E : RationalCurve) (n : ℕ) :
    ‖rationalUnitaryCoeff E n‖ ≤ n.divisors.card := by
  by_cases hn : n = 0
  · simp [hn, rationalUnitaryCoeff]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hn)
  rw [rationalUnitaryCoeff, norm_div, Complex.norm_of_nonneg hs.le, div_le_iff₀ hs]
  exact norm_rationalLFunction_le_divisors_sqrt E n

/-- The coefficient square sum in §4.2, uniformly in the curve and the fixed
factor b. The odd squarefree indices in the quadratic sieve are a special case. -/
theorem rationalUnitaryCoeff_sieve_square_sum {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (b : ℕ) (x : ℝ) (s : Finset ℕ),
      1 ≤ b → 1 ≤ x → (∀ r ∈ s, 0 < r ∧ ((b * r : ℕ) : ℝ) ≤ x) →
      ∑ r ∈ s, ‖rationalUnitaryCoeff E (b*r) / (Real.sqrt r : ℝ)‖^2 ≤ C * x^ε := by
  obtain ⟨A, hA, hdiv⟩ := cardDivisors_le_rpow (δ := ε/4) (by positivity)
  let f (r : ℕ) : ℝ := (r : ℝ)^(-1-ε/2)
  have hsum : Summable f := Real.summable_nat_rpow.mpr (by linarith)
  have hf (r : ℕ) : 0 ≤ f r := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hZ : 0 ≤ ∑' r, f r := tsum_nonneg hf
  refine ⟨A^2 * (1 + ∑' r, f r), by positivity, ?_⟩
  intro E b x s hb hx hidx
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hterm (r : ℕ) (hr : r ∈ s) :
      ‖rationalUnitaryCoeff E (b*r) / (Real.sqrt r : ℝ)‖^2 ≤ (A^2 * x^ε) * f r := by
    obtain ⟨hrpos,hbr⟩ := hidx r hr
    have hrp : 0 < (r : ℝ) := by exact_mod_cast hrpos
    have hrx : (r : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.le_mul_of_pos_left r hb) hbr
    have hcoef := (norm_rationalUnitaryCoeff_le_divisors E (b*r)).trans (hdiv _)
    have hcoef' : ‖rationalUnitaryCoeff E (b*r)‖ ≤ A * x^(ε/4) :=
      hcoef.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hbr (by positivity)) hA.le)
    have hmajor : (r : ℝ)^(ε/2) ≤ x^(ε/2) := Real.rpow_le_rpow hrp.le hrx (by positivity)
    have hid : (r : ℝ)^(ε/2) * f r = (r : ℝ)⁻¹ := by
      dsimp only [f]
      rw [← Real.rpow_add hrp, show ε/2 + (-1-ε/2) = -1 by ring, Real.rpow_neg_one]
    calc
      _ = ‖rationalUnitaryCoeff E (b*r)‖^2 / (r : ℝ) := by
        rw [norm_div, Complex.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hrp.le]
      _ ≤ (A*x^(ε/4))^2 / (r : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcoef' _) hrp.le
      _ = A^2 * x^(ε/2) * ((r : ℝ)^(ε/2) * f r) := by
        rw [hid, mul_pow, ← Real.rpow_mul_natCast hxpos.le, div_eq_mul_inv]
        rw [show ε / 4 * (↑(2 : ℕ) : ℝ) = ε / 2 by push_cast; ring]
      _ ≤ A^2 * x^(ε/2) * (x^(ε/2) * f r) := by gcongr
      _ = _ := by
        rw [show A^2 * x^(ε/2) * (x^(ε/2) * f r) =
            A^2 * (x^(ε/2) * x^(ε/2)) * f r by ring,
          ← Real.rpow_add hxpos, show ε/2 + ε/2 = ε by ring]
  calc
    _ ≤ ∑ r ∈ s, (A^2 * x^ε) * f r := Finset.sum_le_sum hterm
    _ = (A^2 * x^ε) * ∑ r ∈ s, f r := by rw [Finset.mul_sum]
    _ ≤ (A^2 * x^ε) * (∑' r, f r) :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum s fun r _ => hf r) (by positivity)
    _ ≤ _ := by nlinarith [show 0 ≤ A^2 * x^ε by positivity]

end
end AbcLFunctions
