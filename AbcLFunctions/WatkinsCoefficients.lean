import AbcLFunctions.ActualDirichletResidue

/-! Local positivity of the coefficients of the Rankin–Selberg product used by Watkins. -/

open PowerSeries

namespace AbcLFunctions

noncomputable section

private def rootSeries (a : ℂ) : PowerSeries ℂ := PowerSeries.mk fun n => a ^ n

private def evenSeries : PowerSeries ℂ := PowerSeries.mk fun n => if 2 ∣ n then 1 else 0

private theorem rootSeries_mul (a : ℂ) : rootSeries a * (1 - C a * X) = 1 := by
  have hg : rescale a (PowerSeries.mk (1 : ℕ → ℂ)) = rootSeries a := by
    ext n
    simp [rootSeries, coeff_rescale]
  have h := congrArg (rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℂ)
  simpa only [hg, map_mul, map_sub, map_one, rescale_X] using h

private theorem one_add_X_mul_evenSeries : (1 + X) * evenSeries = rootSeries 1 := by
  rw [add_mul, one_mul]
  ext n
  cases n with
  | zero => simp [evenSeries, rootSeries]
  | succ n =>
    simp only [map_add, coeff_succ_X_mul, evenSeries, rootSeries, coeff_mk, one_pow]
    by_cases h : 2 ∣ n
    · have hn : ¬ 2 ∣ n + 1 := by omega
      simp [h, hn]
    · have hn : 2 ∣ n + 1 := by omega
      simp [h, hn]

/-- The formal factor of `ζ(s) L(s, Sym² E)` for the list of normalized
inverse roots of the corresponding symmetric-square Euler polynomial. -/
def zetaSymmetricSquareLocalSeries (roots : List ℂ) : PowerSeries ℂ :=
  rootSeries 1 * (roots.map rootSeries).prod

set_option maxHeartbeats 500000 in
/-- At an unramified prime, the Rankin–Selberg factor is the generating
series of the Hecke squares multiplied by `1/(1-X²)`. -/
theorem zetaSymmetricSquareLocalSeries_good (α β : ℂ) (hαβ : α * β = 1) :
    zetaSymmetricSquareLocalSeries [1, α ^ 2, β ^ 2] =
      evenSeries * PowerSeries.mk (fun n => satakeCoefficient α β n ^ 2) := by
  let P := heckeSquareDenominator (α + β)
  let Q := rootSeries 1 * rootSeries (α ^ 2) * rootSeries (β ^ 2)
  have hPQ : Q * P = 1 := by
    calc
      Q * P = (rootSeries 1 * (1 - C (1 : ℂ) * X)) *
          (rootSeries (α ^ 2) * (1 - C (α ^ 2) * X)) *
          (rootSeries (β ^ 2) * (1 - C (β ^ 2) * X)) := by
        dsimp only [P, Q]
        rw [heckeSquareDenominator_factor α β hαβ, map_one, one_mul]
        ring
      _ = 1 := by simp only [rootSeries_mul, one_mul]
  have hS : P * PowerSeries.mk (fun n => satakeCoefficient α β n ^ 2) = (1 + X : PowerSeries ℂ) := by
    have hf : lastCorrection (satakeCoefficient α β) 0 = (fun n => satakeCoefficient α β n ^ 2) := by
      funext n
      simp only [lastCorrection, zero_mul, sub_zero]
    have h := lastCorrection_powerSeries (satakeCoefficient α β) (α + β) 0
      (satakeCoefficient_zero α β) (by simp [satakeCoefficient_succ]) (satakeCoefficient_hecke_recurrence α β hαβ)
    rw [hf, show (0 : ℂ) ^ 2 = 0 by norm_num, show (2 : ℂ) * 0 * (α + β) = 0 by simp,
      map_zero, zero_mul, add_zero, mul_one, sub_zero, pow_one] at h
    exact h
  calc
    _ = Q * rootSeries 1 := by simp [zetaSymmetricSquareLocalSeries, Q]; ring
    _ = Q * ((1 + X) * evenSeries) := by rw [one_add_X_mul_evenSeries]
    _ = evenSeries * ((Q * P) * PowerSeries.mk (fun n => satakeCoefficient α β n ^ 2)) := by
      rw [← hS]
      ring
    _ = _ := by rw [hPQ, one_mul]

/-- The good-prime coefficient is the sum of the squared Hecke coefficients
of the same parity up to the indicated exponent. In particular it is nonnegative. -/
theorem zetaSymmetricSquareLocalSeries_good_coeff (α β : ℂ) (hαβ : α * β = 1) (hα : ‖α‖ = 1) (n : ℕ) :
    coeff n (zetaSymmetricSquareLocalSeries [1, α ^ 2, β ^ 2]) =
      ((∑ ij ∈ Finset.antidiagonal n,
        if 2 ∣ ij.1 then (satakeCoefficient α β ij.2).re ^ 2 else 0) : ℝ) := by
  rw [zetaSymmetricSquareLocalSeries_good α β hαβ, coeff_mul, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro ij _
  simp only [evenSeries, coeff_mk]
  by_cases h : 2 ∣ ij.1
  · rw [ite_eq_left h, ite_eq_left h, one_mul, Complex.ofReal_pow, satakeCoefficient_real α β hαβ hα]
  · simp [h]

@[simp] theorem zetaSymmetricSquareLocalSeries_coeff_zero (roots : List ℂ) :
    coeff 0 (zetaSymmetricSquareLocalSeries roots) = 1 := by
  rw [coeff_zero_eq_constantCoeff, zetaSymmetricSquareLocalSeries, map_mul, map_list_prod, List.map_map]
  simp [rootSeries, Function.comp_def, constantCoeff_mk]

/-- The local coefficients of an empty adjoint factor are all one. -/
theorem zetaSymmetricSquareLocalSeries_empty_coeff (n : ℕ) :
    coeff n (zetaSymmetricSquareLocalSeries []) = 1 := by
  simp [zetaSymmetricSquareLocalSeries, rootSeries]

/-- For one real inverse root in the closed unit interval, multiplying by
the zeta factor produces nonnegative geometric partial sums. -/
theorem zetaSymmetricSquareLocalSeries_singleton_coeff (a : ℝ) (ha : |a| ≤ 1) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ coeff n (zetaSymmetricSquareLocalSeries [(a : ℂ)]) = (c : ℂ) := by
  let c : ℝ := ∑ i ∈ Finset.range (n + 1), a ^ i
  refine ⟨c, ?_, ?_⟩
  · have h₁ := (abs_le.mp ha).2
    by_cases h : a = 1
    · simp [c, h]
      positivity
    · have hpos : 0 < 1 - a := sub_pos.2 (lt_of_le_of_ne h₁ h)
      have heq : c * (1 - a) = 1 - a ^ (n + 1) := geom_sum_mul_neg a _
      have hpow : a ^ (n + 1) ≤ 1 := by
        calc
          _ ≤ |a ^ (n + 1)| := le_abs_self _
          _ = |a| ^ (n + 1) := abs_pow _ _
          _ ≤ 1 := pow_le_one₀ (abs_nonneg _) ha
      exact nonneg_of_mul_nonneg_left (heq.symm ▸ sub_nonneg.mpr hpow) hpos
  · simp only [zetaSymmetricSquareLocalSeries, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, coeff_mul, rootSeries, coeff_mk, one_pow, one_mul, c, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ij => ((a : ℂ) ^ ij.2))]
    change (∑ i ∈ Finset.antidiagonal n, (a : ℂ) ^ i.1) = _
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (a : ℂ) ^ i) n

/-- The even coefficients for a single real inverse root are uniformly bounded below. -/
theorem zetaSymmetricSquareLocalSeries_singleton_even (a : ℝ) (ha : |a| ≤ 1) (j : ℕ) :
    1/2 ≤ (coeff (2*j) (zetaSymmetricSquareLocalSeries [(a : ℂ)])).re := by
  let S := ∑ i ∈ Finset.range (2*j+1), a^i
  have hS : coeff (2*j) (zetaSymmetricSquareLocalSeries [(a : ℂ)]) = (S : ℂ) := by
    simp only [zetaSymmetricSquareLocalSeries, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, coeff_mul, rootSeries, coeff_mk, one_pow, one_mul, S, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [← Finset.Nat.sum_antidiagonal_swap (f := fun ij => ((a : ℂ) ^ ij.2))]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i _ => (a : ℂ)^i) _
  rw [hS, Complex.ofReal_re]
  by_cases h : 0 ≤ a
  · have hh := Finset.single_le_sum (f := fun i => a^i) (fun i _ => pow_nonneg h i)
        (Finset.mem_range.mpr (by omega : 0 < 2*j+1))
    exact (by norm_num : (1/2 : ℝ) ≤ a^0).trans hh
  · have heq : S * (1-a) = 1 - a^(2*j+1) := geom_sum_mul_neg _ _
    have hp : a^(2*j+1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge h)
    have hS₀ : 0 ≤ S := nonneg_of_mul_nonneg_left (show 0 ≤ S * (1-a) by linarith) (by linarith)
    have hbound := mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp ha).1] : 1-a ≤ 2) hS₀
    linarith

/-- Assemble global nonnegative coefficients from the nonnegative local factors.
The local comparison supplies the standard unramified roots, or at most one real
unit inverse root in the ramified cases covered here. -/
def zetaSymmetricSquareCoefficient (roots : ℕ → List ℂ) : ArithmeticFunction ℝ :=
  primePowerProduct (fun p j => (coeff j (zetaSymmetricSquareLocalSeries (roots p))).re)

@[simp] theorem zetaSymmetricSquareCoefficient_one (roots : ℕ → List ℂ) :
    zetaSymmetricSquareCoefficient roots 1 = 1 := by
  rw [zetaSymmetricSquareCoefficient, primePowerProduct_apply _ (by decide : (1 : ℕ) ≠ 0)]
  simp

theorem zetaSymmetricSquareCoefficient_multiplicative (roots : ℕ → List ℂ) :
    (zetaSymmetricSquareCoefficient roots).IsMultiplicative :=
  primePowerProduct_multiplicative _

theorem zetaSymmetricSquareCoefficient_prime_pow (roots : ℕ → List ℂ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    zetaSymmetricSquareCoefficient roots (p ^ n) = (coeff n (zetaSymmetricSquareLocalSeries (roots p))).re :=
  primePowerProduct_prime_pow _ (by simp) hp n

theorem zetaSymmetricSquareCoefficient_nonneg (roots : ℕ → List ℂ)
    (h : ∀ p, p.Prime → roots p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ roots p = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ roots p = [1, α ^ 2, β ^ 2]) (n : ℕ) :
    0 ≤ zetaSymmetricSquareCoefficient roots n := by
  by_cases hn : n = 0
  · simp [hn]
  rw [zetaSymmetricSquareCoefficient, primePowerProduct_apply _ hn]
  apply Finset.prod_nonneg
  intro p hp
  rcases h p (Nat.prime_of_mem_primeFactors hp) with he | ⟨a, ha, he⟩ | ⟨α, β, hab, hα, he⟩
  · rw [he, zetaSymmetricSquareLocalSeries_empty_coeff, Complex.one_re]
    norm_num
  · obtain ⟨c, hc, hce⟩ := zetaSymmetricSquareLocalSeries_singleton_coeff a ha (n.factorization p)
    rw [he, hce, Complex.ofReal_re]
    exact hc
  · rw [he, zetaSymmetricSquareLocalSeries_good_coeff α β hab hα, Complex.ofReal_re]
    apply Finset.sum_nonneg
    intro ij _
    split_ifs <;> positivity

/-- A prime power with even exponent provides a conductor-independent positive term. -/
theorem zetaSymmetricSquareCoefficient_even_prime_power (roots : ℕ → List ℂ)
    {p : ℕ} (hp : p.Prime) (j : ℕ)
    (h : roots p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ roots p = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ roots p = [1, α ^ 2, β ^ 2]) :
    1/2 ≤ zetaSymmetricSquareCoefficient roots (p^(2*j)) := by
  rw [zetaSymmetricSquareCoefficient_prime_pow roots hp]
  rcases h with he | ⟨a, ha, he⟩ | ⟨α, β, hαβ, hα, he⟩
  · simp [he, zetaSymmetricSquareLocalSeries_empty_coeff]
    norm_num
  · rw [he]
    exact zetaSymmetricSquareLocalSeries_singleton_even a ha j
  · rw [he, zetaSymmetricSquareLocalSeries_good_coeff α β hαβ hα, Complex.ofReal_re]
    let f (ij : ℕ × ℕ) : ℝ := if 2 ∣ ij.1 then (satakeCoefficient α β ij.2).re ^ 2 else 0
    have hsum := Finset.single_le_sum (f := f) (s := Finset.antidiagonal (2*j))
      (fun ij _ => by dsimp [f]; split <;> positivity)
      (a := (2*j,0)) (by simp)
    have hterm : f (2*j,0) = 1 := by simp [f, satakeCoefficient]
    rw [hterm] at hsum
    exact (by norm_num : (1/2 : ℝ) ≤ 1).trans hsum

private theorem zetaSymmetricSquareLocalSeries_cons (a : ℂ) (roots : List ℂ) :
    zetaSymmetricSquareLocalSeries (a :: roots) = rootSeries a * zetaSymmetricSquareLocalSeries roots := by
  simp [zetaSymmetricSquareLocalSeries, mul_left_comm]

/-- Evaluating the convergent local series gives the zeta factor times the
given product of inverse symmetric-square Euler factors. -/
theorem hasSum_zetaSymmetricSquareLocalSeries (roots : List ℂ) (u : ℂ) (hu : ‖u‖ < 1)
    (hroots : ∀ r ∈ roots, ‖r‖ ≤ 1) :
    (Summable fun j => ‖coeff j (zetaSymmetricSquareLocalSeries roots) * u ^ j‖) ∧
      HasSum (fun j => coeff j (zetaSymmetricSquareLocalSeries roots) * u ^ j)
        ((1 - u)⁻¹ * (roots.map fun r => (1 - r * u)⁻¹).prod) := by
  induction roots with
  | nil =>
      constructor
      · simpa [zetaSymmetricSquareLocalSeries_empty_coeff] using (summable_norm_geometric_of_norm_lt_one hu)
      · simpa [zetaSymmetricSquareLocalSeries_empty_coeff] using (hasSum_geometric_of_norm_lt_one hu)
  | cons a roots ih =>
      have ha : ‖a * u‖ < 1 := by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hroots a (List.mem_cons_self ..))).trans_lt hu
      have sa : Summable fun j => ‖coeff j (rootSeries a) * u ^ j‖ := by
        simpa only [rootSeries, coeff_mk, mul_pow] using (summable_norm_geometric_of_norm_lt_one ha)
      have sva : HasSum (fun j => coeff j (rootSeries a) * u ^ j) ((1 - a * u)⁻¹) := by
        simpa only [rootSeries, coeff_mk, mul_pow] using (hasSum_geometric_of_norm_lt_one ha)
      obtain ⟨hs, hval⟩ := ih (fun r hr => hroots r (List.mem_cons_of_mem a hr))
      simpa only [zetaSymmetricSquareLocalSeries_cons, List.map_cons, List.prod_cons, mul_left_comm] using
        powerSeries_eval_mul sa hs sva hval

/-- The generating function of the squared unramified Hecke coefficients.
It differs from the adjoint Euler factor by the single polynomial `1 + u`. -/
theorem hasSum_satakeCoefficient_sq (α β u : ℂ) (hαβ : α * β = 1)
    (hα : ‖α‖ = 1) (hβ : ‖β‖ = 1) (hu : ‖u‖ < 1) :
    HasSum (fun j : ℕ => satakeCoefficient α β j ^ 2 * u ^ j)
      ((1 + u) * (([1,α^2,β^2] : List ℂ).map fun r => (1-r*u)⁻¹).prod) := by
  let A := zetaSymmetricSquareLocalSeries [1, α^2, β^2]
  have hA := hasSum_zetaSymmetricSquareLocalSeries [1,α^2,β^2] u hu (by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> simp [norm_pow, hα, hβ])
  let P : PowerSeries ℂ := 1-X^2
  have hP (n : ℕ) : coeff n P * u^n = (if n = 0 then 1 else 0) - (if n = 2 then u^2 else 0) := by
    simp only [P, map_sub, coeff_one, coeff_X_pow]
    split_ifs <;> simp_all
  have hPS : HasSum (fun n => coeff n P * u^n) (1-u^2) := by
    simpa only [hP] using (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).sub (hasSum_ite_eq (2 : ℕ) (u^2))
  have hPn : Summable fun n => ‖coeff n P * u^n‖ :=
    summable_of_ne_finset_zero (s := {0,2}) (by intro n hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn; simp [hP, hn.1, hn.2])
  have hInv : P * evenSeries = 1 := by
    calc
      _ = (1 - X) * ((1 + X) * evenSeries) := by dsimp only [P]; ring
      _ = 1 := by rw [one_add_X_mul_evenSeries, mul_comm]; simpa using rootSeries_mul 1
  have hPA : P * A = PowerSeries.mk (fun n => satakeCoefficient α β n ^ 2) := by
    rw [show A = _ from zetaSymmetricSquareLocalSeries_good α β hαβ, ← mul_assoc, hInv, one_mul]
  have h := (powerSeries_eval_mul hPn hA.1 hPS hA.2).2
  change HasSum (fun n => coeff n (P * A) * u^n) _ at h
  rw [hPA] at h
  simp only [coeff_mk] at h
  have hu₁ : 1-u ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hu
    exact lt_irrefl _ hu
  convert h using 1
  rw [show 1-u^2 = (1+u)*(1-u) by ring]
  field_simp
private theorem norm_zetaSymmetricSquareLocalCoeff_le (roots : List ℂ)
    (hroots : ∀ r ∈ roots, ‖r‖ ≤ 1) (n : ℕ) :
    ‖coeff n (zetaSymmetricSquareLocalSeries roots)‖ ≤ ((n : ℝ) + 1) ^ roots.length := by
  induction roots generalizing n with
  | nil => simp [zetaSymmetricSquareLocalSeries_empty_coeff]
  | cons a roots ih =>
      have ha := hroots a (List.mem_cons_self ..)
      rw [zetaSymmetricSquareLocalSeries_cons, coeff_mul]
      refine (norm_sum_le _ _).trans ?_
      have hterm (ij : ℕ × ℕ) (hij : ij ∈ Finset.antidiagonal n) :
          ‖coeff ij.1 (rootSeries a) * coeff ij.2 (zetaSymmetricSquareLocalSeries roots)‖ ≤
            ((n : ℝ) + 1) ^ roots.length := by
        have hij₂ : ij.2 ≤ n := by have := Finset.mem_antidiagonal.mp hij; omega
        rw [norm_mul, rootSeries, coeff_mk, norm_pow]
        calc
          _ ≤ ‖coeff ij.2 (zetaSymmetricSquareLocalSeries roots)‖ :=
            mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ha)
          _ ≤ ((ij.2 : ℝ) + 1) ^ roots.length := ih (fun r hr => hroots r (List.mem_cons_of_mem a hr)) _
          _ ≤ _ := by gcongr
      calc
        _ ≤ ∑ _ij ∈ Finset.antidiagonal n, ((n : ℝ) + 1) ^ roots.length := Finset.sum_le_sum hterm
        _ = _ := by simp [Finset.Nat.card_antidiagonal, pow_succ, mul_comm]

private theorem succ_le_two_pow (j : ℕ) : j + 1 ≤ 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

/-- For root lists of degree at most three, all Rankin–Selberg coefficients
have an elementary polynomial bound, uniform in the root lists. -/
theorem abs_zetaSymmetricSquareCoefficient_le (roots : ℕ → List ℂ)
    (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1) (n : ℕ) :
    |zetaSymmetricSquareCoefficient roots n| ≤ (n : ℝ) ^ (3 : ℕ) := by
  by_cases hn : n = 0
  · simp [hn]
  rw [zetaSymmetricSquareCoefficient, primePowerProduct_apply _ hn, Finset.abs_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ (3 : ℕ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      let j := n.factorization p
      have hj : j + 1 ≤ p ^ j := by
        calc
          _ ≤ 2 ^ j := succ_le_two_pow j
          _ ≤ p ^ j := Nat.pow_le_pow_left hpr.two_le _
      calc
        _ ≤ ‖coeff j (zetaSymmetricSquareLocalSeries (roots p))‖ := Complex.abs_re_le_norm _
        _ ≤ ((j : ℝ) + 1) ^ (roots p).length := norm_zetaSymmetricSquareLocalCoeff_le _ (hroots p hpr) j
        _ ≤ ((j : ℝ) + 1) ^ (3 : ℕ) := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]) (hdeg p hpr)
        _ ≤ _ := by gcongr; exact_mod_cast hj
    _ = _ := by
      rw [Finset.prod_pow]
      have hn' := Nat.prod_primeFactors_pow_factorization hn
      exact congrArg (fun x : ℝ => x ^ (3 : ℕ)) (by exact_mod_cast hn'.symm)

/-- Absolute convergence on a right half-plane for the Watkins coefficients. -/
theorem summable_zetaSymmetricSquareCoefficient (roots : ℕ → List ℂ)
    (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1) {σ : ℝ} (hσ : 5 ≤ σ) :
    Summable fun n : ℕ => |zetaSymmetricSquareCoefficient roots n| * (n : ℝ) ^ (-σ) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  intro n
  by_cases hn : n = 0
  · simp [hn]
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  calc
    _ ≤ (n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (-σ) :=
      mul_le_mul_of_nonneg_right (abs_zetaSymmetricSquareCoefficient_le roots hdeg hroots n) (by positivity)
    _ = (n : ℝ) ^ (3 - σ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hn₀]; congr 1
    _ ≤ (n : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
    _ = 1 / (n : ℝ) ^ (2 : ℕ) := by
      rw [Real.rpow_neg hn₀.le, one_div]
      congr 1
      exact Real.rpow_natCast (n : ℝ) 2

/-- The ramified factor is compared with the actual local representation through
its list of normalized inverse roots. -/
def symmetricSquareEulerFactor (roots : ℕ → List ℂ) (p : ℕ) (s : ℂ) : ℂ :=
  ((roots p).map fun r => (1 - r * (p : ℂ) ^ (-s))⁻¹).prod

/-- In a right half-plane, multiplying the actual symmetric-square Euler product
by zeta gives the ordinary Dirichlet series of the explicitly positive coefficients. -/
theorem zeta_mul_symmetricSquare_eq_series (roots : ℕ → List ℂ)
    (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1)
    (hreal : ∀ p, p.Prime → ∀ j : ℕ, (coeff j (zetaSymmetricSquareLocalSeries (roots p))).im = 0)
    {s v : ℂ} (hs : 5 ≤ s.re)
    (hEuler : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor roots p s) v) :
    riemannZeta s * v = ∑' n : ℕ, (zetaSymmetricSquareCoefficient roots (n + 1) : ℂ) *
      ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  let a := zetaSymmetricSquareCoefficient roots
  let f : ℕ → ℂ := fun n => (a n : ℂ) * (n : ℂ) ^ (-s)
  have h₀ : f 0 = 0 := by simp [f, a]
  have h₁ : f 1 = 1 := by simp [f, a]
  have hmul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := by
    intro m n h
    have hf := (zetaSymmetricSquareCoefficient_multiplicative roots).2 h
    change a (m * n) = a m * a n at hf
    simp only [f, hf, Nat.cast_mul, Complex.ofReal_mul, Complex.natCast_mul_natCast_cpow]
    ring
  have hsum : Summable fun n => ‖f n‖ := by
    apply (summable_zetaSymmetricSquareCoefficient roots hdeg hroots hs).congr
    intro n
    by_cases hn : n = 0
    · simp [hn, h₀]
    · simp only [f, a, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]
  have hp := EulerProduct.eulerProduct_hasProd h₁ hmul hsum h₀
  have he : ∀ p : Nat.Primes, (∑' j : ℕ, f (p ^ j : ℕ)) =
      (1 - (p : ℂ) ^ (-s))⁻¹ * symmetricSquareEulerFactor roots p s := by
    intro p
    let u := (p : ℂ) ^ (-s)
    have hu : ‖u‖ < 1 := by
      rw [show u = (p : ℂ) ^ (-s) from rfl, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
    have hl := (hasSum_zetaSymmetricSquareLocalSeries (roots p) u hu (hroots p p.property)).2.tsum_eq
    change (∑' j : ℕ, f (p ^ j : ℕ)) = (1 - u)⁻¹ * (List.map (fun r => (1 - r * u)⁻¹) (roots p)).prod
    rw [← hl]
    apply tsum_congr
    intro j
    have hpow : (((p : ℕ) ^ j : ℕ) : ℂ) ^ (-s) = u ^ j := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    have hr : (((coeff j (zetaSymmetricSquareLocalSeries (roots p))).re : ℝ) : ℂ) =
        coeff j (zetaSymmetricSquareLocalSeries (roots p)) := Complex.ext rfl (hreal p p.property j).symm
    change ((zetaSymmetricSquareCoefficient roots (p ^ j : ℕ) : ℝ) : ℂ) * _ = _
    rw [zetaSymmetricSquareCoefficient_prime_pow roots p.property, hr, hpow]
  simp_rw [he] at hp
  have hζ : 1 < s.re := by linarith
  have hprod := (riemannZeta_eulerProduct_hasProd hζ).mul hEuler
  have heq := hprod.unique hp
  change riemannZeta s * v = _
  rw [heq, hsum.of_norm.tsum_eq_zero_add, h₀, zero_add]

end

end AbcLFunctions
