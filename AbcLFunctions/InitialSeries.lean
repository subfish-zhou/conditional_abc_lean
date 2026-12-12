import AbcLFunctions.DivisorMajorant
import AbcLFunctions.LocalWeights
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic

open scoped BigOperators
open PowerSeries

namespace AbcLFunctions

private theorem norm_coeff_mul_bound {f g : PowerSeries ℂ} {A B : ℝ} {n : ℕ}
    (hA : 0 ≤ A)
    (hf : ∀ k ≤ n, ‖coeff k f‖ ≤ A) (hg : ∀ k ≤ n, ‖coeff k g‖ ≤ B) :
    ‖coeff n (f * g)‖ ≤ ((n : ℝ) + 1) * A * B := by
  rw [coeff_mul]
  calc
    _ ≤ ∑ x ∈ Finset.antidiagonal n, ‖coeff x.1 f * coeff x.2 g‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ Finset.antidiagonal n, A * B := by
      refine Finset.sum_le_sum fun ij hij => ?_
      have h := Finset.mem_antidiagonal.mp hij
      rw [norm_mul]
      exact mul_le_mul (hf ij.1 (by omega)) (hg ij.2 (by omega)) (norm_nonneg _) hA
    _ = _ := by simp [nsmul_eq_mul, Nat.cast_succ, mul_assoc]

theorem localCorrectionSeries_norm_coeff_le {p : ℕ} (hp : 1 ≤ p)
    {α β γ u : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1)
    (hγ : ‖γ‖ ≤ 1) (hu : ‖u‖ ≤ 1) (j : ℕ) :
    ‖coeff j (localCorrectionSeries p α β γ u)‖ ≤ 8 * ((j : ℝ) + 1) ^ (5 : ℕ) := by
  let q : ℂ := (Real.sqrt p : ℂ)
  let L : ℂ → PowerSeries ℂ := fun z => C z * X
  let G : ℂ → PowerSeries ℂ := fun z => PowerSeries.mk (fun n => z ^ n)
  let B : ℝ := (j : ℝ) + 1
  have hB : 1 ≤ B := by dsimp [B]; linarith [Nat.cast_nonneg (α := ℝ) j]
  let bounded (f : PowerSeries ℂ) (A : ℝ) := ∀ k ≤ j, ‖coeff k f‖ ≤ A
  have hmul {f g : PowerSeries ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
      (hf : bounded f a) (hg : bounded g b) :
      bounded (f * g) (B * a * b) := by
    intro k hk
    calc
      _ ≤ ((k : ℝ) + 1) * a * b :=
        norm_coeff_mul_bound ha (fun n hn => hf n (hn.trans hk))
          (fun n hn => hg n (hn.trans hk))
      _ ≤ _ := by unfold B; gcongr
  have hsub {f g : PowerSeries ℂ} {a b : ℝ} (hf : bounded f a) (hg : bounded g b) :
      bounded (f - g) (a + b) := by
    intro k hk
    rw [map_sub]
    exact (norm_sub_le _ _).trans (add_le_add (hf k hk) (hg k hk))
  have hone : bounded (1 : PowerSeries ℂ) 1 := by
    intro k _
    rw [coeff_one]
    split <;> norm_num
  have hL (z : ℂ) : bounded (L z) ‖z‖ := by
    intro k _
    dsimp only [L]
    rw [coeff_C_mul, coeff_X]
    split <;> simp
  have honeL (z : ℂ) (hz : ‖z‖ ≤ 1) : bounded (1 + L z) 2 := by
    intro k hk
    rw [map_add]
    exact (norm_add_le _ _).trans (by linarith [hone k hk, hL z k hk])
  have hG (z : ℂ) (hz : ‖z‖ ≤ 1) : bounded (G z) 1 := by
    intro k _
    dsimp only [G]
    rw [coeff_mk, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) hz
  have hq : 1 ≤ ‖q‖ := by
    dsimp only [q]
    rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    conv_lhs => rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hp)
  have hgu : ‖γ * u / q‖ ≤ 1 := by
    rw [norm_div, norm_mul, div_le_iff₀ (zero_lt_one.trans_le hq), one_mul]
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul hγ hu (norm_nonneg _) zero_le_one
      _ ≤ _ := by simpa using hq
  have hu2 : ‖u ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have htrace : ‖α + β‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hlast : ‖γ * (α + β) * u / q * (1 + u ^ 2)‖ ≤ 4 := by
    have he : γ * (α + β) * u / q * (1 + u ^ 2) =
        (γ * u / q) * (α + β) * (1 + u ^ 2) := by ring
    have hsum : ‖1 + u ^ 2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    rw [he, norm_mul, norm_mul]
    calc
      _ ≤ (1 : ℝ) * 2 * 2 := by gcongr
      _ = _ := by norm_num
  have hN : bounded ((1 + L (u ^ 2)) * (1 + L ((γ * u / q) ^ 2)) -
      L (γ * (α + β) * u / q * (1 + u ^ 2))) (B * 2 * 2 + 4) :=
    hsub (hmul (by norm_num) (by norm_num) (honeL _ hu2)
      (honeL _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hgu)))
      (fun k hk => (hL _ k hk).trans hlast)
  have hD1 : ‖α ^ 2 * u ^ 2‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hα)
      (pow_le_one₀ (norm_nonneg _) hu) (by positivity) (zero_le_one : (0 : ℝ) ≤ 1)).trans_eq
      (by norm_num)
  have hD2 : ‖β ^ 2 * u ^ 2‖ ≤ 1 := by
    rw [norm_mul, norm_pow, norm_pow]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) hβ)
      (pow_le_one₀ (norm_nonneg _) hu) (by positivity) (zero_le_one : (0 : ℝ) ≤ 1)).trans_eq
      (by norm_num)
  have hD3 : ‖u ^ 4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hu
  have hD : bounded (G 1 * G (α ^ 2 * u ^ 2) * G (β ^ 2 * u ^ 2) * G (u ^ 4))
      (B * (B * (B * 1 * 1) * 1) * 1) :=
    hmul (by positivity) (by norm_num)
      (hmul (by positivity) (by norm_num)
        (hmul (by norm_num) (by norm_num) (hG _ (by simp)) (hG _ hD1)) (hG _ hD2)) (hG _ hD3)
  have hprod := hmul (by positivity) (by positivity) hN hD j le_rfl
  have hLoc : LocalFactors.correctionSeries q α β γ u =
      localCorrectionSeries p α β γ u := LocalFactors.correctionSeries_eq_invOfUnit p α β γ u
  rw [← hLoc]
  have hident : LocalFactors.correctionSeries q α β γ u =
      (((1 + L (u ^ 2)) * (1 + L ((γ * u / q) ^ 2)) -
        L (γ * (α + β) * u / q * (1 + u ^ 2))) *
        (G 1 * G (α ^ 2 * u ^ 2) * G (β ^ 2 * u ^ 2) * G (u ^ 4))) := rfl
  change ‖coeff j (LocalFactors.correctionSeries q α β γ u)‖ ≤ 8 * B ^ (5 : ℕ)
  rw [hident]
  refine hprod.trans ?_
  have hB4 : B ^ (4 : ℕ) ≤ B ^ (5 : ℕ) :=
    pow_le_pow_right₀ hB (by decide)
  nlinarith

/-- A polynomial coefficient majorant throughout the closed half-plane
`1 / 2 ≤ Re s`, from the explicit geometric factors. -/
theorem correction_norm_le_divisorCard_pow_of_oneHalf_le {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (s : ℂ) (hs : 1 / 2 ≤ s.re) {i : ℤ × ℕ}
    (hi : SeriesIndex (I.conductor E) i) :
    ‖P.correction E i.1 i.2 s‖ ≤ (i.2.divisors.card : ℝ) ^ (8 : ℕ) := by
  let m := i.2
  have hm : m ≠ 0 := Nat.ne_of_gt hi.2.1
  have hloc (p : ℕ) (hp : p ∈ m.primeFactors) :
      ‖coeff (m.factorization p)
          (localCorrectionSeries p (P.alpha E p) (P.beta E p) (jacobiSym i.1 p)
            ((p : ℂ) ^ (1 / 2 - s)))‖ ≤ ((m.factorization p : ℝ) + 1) ^ (8 : ℕ) := by
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hdiv := Nat.dvd_of_mem_primeFactors hp
    have hcop := hi.2.2.coprime_dvd_left hdiv
    have ⟨ha, hb⟩ := P.satake_norm E p hprime hcop
    have hγ : ‖(jacobiSym i.1 p : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy i.1 p with h | h | h <;> rw [h] <;> norm_num
    have hp₁ : (1 : ℝ) ≤ p := by exact_mod_cast hprime.one_lt.le
    have hpR : (0 : ℝ) < p := zero_lt_one.trans_le hp₁
    have hu : ‖(p : ℂ) ^ (1 / 2 - s)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpR,
        Complex.sub_re, ← Real.rpow_zero (p : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num; linarith)
    have hj : 1 ≤ m.factorization p := hprime.factorization_pos_of_dvd hm hdiv
    have htwo : (2 : ℝ) ≤ (m.factorization p : ℝ) + 1 := by
      have : (1 : ℝ) ≤ m.factorization p := by exact_mod_cast hj
      linarith
    calc
      _ ≤ 8 * ((m.factorization p : ℝ) + 1) ^ (5 : ℕ) :=
        localCorrectionSeries_norm_coeff_le hprime.one_lt.le ha.le hb.le hγ hu _
      _ ≤ ((m.factorization p : ℝ) + 1) ^ (3 : ℕ) *
          ((m.factorization p : ℝ) + 1) ^ (5 : ℕ) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num) ▸
          pow_le_pow_left₀ (by norm_num) htwo 3
      _ = _ := by ring
  unfold DirichletInputs.correction
  rw [norm_prod]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, ((m.factorization p : ℝ) + 1) ^ (8 : ℕ) :=
      Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) hloc
    _ = (m.divisors.card : ℝ) ^ (8 : ℕ) := by
      rw [Nat.card_divisors hm, Nat.cast_prod, Finset.prod_pow]
      simp

theorem correction_norm_le_of_oneHalf_le {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (s : ℂ) (hs : 1 / 2 ≤ s.re) {i : ℤ × ℕ}
    (hi : SeriesIndex (I.conductor E) i) :
    ‖P.correction E i.1 i.2 s‖ ≤ (i.2 : ℝ) ^ (8 : ℕ) := by
  refine (correction_norm_le_divisorCard_pow_of_oneHalf_le P E s hs hi).trans ?_
  apply pow_le_pow_left₀ (by positivity) _ _
  exact_mod_cast Nat.card_divisors_le_self i.2

private def CoeffDifferentiable (f : ℂ → PowerSeries ℂ) : Prop :=
  ∀ j : ℕ, Differentiable ℂ (fun z => coeff j (f z))

private theorem CoeffDifferentiable.add {f g : ℂ → PowerSeries ℂ}
    (hf : CoeffDifferentiable f) (hg : CoeffDifferentiable g) :
    CoeffDifferentiable (fun z => f z + g z) := by
  intro j
  simp_rw [map_add]
  exact (hf j).add (hg j)

private theorem CoeffDifferentiable.sub {f g : ℂ → PowerSeries ℂ}
    (hf : CoeffDifferentiable f) (hg : CoeffDifferentiable g) :
    CoeffDifferentiable (fun z => f z - g z) := by
  intro j
  simp_rw [map_sub]
  exact (hf j).sub (hg j)

private theorem CoeffDifferentiable.mul {f g : ℂ → PowerSeries ℂ}
    (hf : CoeffDifferentiable f) (hg : CoeffDifferentiable g) :
    CoeffDifferentiable (fun z => f z * g z) := by
  intro j
  simp_rw [coeff_mul]
  exact Differentiable.fun_sum (fun i _ => (hf i.1).mul (hg i.2))

/-- Each local coefficient, polynomial in the holomorphic parameter, is holomorphic. -/
theorem localCorrection_coeff_differentiable (p : ℕ) (α β γ : ℂ) {u : ℂ → ℂ}
    (hu : Differentiable ℂ u) (j : ℕ) :
    Differentiable ℂ (fun z => coeff j (localCorrectionSeries p α β γ (u z))) := by
  let q : ℂ := (Real.sqrt p : ℂ)
  let L : ℂ → PowerSeries ℂ := fun b => C b * X
  let G : ℂ → PowerSeries ℂ := fun b => PowerSeries.mk (fun n => b ^ n)
  have hOne : CoeffDifferentiable (fun _ => (1 : PowerSeries ℂ)) := fun _ =>
    differentiable_const _
  have hLine {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
      CoeffDifferentiable (fun z => L (f z)) := by
    intro k
    dsimp only [L]
    simp_rw [coeff_C_mul]
    exact hf.mul_const _
  have hGeo {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
      CoeffDifferentiable (fun z => G (f z)) := by
    intro k
    dsimp only [G]
    simp_rw [coeff_mk]
    exact hf.pow k
  have hgu : Differentiable ℂ (fun z => γ * u z / q) := by fun_prop
  have htrace : Differentiable ℂ (fun z => γ * (α + β) * u z / q * (1 + (u z) ^ 2)) := by
    fun_prop
  have hα : Differentiable ℂ (fun z => α ^ 2 * (u z) ^ 2) := by fun_prop
  have hβ : Differentiable ℂ (fun z => β ^ 2 * (u z) ^ 2) := by fun_prop
  have hNum := ((hOne.add (hLine (hu.pow 2))).mul (hOne.add (hLine (hgu.pow 2)))).sub
    (hLine htrace)
  have hDen := (((hGeo (differentiable_const (1 : ℂ))).mul (hGeo hα)).mul (hGeo hβ)).mul
    (hGeo (hu.pow 4))
  have hLoc (z : ℂ) : LocalFactors.correctionSeries q α β γ (u z) =
      localCorrectionSeries p α β γ (u z) := LocalFactors.correctionSeries_eq_invOfUnit p α β γ _
  simp_rw [← hLoc]
  exact (hNum.mul hDen) j

/-- Holomorphy of the finite correction product in the `s` variable. -/
theorem correction_differentiable {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) (m : ℕ) :
    Differentiable ℂ (P.correction E d m) := by
  unfold DirichletInputs.correction
  refine Differentiable.fun_finsetProd fun p hp =>
    localCorrection_coeff_differentiable p _ _ _ ?_ _
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  simp_rw [Complex.cpow_def_of_ne_zero hp0]
  fun_prop

/-- For fixed `w`, each summand of (1.2) is entire in `s`. -/
theorem term_differentiable_first {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (w : ℂ) (i : ℤ × ℕ) :
    Differentiable ℂ (fun s => P.term E s w i) := by
  by_cases hi : SeriesIndex (I.conductor E) i
  · simp only [DirichletInputs.term, ite_eq_left hi]
    exact ((P.incompleteL_entire E i.1 hi.1).mul (correction_differentiable P E i.1 i.2)).div_const _
  · simp [DirichletInputs.term, hi]

/-- An axis-aligned product domain to the right of `Re s = 1/2`, with a uniform
polynomial bound for incomplete twists, admits a summable majorant for (1.2). -/
theorem initialSeries_normalConvergence_of_two_le {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {U : Set ℂ} {ρ C σ : ℝ} (hC : 0 ≤ C)
    (hhalf : ∀ s ∈ U, (1 / 2 : ℝ) ≤ s.re)
    (hconvexity : ∀ s ∈ U, ∀ d, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (hσ : 2 ≤ σ) (hρ : ρ + 1 < σ) :
    ∃ u : ℤ × ℕ → ℝ, Summable u ∧ ∀ i s, s ∈ U → ∀ w : ℂ, σ ≤ w.re →
      ‖P.term E s w i‖ ≤ u i := by
  classical
  obtain ⟨A, hA, hAdiv⟩ := cardDivisors_le_rpow (δ := 1 / 4) (by norm_num)
  let B : ℝ := A ^ (8 : ℕ)
  let b : ℤ → ℝ := fun d => C * B * (d.natAbs : ℝ) ^ (ρ - σ)
  let c : ℕ → ℝ := fun m => 1 / (m : ℝ) ^ (2 : ℕ)
  have hcast (d : ℤ) : (d.natAbs : ℝ) = |(d : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb : Summable b := by
    have h := (Real.summable_abs_int_rpow (b := σ - ρ) (by linarith)).mul_left (C * B)
    simpa only [b, hcast, neg_sub] using h
  have hc : Summable c := Real.summable_one_div_nat_pow.mpr (by decide)
  refine ⟨fun i => b i.1 * c i.2,
    hb.mul_of_nonneg hc (fun d => by dsimp [b, B]; positivity)
      (fun m => by dsimp [c]; positivity), ?_⟩
  intro i s hs w hw
  by_cases hi : SeriesIndex (I.conductor E) i
  · let d : ℝ := i.1.natAbs
    let m : ℝ := i.2
    have hd₁ : 1 ≤ d := by
      change (1 : ℝ) ≤ (i.1.natAbs : ℝ)
      exact_mod_cast (show 1 ≤ i.1.natAbs from Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1))
    have hd : 0 < d := zero_lt_one.trans_le hd₁
    have hm₁ : 1 ≤ m := by
      change (1 : ℝ) ≤ (i.2 : ℝ)
      exact_mod_cast (show 1 ≤ i.2 from hi.2.1)
    have hm : 0 < m := zero_lt_one.trans_le hm₁
    have hM : m ^ (2 : ℕ) * m ^ (2 : ℕ) ≤ (m ^ (2 : ℕ)) ^ w.re := by
      calc
        _ = (m ^ (2 : ℕ)) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
          ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg (m - 1)]) (hσ.trans hw)
    have hd_pow : d ^ σ ≤ d ^ w.re := Real.rpow_le_rpow_of_exponent_le hd₁ hw
    have hP : ‖P.correction E i.1 i.2 s‖ ≤ B * m ^ (2 : ℕ) := by
      calc
        _ ≤ (i.2.divisors.card : ℝ) ^ (8 : ℕ) :=
          correction_norm_le_divisorCard_pow_of_oneHalf_le P E s (hhalf s hs) hi
        _ ≤ (A * m ^ (1 / 4 : ℝ)) ^ (8 : ℕ) :=
          pow_le_pow_left₀ (by positivity) (hAdiv i.2) _
        _ = _ := by
          rw [mul_pow, ← Real.rpow_mul_natCast hm.le]
          norm_num [B, Real.rpow_two]
    unfold DirichletInputs.term
    rw [ite_eq_left hi, norm_div, norm_mul]
    have hbase : ((i.1.natAbs * i.2 ^ (2 : ℕ) : ℕ) : ℂ) =
        ((d * m ^ (2 : ℕ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Real.mul_rpow hd.le (by positivity)]
    calc
      _ ≤ (C * d ^ ρ * (B * m ^ (2 : ℕ))) / (d ^ w.re * (m ^ (2 : ℕ)) ^ w.re) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul (hconvexity s hs _ hi.1) hP (norm_nonneg _) (by positivity))
          (by positivity)
      _ ≤ (C * d ^ ρ * (B * m ^ (2 : ℕ))) / (d ^ σ * (m ^ (2 : ℕ) * m ^ (2 : ℕ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hd_pow hM (by positivity) (by positivity))
      _ = _ := by
        change _ = (C * B * d ^ (ρ - σ)) * (1 / m ^ (2 : ℕ))
        rw [Real.rpow_sub hd]
        field_simp [ne_of_gt hm, ne_of_gt (Real.rpow_pos_of_pos hd σ)]
  · simp only [DirichletInputs.term, ite_eq_right hi, norm_zero]
    dsimp [b, c, B]
    positivity

theorem initialSeries_normalConvergence {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {U : Set ℂ} {ρ C σ : ℝ} (hC : 0 ≤ C)
    (hhalf : ∀ s ∈ U, (1 / 2 : ℝ) ≤ s.re)
    (hconvexity : ∀ s ∈ U, ∀ d, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (hσ : 5 ≤ σ) (hρ : ρ + 1 < σ) :
    ∃ u : ℤ × ℕ → ℝ, Summable u ∧ ∀ i s, s ∈ U → ∀ w : ℂ, σ ≤ w.re →
      ‖P.term E s w i‖ ≤ u i :=
  initialSeries_normalConvergence_of_two_le P E hC hhalf hconvexity
    ((by norm_num : (2 : ℝ) ≤ 5).trans hσ) hρ

/-- The far-right central expansion follows from the initial two-variable
expansion and uniform polynomial growth of the incomplete twists on compact
sets. The identity theorem is applied in `s`, with continuity at the boundary
point `s = 1/2` justified by the summable majorant. -/
theorem central_far_right_of_uniform_twist_bounds {I : CurveInvariants}
    (D : DoubleDirichlet I) (E : RationalCurve)
    (hcompact : ∀ A : ℝ, 0 < A → ∃ C ρ : ℝ, 0 ≤ C ∧
      ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → ‖s‖ ≤ A → ∀ d, TwistAdmissible (I.conductor E) d →
        ‖D.inputs.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ ρ) :
    ∃ B : ℝ, ∀ w : ℂ, B < w.re →
      D.Z E (1 / 2) w = (∑' i, D.inputs.term E (1 / 2) w i) / 2 := by
  obtain ⟨B₀, hright⟩ := D.eq_series E
  let c : ℝ := max B₀ 1 + 1
  let r : ℝ := c - 1 / 2
  let V : Set ℂ := Metric.ball (c : ℂ) r
  let K : Set ℂ := Metric.closedBall (c : ℂ) r
  have hc₁ : 1 < c := by dsimp [c]; linarith [le_max_right B₀ (1 : ℝ)]
  have hcB : B₀ < c := by dsimp [c]; linarith [le_max_left B₀ (1 : ℝ)]
  have hr : 0 < r := by dsimp [r]; linarith
  have hVK : V ⊆ K := Metric.ball_subset_closedBall
  have hKV : K ⊆ closure V := by dsimp only [K, V]; rw [closure_ball _ hr.ne']
  have hhalf (s : ℂ) (hs : s ∈ K) : (1 / 2 : ℝ) ≤ s.re := by
    have hdist : ‖s - (c : ℂ)‖ ≤ r := by
      simpa only [K, Metric.mem_closedBall, dist_eq_norm] using hs
    have h := (Complex.abs_re_le_norm (s - (c : ℂ))).trans hdist
    rw [Complex.sub_re, Complex.ofReal_re] at h
    have h' := (abs_le.mp h).1
    dsimp [r] at h'
    linarith
  have hnorm (s : ℂ) (hs : s ∈ K) : ‖s‖ ≤ c + r := by
    have hdist : ‖s - (c : ℂ)‖ ≤ r := by
      simpa only [K, Metric.mem_closedBall, dist_eq_norm] using hs
    have hcNorm : ‖(c : ℂ)‖ = c := Complex.norm_of_nonneg (by linarith)
    calc
      ‖s‖ = ‖(s - (c : ℂ)) + (c : ℂ)‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - (c : ℂ)‖ + ‖(c : ℂ)‖ := norm_add_le _ _
      _ ≤ c + r := by rw [hcNorm]; linarith
  obtain ⟨C, ρ, hC, hgrowth⟩ := hcompact (c + r) (by linarith)
  let σ : ℝ := max 5 (ρ + 2)
  have hσ : 5 ≤ σ := le_max_left _ _
  have hρ : ρ + 1 < σ := by
    exact (show ρ + 1 < ρ + 2 by linarith).trans_le (le_max_right _ _)
  obtain ⟨u, hu, hmaj⟩ := initialSeries_normalConvergence D.inputs E hC hhalf
    (fun s hs => hgrowth s (hhalf s hs) (hnorm s hs)) hσ hρ
  refine ⟨max B₀ σ, fun w hw => ?_⟩
  have hwσ : σ ≤ w.re := (le_max_right _ _).trans hw.le
  have hwB : B₀ < w.re := (le_max_left _ _).trans_lt hw
  have hw₁ : 1 < w.re := by linarith
  let Z : ℂ → ℂ := fun s => D.Z E s w
  let S : ℂ → ℂ := fun s => (∑' i, D.inputs.term E s w i) / 2
  have hSV : DifferentiableOn ℂ S V := by
    have h := Complex.differentiableOn_tsum_of_summable_norm hu
      (fun i => (term_differentiable_first D.inputs E w i).differentiableOn)
      Metric.isOpen_ball (fun i s hs => hmaj i s (hVK hs) w hwσ)
    exact h.div_const _
  have hSK : ContinuousOn S K := by
    have h := continuousOn_tsum
      (fun i => (term_differentiable_first D.inputs E w i).continuous.continuousOn)
      hu (fun i s hs => hmaj i s hs w hwσ)
    exact h.div_const _
  have hZK : DifferentiableOn ℂ Z K := by
    obtain ⟨F, hF, hFZ⟩ := D.regularized_entire E
    let P : ℂ → ℂ := fun s => LocalFactors.polarFactor (s,w)
    have hn01 {z : ℂ} (hz : 1 < z.re) : z ≠ 0 ∧ 1 - z ≠ 0 := by
      constructor
      · rintro rfl
        norm_num at hz
      · intro h
        have hh : z = 1 := (sub_eq_zero.mp h).symm
        rw [hh] at hz
        norm_num at hz
    have hp (s : ℂ) (hs : s ∈ K) : P s ≠ 0 := by
      have hv : 1 < (LocalFactors.polarCoordinate (s, w)).re := by
        norm_num [LocalFactors.polarCoordinate, Complex.add_re, Complex.sub_re, Complex.mul_re]
        linarith [hhalf s hs]
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (hn01 hw₁).1 (hn01 hw₁).2) (hn01 hv).1) (hn01 hv).2
    have hFs : Differentiable ℂ (fun s : ℂ => F (s,w)) := hF.comp (by fun_prop)
    have hPs : Differentiable ℂ P := by
      unfold P LocalFactors.polarFactor LocalFactors.polarCoordinate
      fun_prop
    refine (hFs.differentiableOn.div hPs.differentiableOn hp).congr (fun s hs => ?_)
    symm
    apply (div_eq_iff (hp s hs)).2
    exact (hFZ (s,w) (hp s hs)).trans (mul_comm _ _)
  have hcenter : (c : ℂ) ∈ V := Metric.mem_ball_self hr
  have hset : {s : ℂ | B₀ < s.re} ∈ nhds (c : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change B₀ < (c : ℂ).re
      simpa only [Complex.ofReal_re] using hcB)
  have hnear : Z =ᶠ[nhds (c : ℂ)] S := by
    filter_upwards [hset] with s hs
    exact (hright s w hs hwB).2
  have hV : Set.EqOn Z S V :=
    ((hZK.mono hVK).analyticOnNhd Metric.isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hSV.analyticOnNhd Metric.isOpen_ball) (convex_ball _ _).isPreconnected hcenter hnear
  have hK : Set.EqOn Z S K := hV.of_subset_closure hZK.continuousOn hSK hVK hKV
  apply hK
  change (1 / 2 : ℂ) ∈ Metric.closedBall (c : ℂ) r
  rw [Metric.mem_closedBall, dist_eq_norm]
  have he : (1 / 2 : ℂ) - (c : ℂ) = ((1 / 2 - c : ℝ) : ℂ) := by push_cast; norm_num
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  dsimp [r]
  linarith

/-- Joint holomorphy for a normally convergent series on an open set of a complex
normed space. Schwarz's derivative estimate bounds the Fréchet derivative terms
on a smaller ball, allowing the derivative-series theorem to be applied. -/
theorem differentiableOn_tsum_of_uniform_majorant
    {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    {f : ι → X → ℂ} {u : ι → ℝ} {U : Set X} (hu : Summable u)
    (hU : IsOpen U) (hf : ∀ i, Differentiable ℂ (f i))
    (hmaj : ∀ i x, x ∈ U → ‖f i x‖ ≤ u i) :
    DifferentiableOn ℂ (fun x => ∑' i, f i x) U := by
  intro x hx
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hU x hx
  let r : ℝ := ε / 3
  let V := Metric.ball x r
  have hr : 0 < r := by dsimp [r]; positivity
  have hxV : x ∈ V := Metric.mem_ball_self hr
  have hsmall (z : X) (hz : z ∈ V) : Metric.ball z r ⊆ U := by
    intro y hy
    apply hsub
    rw [Metric.mem_ball]
    have hy' := Metric.mem_ball.mp hy
    have hz' := Metric.mem_ball.mp hz
    have htriangle := dist_triangle y z x
    dsimp [r] at hy' hz'
    linarith
  have hderiv (i : ι) (z : X) (hz : z ∈ V) : ‖fderiv ℂ (f i) z‖ ≤ 2 * u i / r := by
    have hmaps : Set.MapsTo (f i) (Metric.ball z r) (Metric.closedBall (f i z) (2 * u i)) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hyU : y ∈ U := hsmall z hz hy
      have hzU : z ∈ U := hsmall z hz (Metric.mem_ball_self hr)
      calc
        _ ≤ ‖f i y‖ + ‖f i z‖ := norm_sub_le _ _
        _ ≤ u i + u i := add_le_add (hmaj i y hyU) (hmaj i z hzU)
        _ = _ := by ring
    exact Complex.norm_fderiv_le_div_of_mapsTo_ball (hf i).differentiableOn hmaps hr
  have hsum : Summable fun i => 2 * u i / r := (hu.mul_left 2).div_const r
  have hxsum : Summable fun i => f i x := hu.of_norm_bounded (fun i => hmaj i x hx)
  have hd := hasFDerivAt_tsum_of_isPreconnected hsum Metric.isOpen_ball
    (convex_ball x r).isPreconnected (fun n y _ => (hf n y).hasFDerivAt) hderiv hxV hxsum hxV
  exact hd.differentiableAt.differentiableWithinAt

/-- The summands of (1.2) are jointly holomorphic in `(s,w)`. -/
theorem term_differentiable_joint {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (i : ℤ × ℕ) :
    Differentiable ℂ (fun z : ℂ × ℂ => P.term E z.1 z.2 i) := by
  by_cases hi : SeriesIndex (I.conductor E) i
  · have hbase : ((i.1.natAbs * i.2 ^ (2 : ℕ) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast mul_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1)
        (pow_ne_zero _ (Nat.ne_of_gt hi.2.1))
    have hf : Differentiable ℂ (fun z : ℂ × ℂ => P.incompleteL E i.1 z.1) :=
      (P.incompleteL_entire E i.1 hi.1).comp (by fun_prop)
    have hg : Differentiable ℂ (fun z : ℂ × ℂ => P.correction E i.1 i.2 z.1) :=
      (correction_differentiable P E i.1 i.2).comp (by fun_prop)
    simp only [DirichletInputs.term, ite_eq_left hi]
    simp_rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hbase]
    fun_prop
  · simp [DirichletInputs.term, hi]

/-- The initial two-variable series is jointly holomorphic on any open
product domain covered by the uniform incomplete-twist growth estimate. -/
theorem initialSeries_differentiableOn_joint {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {U : Set ℂ} {ρ C σ : ℝ} (hU : IsOpen U) (hC : 0 ≤ C)
    (hhalf : ∀ s ∈ U, (1 / 2 : ℝ) ≤ s.re)
    (hconvexity : ∀ s ∈ U, ∀ d, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (hσ : 5 ≤ σ) (hρ : ρ + 1 < σ) :
    DifferentiableOn ℂ (fun z : ℂ × ℂ => (∑' i, P.term E z.1 z.2 i) / 2)
      (U ×ˢ {w : ℂ | σ < w.re}) := by
  obtain ⟨u, hu, hmaj⟩ := initialSeries_normalConvergence P E hC hhalf hconvexity hσ hρ
  have hright : IsOpen {w : ℂ | σ < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hd := differentiableOn_tsum_of_uniform_majorant hu (hU.prod hright)
    (term_differentiable_joint P E)
    (fun i z hz => hmaj i z.1 hz.1 z.2 (le_of_lt hz.2))
  simpa only [div_eq_mul_inv] using hd.mul_const ((2 : ℂ)⁻¹)

end AbcLFunctions
