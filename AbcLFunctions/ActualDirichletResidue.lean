import AbcLFunctions.DirichletRowGrowth
import AbcLFunctions.Projection
import AbcLFunctions.ResidueAssembly

/-! The residue of the actual expansion (2.10) and its symmetric-square coefficients. -/

open Classical Filter Set
open scoped BigOperators Topology

namespace AbcLFunctions.DirichletSide

noncomputable section

/-- The Euler coefficient of the unramified symmetric-square factor at a prime power. -/
def symmetricSquarePrimePower (α β : ℂ) (k : ℕ) : ℂ :=
  PowerSeries.coeff k ((PowerSeries.mk fun j => (1 : ℂ) ^ j) *
    (PowerSeries.mk fun j => (α ^ 2) ^ j) * (PowerSeries.mk fun j => (β ^ 2) ^ j))

/-- The n-th coefficient of the symmetric-square Euler product away from the omitted primes.
The restriction to indices coprime to the omitted primes is made in the outer series. -/
def symmetricSquareCoefficient (α β : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ p ∈ n.primeFactors, symmetricSquarePrimePower (α p) (β p) (n.factorization p)

private theorem uCoeff_invPrime (p α β : ℂ) (hp : p ≠ 0) (hαβ : α * β = 1) (k : ℕ) :
    LocalFactors.uCoeff p α β p⁻¹ (2 * k) = symmetricSquarePrimePower α β k := by
  simp only [LocalFactors.uCoeff, ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [uEvenSeries_specialize_invPrime _ _ _ hp hαβ]
  rfl

theorem regularizedIncompleteL_one_of_primitive {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (S : Finset ℕ) :
    regularizedIncompleteL χ S 1 =
      if q = 1 then ∏ p ∈ S, (1 - (p : ℂ)⁻¹) else 0 := by
  have he : χ = 1 ↔ q = 1 := by
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one, hχ]
  by_cases hq : q = 1
  · subst q
    rw [ite_eq_left rfl, regularizedIncompleteL, ite_eq_left (he.mpr rfl)]
    simp [DirichletCharacter.LFunctionTrivChar₁, omittedEuler, he.mpr rfl, Complex.cpow_neg_one]
  · have hc : χ ≠ 1 := fun h => hq (he.mp h)
    simp [regularizedIncompleteL, hq, hc]

theorem squarefreePart_sq (n : ℕ) : squarefreePart (n ^ 2) = 1 := by
  unfold squarefreePart
  simp [Nat.factorization_pow, Finsupp.smul_apply]

set_option maxHeartbeats 500000 in
theorem wCorrection_one_of_square {m : ℕ} [NeZero m] (α β : ℕ → ℂ) {n : ℕ}
    (hn : n ≠ 0) (hnm : n.Coprime m) (hαβ : ∀ p ∈ n.primeFactors, α p * β p = 1) :
    wCorrection α β (1 : DirichletCharacter ℂ m) (n ^ 2) 1 = symmetricSquareCoefficient α β n := by
  have hps : (n ^ 2).primeFactors = n.primeFactors := Nat.primeFactors_pow n (by decide)
  rw [wCorrection, hps, symmetricSquareCoefficient]
  apply Finset.prod_congr rfl
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hcop := hnm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)
  have hfac : (n ^ 2).factorization p = 2 * n.factorization p := by
    simp [Nat.factorization_pow, Finsupp.smul_apply]
  have hsign : sectorSign (1 : DirichletCharacter ℂ m) (n ^ 2) p = 1 := by
    rw [sectorSign_of_even_factorization _ (pow_ne_zero 2 hn) hprime (by rw [hfac]; exact even_two_mul _),
      squarefreePart_sq, jacobiSym.one_right, Int.cast_one, mul_one]
    apply MulChar.one_apply
    rwa [ZMod.isUnit_iff_coprime]
  rw [hsign, one_mul, Complex.cpow_neg_one, hfac]
  exact uCoeff_invPrime _ _ _ (Nat.cast_ne_zero.mpr hprime.ne_zero) (hαβ p hp) _

/-- The coefficient cut in (2.10). -/
def residueRowCoefficient {m : ℕ} (ξ : DirichletCharacter ℂ m) (n : ℕ) : ℂ :=
  if n.Coprime m then ξ (n : ZMod m) else 0

/-- The primitive twist conductor at an index of (2.10). -/
private instance residueRowLevelNeZero {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (n : ℕ) : NeZero (ψ.conductor * squarefreePart n) :=
  ⟨Nat.mul_ne_zero ψ.conductor_ne_zero (squarefree_squarefreePart n).ne_zero⟩

/-- Only the principal `ψ` and square indices contribute to the residue. This
statement evaluates the actual pole-cleared summand, including its local coefficients. -/
theorem regularizedWRow_one {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ ξ : DirichletCharacter ℂ m) (hξ : ξ.IsQuadratic) (S : Finset ℕ) {n : ℕ}
    (χ : DirichletCharacter ℂ (ψ.conductor * squarefreePart n))
    (hχ : n ≠ 0 → n.Coprime m → χ.IsPrimitive)
    (hαβ : ∀ p ∈ n.primeFactors, α p * β p = 1) (s : ℂ) :
    regularizedWRow α β ψ χ S (residueRowCoefficient ξ n) n s 1 =
      if ψ = 1 ∧ squarefreePart n = 1 ∧ n ≠ 0 ∧ n.Coprime m then
        (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) * symmetricSquareCoefficient α β (squarePart n) *
          (n : ℂ) ^ (-s) else 0 := by
  by_cases hn : n = 0
  · simp [regularizedWRow, hn]
  by_cases hnm : n.Coprime m
  · have he : ψ.conductor * squarefreePart n = 1 ↔ ψ = 1 ∧ squarefreePart n = 1 := by
      rw [ψ.eq_one_iff_conductor_eq_one]
      constructor
      · intro h
        exact ⟨Nat.dvd_one.mp ⟨_, h.symm⟩, Nat.dvd_one.mp ⟨ψ.conductor, by simpa [mul_comm] using h.symm⟩⟩
      · rintro ⟨h₁, h₂⟩
        simp [h₁, h₂]
    rw [regularizedWRow, ite_eq_right hn, residueRowCoefficient, ite_eq_left hnm,
      regularizedIncompleteL_one_of_primitive χ (hχ hn hnm)]
    by_cases h : ψ = 1 ∧ squarefreePart n = 1
    · rw [ite_eq_left (he.mpr h), ite_eq_left ⟨h.1, h.2, hn, hnm⟩]
      obtain ⟨hψ, hsq⟩ := h
      have hnsq : squarePart n ^ 2 = n := by
        simpa only [hsq, one_mul] using squarefreePart_mul_squarePart n hn
      have hsm : (squarePart n).Coprime m :=
        hnm.coprime_dvd_left ⟨squarePart n, by simpa only [pow_two] using hnsq.symm⟩
      have hsupport : (squarePart n).primeFactors = n.primeFactors := by
        rw [← Nat.primeFactors_pow (squarePart n) (k := 2) (by decide), hnsq]
      have hη : ξ (n : ZMod m) = 1 := by
        rw [← hnsq, Nat.cast_pow, map_pow, ← ZMod.coe_unitOfCoprime _ hsm,
          ← MulChar.pow_apply_coe, hξ.sq_eq_one, MulChar.one_apply_coe]
      rw [hη, one_mul, hψ,
        ← wCorrection_one_of_square α β (squarePart_ne_zero n) hsm (by simpa only [hsupport] using hαβ), hnsq]
    · have hnot : ¬ (ψ = 1 ∧ squarefreePart n = 1 ∧ n ≠ 0 ∧ n.Coprime m) :=
        fun hh => h ⟨hh.1, hh.2.1⟩
      rw [ite_eq_right (fun hq => h (he.mp hq)), ite_eq_right hnot]
      simp
  · simp [regularizedWRow, hn, residueRowCoefficient, hnm]

/-- The symmetric-square series in (3.9), with the Euler factors at `m` omitted.
The argument of the ordinary symmetric-square L-function is `2 * s`. -/
def symmetricSquareAxisSummand (α β : ℕ → ℂ) (m : ℕ) (s : ℂ) (j : ℕ) : ℂ :=
  if j ≠ 0 ∧ j.Coprime m then
    symmetricSquareCoefficient α β j * (j : ℂ) ^ (-(2 * s)) else 0

def symmetricSquareAxisSeries (α β : ℕ → ℂ) (m : ℕ) (s : ℂ) : ℂ :=
  ∑' j, symmetricSquareAxisSummand α β m s j

private theorem symmetricSquareCoefficient_mul (α β : ℕ → ℂ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0) (hcop : j.Coprime k) :
    symmetricSquareCoefficient α β (j * k) =
      symmetricSquareCoefficient α β j * symmetricSquareCoefficient α β k := by
  simp only [symmetricSquareCoefficient, ← Nat.prod_factorization_eq_prod_primeFactors]
  rw [Nat.factorization_mul_of_coprime hcop]
  have hd : Disjoint j.factorization.support k.factorization.support := by
    simpa using (Nat.disjoint_primeFactors hj hk).2 hcop
  exact Finsupp.prod_add_index_of_disjoint hd (fun p e => symmetricSquarePrimePower (α p) (β p) e)

private theorem symmetricSquarePrimePower_zero (α β : ℂ) : symmetricSquarePrimePower α β 0 = 1 := by
  simp [symmetricSquarePrimePower, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_mk]

private theorem symmetricSquareCoefficient_prime_pow (α β : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    symmetricSquareCoefficient α β (p ^ k) = symmetricSquarePrimePower (α p) (β p) k := by
  cases k with
  | zero => simp [symmetricSquareCoefficient, symmetricSquarePrimePower_zero]
  | succ k => simp [symmetricSquareCoefficient, Nat.primeFactors_prime_pow k.succ_ne_zero hp,
      hp.factorization_pow]

/-- An absolute convergence region for the incomplete symmetric-square series,
obtained from the correction polynomial majorant at `w = 1`. -/
theorem summable_norm_symmetricSquareAxisSummand {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (hSatake : ∀ p, p.Prime → p.Coprime m → α p * β p = 1 ∧ ‖α p‖ = 1 ∧ ‖β p‖ = 1)
    {s : ℂ} (hs : 16 ≤ s.re) : Summable fun j => ‖symmetricSquareAxisSummand α β m s j‖ := by
  have hF := Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hF
  intro j
  by_cases hj : j ≠ 0 ∧ j.Coprime m
  · have hj₁ : 1 ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj.1
    have hj_pos : 0 < (j : ℝ) := by positivity
    have hdata (p : ℕ) (hp : p ∈ j.primeFactors) :=
      hSatake p (Nat.prime_of_mem_primeFactors hp) (hj.2.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
    have hpows : (j ^ 2).primeFactors = j.primeFactors := Nat.primeFactors_pow j (by decide)
    have hα (p : ℕ) (hp : p ∈ (j ^ 2).primeFactors) := (hdata p (hpows ▸ hp)).2.1.le
    have hβ (p : ℕ) (hp : p ∈ (j ^ 2).primeFactors) := (hdata p (hpows ▸ hp)).2.2.le
    have hbound := norm_wCorrection_le α β (1 : DirichletCharacter ℂ m) (A := 0) (by norm_num)
      (pow_ne_zero 2 hj.1) hα hβ (w := 1) (by norm_num)
    rw [wCorrection_one_of_square α β hj.1 hj.2 (fun p hp => (hdata p hp).1)] at hbound
    have hbound' : ‖symmetricSquareCoefficient α β j‖ ≤ (j : ℝ) ^ (30 : ℝ) := by
      convert hbound using 1
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hj_pos.le]
      norm_num
    rw [symmetricSquareAxisSummand, ite_eq_left hj, norm_mul,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hj.1)]
    have hre : (-(2 * s)).re = -(2 * s.re) := by simp [Complex.mul_re]
    rw [hre]
    calc
      _ ≤ (j : ℝ) ^ (30 : ℝ) * (j : ℝ) ^ (-(2 * s.re)) :=
        mul_le_mul_of_nonneg_right hbound' (by positivity)
      _ = (j : ℝ) ^ (30 - 2 * s.re) := by rw [← Real.rpow_add hj_pos]; ring_nf
      _ ≤ (j : ℝ) ^ (-(2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hj₁ (by linarith)
      _ = 1 / (j : ℝ) ^ (2 : ℕ) := by
        rw [Real.rpow_neg hj_pos.le, one_div]
        congr 1
        exact Real.rpow_natCast (j : ℝ) 2
  · simp only [symmetricSquareAxisSummand, ite_eq_right hj, norm_zero]
    positivity

/-- In its domain of absolute convergence the actual axis series is the
incomplete symmetric-square Euler product of (3.9). -/
theorem symmetricSquareAxisSeries_eq_eulerProduct (α β : ℕ → ℂ) (m : ℕ) {s : ℂ} (hs : 0 < s.re)
    (hSatake : ∀ p, p.Prime → p.Coprime m → α p * β p = 1 ∧ ‖α p‖ = 1 ∧ ‖β p‖ = 1)
    (hsum : Summable fun j => ‖symmetricSquareAxisSummand α β m s j‖) :
    symmetricSquareAxisSeries α β m s = ∏' p : Nat.Primes,
      if (p : ℕ).Coprime m then
        (symmetricSquareDenominator (α p) (β p) ((p : ℂ) ^ (-(2 * s))))⁻¹ else 1 := by
  classical
  let f := symmetricSquareAxisSummand α β m s
  have hf₁ : f 1 = 1 := by simp [f, symmetricSquareAxisSummand, symmetricSquareCoefficient]
  have hf₀ : f 0 = 0 := by simp [f, symmetricSquareAxisSummand]
  have hmul : ∀ {j k : ℕ}, j.Coprime k → f (j * k) = f j * f k := by
    intro j k hcop
    have he : (j * k ≠ 0 ∧ (j * k).Coprime m) ↔ (j ≠ 0 ∧ j.Coprime m) ∧ (k ≠ 0 ∧ k.Coprime m) := by
      rw [Nat.coprime_mul_iff_left, mul_ne_zero_iff]
      tauto
    simp only [f, symmetricSquareAxisSummand, he]
    by_cases hj : j ≠ 0 ∧ j.Coprime m <;> by_cases hk : k ≠ 0 ∧ k.Coprime m
    · rw [ite_eq_left ⟨hj, hk⟩, ite_eq_left hj, ite_eq_left hk,
        symmetricSquareCoefficient_mul α β hj.1 hk.1 hcop, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
      ring
    all_goals simp [hj, hk]
  rw [symmetricSquareAxisSeries, ← EulerProduct.eulerProduct_tprod hf₁ hmul hsum hf₀]
  apply congrArg (fun g : Nat.Primes → ℂ => ∏' p, g p)
  funext p
  have hp := p.property
  by_cases hpm : (p : ℕ).Coprime m
  · rw [ite_eq_left hpm]
    obtain ⟨hαβ, hα, hβ⟩ := hSatake p hp hpm
    have hz : ‖(p : ℂ) ^ (-(2 * s))‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re, Complex.mul_re]
      apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
      norm_num
      linarith
    have hlocal := hasSum_uCrit_symSquare (p : ℂ) (α p) (β p) _
      (Nat.cast_ne_zero.mpr hp.ne_zero) hαβ hα hβ hz
    rw [← hlocal.tsum_eq]
    apply tsum_congr
    intro k
    have hk : (p ^ k : ℕ) ≠ 0 ∧ (p ^ k : ℕ).Coprime m :=
      ⟨pow_ne_zero k hp.ne_zero, hpm.pow_left k⟩
    have hpow : (((p : ℕ) ^ k : ℕ) : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-(2 * s))) ^ k := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]
    change symmetricSquareAxisSummand α β m s (p ^ k) = _
    rw [symmetricSquareAxisSummand, ite_eq_left hk, symmetricSquareCoefficient_prime_pow α β hp,
      uCoeff_invPrime _ _ _ (Nat.cast_ne_zero.mpr hp.ne_zero) hαβ, hpow]
  · rw [ite_eq_right hpm, tsum_eq_single 0]
    · simpa using hf₁
    · intro k hk
      have hn : ¬ (p ^ k : ℕ).Coprime m :=
        fun h => hpm ((Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hk) _ _).1 h)
      simp [f, symmetricSquareAxisSummand, hn]

private theorem squarePart_sq {j : ℕ} (hj : j ≠ 0) : squarePart (j ^ 2) = j := by
  apply Nat.pow_left_injective (n := 2) (by decide)
  simpa only [squarefreePart_sq, one_mul] using squarefreePart_mul_squarePart (j ^ 2) (pow_ne_zero 2 hj)

private theorem cast_sq_cpow (j : ℕ) (hj : j ≠ 0) (s : ℂ) :
    ((j ^ (2 : ℕ) : ℕ) : ℂ) ^ (-s) = (j : ℂ) ^ (-(2 * s)) := by
  rw [pow_two, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hj)]
  congr 1
  ring

/-- Reindex the principal part by the square root of the surviving outer index. -/
theorem tsum_regularizedWRow_one {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ ξ : DirichletCharacter ℂ m) (hξ : ξ.IsQuadratic) (S : Finset ℕ)
    (χ : ∀ n, DirichletCharacter ℂ (ψ.conductor * squarefreePart n))
    (hχ : ∀ n, n ≠ 0 → n.Coprime m → (χ n).IsPrimitive)
    (hαβ : ∀ p, p.Prime → p.Coprime m → α p * β p = 1) (s : ℂ) :
    (∑' n : ℕ, regularizedWRow α β ψ (χ n) S (residueRowCoefficient ξ n) n s 1) =
      if ψ = 1 then
        (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) * symmetricSquareAxisSeries α β m s else 0 := by
  let f : ℕ → ℂ := fun n => if ψ = 1 ∧ squarefreePart n = 1 ∧ n ≠ 0 ∧ n.Coprime m then
    (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) * symmetricSquareCoefficient α β (squarePart n) *
      (n : ℂ) ^ (-s) else 0
  have hf (n : ℕ) : regularizedWRow α β ψ (χ n) S (residueRowCoefficient ξ n) n s 1 = f n := by
    by_cases hnm : n.Coprime m
    · exact regularizedWRow_one α β ψ ξ hξ S (χ n) (hχ n)
        (fun p hp => hαβ p (Nat.prime_of_mem_primeFactors hp)
          (hnm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))) s
    · by_cases hn : n = 0 <;> simp [regularizedWRow, residueRowCoefficient, f, hn, hnm]
  simp_rw [hf]
  by_cases hψ : ψ = 1
  · have hsupp : Function.support f ⊆ Set.range (fun j : ℕ => j ^ 2) := by
      intro n hn
      have h : ψ = 1 ∧ squarefreePart n = 1 ∧ n ≠ 0 ∧ n.Coprime m := by
        by_contra hh
        exact hn (ite_eq_right hh)
      exact ⟨squarePart n, by simpa only [h.2.1, one_mul] using squarefreePart_mul_squarePart n h.2.2.1⟩
    rw [← (Nat.pow_left_injective (n := 2) (by decide)).tsum_eq hsupp, ite_eq_left hψ,
      symmetricSquareAxisSeries, ← tsum_mul_left]
    apply tsum_congr
    intro j
    by_cases hj : j ≠ 0 ∧ j.Coprime m
    · have hj' : ψ = 1 ∧ squarefreePart (j ^ 2) = 1 ∧ j ^ 2 ≠ 0 ∧ (j ^ 2).Coprime m :=
        ⟨hψ, squarefreePart_sq j, pow_ne_zero 2 hj.1,
        (Nat.coprime_pow_left_iff (by decide : 0 < 2) j m).2 hj.2⟩
      simp only [f]
      rw [ite_eq_left hj', symmetricSquareAxisSummand, ite_eq_left hj,
        squarePart_sq hj.1, cast_sq_cpow j hj.1 s]
      ring
    · simp [f, hψ, squarefreePart_sq, symmetricSquareAxisSummand, hj]
  · simp [f, hψ]

/-- Apply normal convergence at `w = 1` to the actual `(2.10)` expansion. -/
theorem tendsto_wSectorSeries_residue {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ ξ : DirichletCharacter ℂ m) (hξ : ξ.IsQuadratic) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (χ : ∀ n, DirichletCharacter ℂ (ψ.conductor * squarefreePart n))
    (hχ : ∀ n, n ≠ 0 → n.Coprime m → (χ n).IsPrimitive)
    (hαβ : ∀ p, p.Prime → p.Coprime m → α p * β p = 1) (s : ℂ)
    {F : ℕ → ℝ} (hF : Summable F)
    (hdom : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), ∀ n : ℕ,
      ‖regularizedWRow α β ψ (χ n) S (residueRowCoefficient ξ n) n s w‖ ≤ F n) :
    Tendsto (fun w : ℂ => (w - 1) * ∑' n : ℕ, if n = 0 then 0 else
      wSectorTerm α β ψ (χ n) S (residueRowCoefficient ξ n) n s w)
      (𝓝[≠] (1 : ℂ)) (𝓝 (if ψ = 1 then
        (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) * symmetricSquareAxisSeries α β m s else 0)) := by
  have hlim (n : ℕ) := ((regularizedWRow_entire α β ψ (χ n) S hS
    (residueRowCoefficient ξ n) n s).continuous.continuousAt (x := (1 : ℂ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  have h := tendsto_tsum_of_dominated_convergence hF hlim hdom
  rw [tsum_regularizedWRow_one α β ψ ξ hξ S χ hχ hαβ s] at h
  refine h.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ w : ℂ in 𝓝[≠] 1, w ≠ 1)] with w hw
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [regularizedWRow, hn]
  · simpa only [ite_eq_right hn] using
      regularizedWRow_eq α β ψ (χ n) S (residueRowCoefficient ξ n) hn s hw

/-- The growth estimate for (2.10) supplies the domination needed for the
residue automatically when `s` lies sufficiently far to the right. -/
theorem tendsto_wSectorSeries_residue_of_re_ge {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ ξ : DirichletCharacter ℂ m) (hξ : ξ.IsQuadratic) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (χ : ∀ n, DirichletCharacter ℂ (ψ.conductor * squarefreePart n))
    (hχ : ∀ n, n ≠ 0 → n.Coprime m → (χ n).IsPrimitive)
    (hquad : ∀ n, n ≠ 0 → n.Coprime m → (χ n).IsQuadratic)
    (hSatake : ∀ p, p.Prime → p.Coprime m → α p * β p = 1 ∧ ‖α p‖ = 1 ∧ ‖β p‖ = 1)
    {s : ℂ} (hs : 32 ≤ s.re) :
    Tendsto (fun w : ℂ => (w - 1) * ∑' n : ℕ, if n = 0 then 0 else
      wSectorTerm α β ψ (χ n) S (residueRowCoefficient ξ n) n s w)
      (𝓝[≠] (1 : ℂ)) (𝓝 (if ψ = 1 then
        (∏ p ∈ S, (1 - (p : ℂ)⁻¹)) * symmetricSquareAxisSeries α β m s else 0)) := by
  have hc (n : ℕ) : ‖residueRowCoefficient ξ n‖ ≤ 1 := by
    by_cases hn : n.Coprime m
    · simpa only [residueRowCoefficient, ite_eq_left hn] using ξ.norm_le_one (n : ZMod m)
    · simp [residueRowCoefficient, hn]
  have hcn (n : ℕ) (hn : residueRowCoefficient ξ n ≠ 0) : n.Coprime m := by
    by_contra hh
    exact hn (ite_eq_right hh)
  have hdata (n : ℕ) (hn : residueRowCoefficient ξ n ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) :=
    hSatake p (Nat.prime_of_mem_primeFactors hp) ((hcn n hn).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨F, hF, hb⟩ := regularizedWRow_normalConvergence_compactStrip_of_support α β ψ
    (fun n => ψ.conductor * squarefreePart n) (residueRowLevelNeZero ψ) χ S hS (residueRowCoefficient ξ) hc
    (fun n hn h => hχ n hn (hcn n h)) (fun n hn h => hquad n hn (hcn n h))
    (fun n hn p hp => (hdata n hn p hp).2.1.le) (fun n hn p hp => (hdata n hn p hp).2.2.le)
    (Q := ψ.conductor) (A := 2) (T := 2) (by positivity) (by norm_num) (by norm_num)
    (fun n hn => by exact_mod_cast Nat.mul_le_mul_left ψ.conductor (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      (squarefreePart_dvd n hn)))
  have hball : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), ‖w‖ < 2 := by
    have h : {w : ℂ | ‖w‖ < 2} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
    exact nhdsWithin_le_nhds h
  apply tendsto_wSectorSeries_residue α β ψ ξ hξ S hS χ hχ (fun p hp hpm => (hSatake p hp hpm).1) s hF
  filter_upwards [hball] with w hw n
  exact hb n s w (by norm_num; exact hs) hw.le ((Complex.abs_re_le_norm w).trans hw.le)

/-- The factor remaining after removing the `w - 1` pole factor. -/
private def axisFactor (s w : ℂ) : ℂ :=
  -w * LocalFactors.polarCoordinate (s, w) * (1 - LocalFactors.polarCoordinate (s, w))

private theorem polarFactor_eq_axisFactor (s w : ℂ) :
    LocalFactors.polarFactor (s, w) = axisFactor s w * (w - 1) := by
  simp only [axisFactor, LocalFactors.polarFactor]
  ring

private theorem axisFactor_one (s : ℂ) : axisFactor s 1 = -(2 * s) * (1 - 2 * s) := by
  simp only [axisFactor, LocalFactors.polarCoordinate]
  ring

private theorem axisFactor_one_ne {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 / 2) :
    axisFactor s 1 ≠ 0 := by
  rw [axisFactor_one]
  refine mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hs₀)) ?_
  exact sub_ne_zero.mpr fun h => hs₁ (by linear_combination -h / 2)

private theorem axisFactor_analytic (s : ℂ) : Differentiable ℂ (axisFactor s) := by
  unfold axisFactor LocalFactors.polarCoordinate
  fun_prop

private theorem axisFactor_multiplication (Z : ℂ → ℂ → ℂ) (H : ℂ × ℂ → ℂ)
    (hH : ∀ p, LocalFactors.polarFactor p ≠ 0 →
      H p = LocalFactors.polarFactor p * Z p.1 p.2) {s : ℂ}
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 / 2) :
    (fun w => H (s, w)) =ᶠ[𝓝[≠] (1 : ℂ)]
      (fun w => axisFactor s w * ((w - 1) * Z s w)) := by
  have ha : ∀ᶠ w in 𝓝[≠] (1 : ℂ), axisFactor s w ≠ 0 :=
    ((axisFactor_analytic s).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_compl_singleton.mem_nhds (axisFactor_one_ne hs₀ hs₁))
  filter_upwards [ha, (self_mem_nhdsWithin : ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), w ≠ 1)] with w hw hw₁
  rw [hH (s, w) (by rw [polarFactor_eq_axisFactor]; exact mul_ne_zero hw (sub_ne_zero.mpr hw₁)),
    polarFactor_eq_axisFactor, mul_assoc]

/-- Value of an entire regularization along a transverse slice of the divisor `w=1`. -/
theorem regularized_axis_eq_residue {Z : ℂ → ℂ → ℂ} {H : ℂ × ℂ → ℂ} {s a : ℂ}
    (hH : Differentiable ℂ H)
    (hreg : ∀ p, LocalFactors.polarFactor p ≠ 0 → H p = LocalFactors.polarFactor p * Z p.1 p.2)
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 / 2)
    (ha : Tendsto (fun w : ℂ => (w - 1) * Z s w) (𝓝[≠] (1 : ℂ)) (𝓝 a)) :
    H (s,1) = -(2 * s) * (1 - 2 * s) * a := by
  have ht := ((axisFactor_analytic s).continuous.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).mul ha
  have hz := ht.congr' (axisFactor_multiplication Z H hreg hs₀ hs₁).symm
  have hslice : Continuous (fun w : ℂ => H (s,w)) := hH.continuous.comp (by fun_prop)
  simpa only [axisFactor_one] using
    tendsto_nhds_unique (hslice.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hz

/-- A holomorphic representative of the cleared row sum on a disk overlapping the
original series computes the residue of every global continuation on that slice. -/
theorem residue_of_disk_overlap {Z : ℂ → ℂ → ℂ} {H : ℂ × ℂ → ℂ} {G : ℂ → ℂ}
    (hH : Differentiable ℂ H)
    (hreg : ∀ p, LocalFactors.polarFactor p ≠ 0 → H p = LocalFactors.polarFactor p * Z p.1 p.2)
    {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 / 2) {R : ℝ} (hR : 1 < R)
    (hG : DifferentiableOn ℂ G {w : ℂ | ‖w‖ < R})
    {z : ℂ} (hz : ‖z‖ < R)
    (hmatch : ∀ᶠ w : ℂ in 𝓝 z, LocalFactors.polarFactor (s,w) ≠ 0 ∧ G w = (w - 1) * Z s w) :
    Tendsto (fun w : ℂ => (w - 1) * Z s w) (𝓝[≠] (1 : ℂ)) (𝓝 (G 1)) := by
  let U := {w : ℂ | ‖w‖ < R}
  have hU : IsOpen U := isOpen_lt continuous_norm continuous_const
  have hUc : Convex ℝ U := by simpa [U, Metric.ball, dist_zero_right] using convex_ball (0 : ℂ) R
  have h1 : (1 : ℂ) ∈ U := by simpa [U] using hR
  have hleft : Differentiable ℂ (fun w => H (s,w)) := hH.comp (by fun_prop)
  have hright : DifferentiableOn ℂ (fun w => axisFactor s w * G w) U :=
    (axisFactor_analytic s).differentiableOn.mul hG
  have hnear : (fun w => H (s,w)) =ᶠ[𝓝 z] (fun w => axisFactor s w * G w) := by
    filter_upwards [hmatch] with w hw
    rw [hreg _ hw.1, polarFactor_eq_axisFactor, hw.2, mul_assoc]
  have heq := (hleft.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hright.analyticOnNhd hU) hUc.isPreconnected (show z ∈ U from hz) hnear
  have hne : ∀ᶠ w : ℂ in 𝓝[≠] 1, axisFactor s w ≠ 0 :=
    ((axisFactor_analytic s).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_compl_singleton.mem_nhds (axisFactor_one_ne hs₀ hs₁))
  refine (((hG 1 h1).differentiableAt (hU.mem_nhds h1)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [axisFactor_multiplication Z H hreg hs₀ hs₁, hne,
    (nhdsWithin_le_nhds (hU.mem_nhds h1))] with w hw hn hwU
  exact mul_left_cancel₀ hn ((heq hwU).symm.trans hw)

/-- Continue the Dirichlet-axis identity (3.9) from the right half-plane to the
whole common half-plane of holomorphy. In particular the identity holds on both
sides of the transverse polar intersection when `A` is holomorphic there. -/
theorem continue_dirichletAxis_residue {Z : ℂ → ℂ → ℂ} {H : ℂ × ℂ → ℂ} {A : ℂ → ℂ}
    (hH : Differentiable ℂ H)
    (hreg : ∀ p, LocalFactors.polarFactor p ≠ 0 →
      H p = LocalFactors.polarFactor p * Z p.1 p.2)
    {a B : ℝ} (hA : DifferentiableOn ℂ A {s | a < s.re})
    (hright : ∀ s : ℂ, B < s.re →
      Tendsto (fun w : ℂ => (w - 1) * Z s w) (𝓝[≠] (1 : ℂ)) (𝓝 (A s))) :
    ∀ s : ℂ, a < s.re → s ≠ 0 → s ≠ 1 / 2 →
      Tendsto (fun w : ℂ => (w - 1) * Z s w) (𝓝[≠] (1 : ℂ)) (𝓝 (A s)) := by
  let U : Set ℂ := {s | a < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : Convex ℝ U := convex_halfSpace_re_gt a
  have hL : Differentiable ℂ (fun s => H (s, 1)) := hH.comp (by fun_prop)
  have hR : DifferentiableOn ℂ (fun s => axisFactor s 1 * A s) U := by
    refine DifferentiableOn.mul ?_ hA
    have ha : Differentiable ℂ (fun s => axisFactor s 1) := by
      simp only [axisFactor_one]; fun_prop
    exact ha.differentiableOn
  let x : ℝ := max (max a B) 1
  let t : ℂ := (x + 1 : ℝ)
  have ht : x < t.re := by simp [t]
  have htU : t ∈ U := (le_max_left a B |>.trans (le_max_left _ _)).trans_lt ht
  have hnear : (fun s => H (s, 1)) =ᶠ[𝓝 t] (fun s => axisFactor s 1 * A s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht] with s hs
    have hsB : B < s.re := (le_max_right a B |>.trans (le_max_left _ _)).trans_lt hs
    have hsRe : 1 < s.re := (le_max_right (max a B) (1 : ℝ)).trans_lt hs
    have hs₀ : s ≠ 0 := fun h => by norm_num [h] at hsRe
    have hs₁ : s ≠ 1 / 2 := fun h => by norm_num [h, Complex.div_ofNat_re] at hsRe
    have hc : Tendsto (fun w => axisFactor s w) (𝓝[≠] (1 : ℂ)) (𝓝 (axisFactor s 1)) :=
      (axisFactor_analytic s).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := (hc.mul (hright s hsB)).congr' (axisFactor_multiplication Z H hreg hs₀ hs₁).symm
    have hHs : Continuous (fun w => H (s, w)) := hH.continuous.comp (by fun_prop)
    exact tendsto_nhds_unique (hHs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have he := (hL.differentiableOn.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (hR.analyticOnNhd hU) hUc.isPreconnected htU hnear
  intro s hs hs₀ hs₁
  have ha := axisFactor_one_ne hs₀ hs₁
  have hHs : Continuous (fun w => H (s, w)) := hH.continuous.comp (by fun_prop)
  have hc : Tendsto (fun w => H (s, w) / axisFactor s w) (𝓝[≠] (1 : ℂ))
      (𝓝 (H (s, 1) / axisFactor s 1)) := by
    exact (hHs.continuousAt.div (axisFactor_analytic s).continuous.continuousAt ha).tendsto.mono_left
      nhdsWithin_le_nhds
  have hv : H (s, 1) = axisFactor s 1 * A s := he hs
  rw [hv, mul_comm, mul_div_cancel_right₀ _ ha] at hc
  apply hc.congr'
  have hnonzero : ∀ᶠ w in 𝓝[≠] (1 : ℂ), axisFactor s w ≠ 0 :=
    ((axisFactor_analytic s).continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_compl_singleton.mem_nhds ha)
  filter_upwards [axisFactor_multiplication Z H hreg hs₀ hs₁, hnonzero] with w hw hn
  rw [hw, mul_comm, mul_div_cancel_right₀ _ hn]

/-- Finite character projection gives the same Dirichlet-axis residue in every
square class, once the principal-row calculation is known on the right tube. -/
theorem tendsto_projectedDirichletAxis {G : Type*} [CommGroup G] [Fintype G]
    (C : G) (Z : ProjectionChar G → ℂ → ℂ) (A : ℂ)
    (hZ : ∀ ψ, Tendsto (fun w : ℂ => (w - 1) * Z ψ w) (𝓝[≠] (1 : ℂ))
      (𝓝 (if ψ = 0 then A else 0))) :
    Tendsto (fun w : ℂ => (w - 1) * ((∑ ψ : ProjectionChar G,
      ψ (Additive.ofMul C) * Z ψ w) / (Fintype.card G : ℂ)))
      (𝓝[≠] (1 : ℂ)) (𝓝 (A / (Fintype.card G : ℂ))) := by
  have h := (tendsto_finsetSum Finset.univ fun ψ _ =>
    (hZ ψ).const_mul (ψ (Additive.ofMul C))).div_const (Fintype.card G : ℂ)
  have hsum : (∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) * (if ψ = 0 then A else 0)) = A := by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, AddChar.zero_apply, one_mul]
  rw [hsum] at h
  refine h.congr' (Eventually.of_forall fun w => ?_)
  change (∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) * ((w - 1) * Z ψ w)) / (Fintype.card G : ℂ) =
    (w - 1) * ((∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) * Z ψ w) / (Fintype.card G : ℂ))
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro ψ _
  ring

/-- Equation (3.9) in the neighborhood used for the intersecting-poles argument.
`A` is the holomorphic continuation of the right-hand Euler-product value and
`HC` is the entire regularization of the projected sector. -/
theorem continue_projectedDirichletAxis_near_center {G : Type*} [CommGroup G] [Fintype G]
    (C : G) (Z : ProjectionChar G → ℂ → ℂ → ℂ) {ZC : ℂ → ℂ → ℂ}
    {HC : ℂ × ℂ → ℂ} (hHC : Differentiable ℂ HC)
    (hreg : ∀ p, LocalFactors.polarFactor p ≠ 0 →
      HC p = LocalFactors.polarFactor p * ZC p.1 p.2)
    {A : ℂ → ℂ} (hA : DifferentiableOn ℂ A {s | 1 / 4 < s.re}) {B : ℝ}
    (hZ : ∀ s : ℂ, B < s.re → ∀ ψ,
      Tendsto (fun w : ℂ => (w - 1) * Z ψ s w) (𝓝[≠] (1 : ℂ))
        (𝓝 (if ψ = 0 then A s else 0)))
    (hproj : ∀ s : ℂ, B < s.re → ∀ᶠ w : ℂ in 𝓝[≠] (1 : ℂ),
      ZC s w = (∑ ψ : ProjectionChar G, ψ (Additive.ofMul C) * Z ψ s w) / (Fintype.card G : ℂ))
    (s : ℂ) (hs : ‖2 * s - 1‖ < (1 / 2 : ℝ)) (hs₁ : s ≠ 1 / 2) :
    Tendsto (fun w : ℂ => (w - 1) * ZC s w) (𝓝[≠] (1 : ℂ))
      (𝓝 (A s / (Fintype.card G : ℂ))) := by
  have hRe : 1 / 4 < s.re := by
    have h := (abs_lt.mp ((Complex.abs_re_le_norm (2 * s - 1)).trans_lt hs)).1
    norm_num [Complex.sub_re, Complex.mul_re] at h
    linarith
  have hzero : s ≠ 0 := by
    intro hz
    norm_num [hz] at hRe
  refine continue_dirichletAxis_residue hHC hreg (B := B) (hA.div_const (Fintype.card G : ℂ)) ?_ s hRe hzero hs₁
  intro x hx
  refine (tendsto_projectedDirichletAxis C (fun ψ w => Z ψ x w) (A x) (hZ x hx)).congr' ?_
  filter_upwards [hproj x hx] with w hw
  simp only [hw]

end

end AbcLFunctions.DirichletSide
