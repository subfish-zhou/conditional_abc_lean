import AbcLFunctions.ActualColumnAssembly
import AbcLFunctions.DirichletRowGrowth
import AbcLFunctions.InitialConvergence
import AbcLFunctions.ResidueAssembly
import Mathlib.Analysis.Polynomial.Fourier

/-! Absolute summability and evaluation of the common coefficients of (2.9) and (2.10). -/

namespace AbcLFunctions.DirichletSide

open ArithmeticFunction PowerSeries
open scoped BigOperators Polynomial

noncomputable section

private theorem norm_coeff_le_unit_circle (f : ℂ[X]) (j : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖f.eval z‖ ≤ C) : ‖f.coeff j‖ ≤ C := by
  by_cases hj : j ∈ f.support
  · have h₁ := Finset.single_le_sum (s := f.support)
      (f := fun i => ‖f.coeff i‖ ^ 2) (fun i _ => sq_nonneg _) hj
    rw [f.sum_sq_norm_coeff_eq_circleAverage] at h₁
    have h₂ : Real.circleAverage (fun z => ‖f.eval z‖ ^ 2) 0 1 ≤ C ^ 2 := by
      apply Real.circleAverage_mono_on_of_le_circle
      · exact (f.continuous.norm.pow 2).continuousOn.circleIntegrable'
      · intro z hz
        exact pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa using hz)) _
    nlinarith [h₁.trans h₂, norm_nonneg (f.coeff j)]
  · simpa only [Polynomial.notMem_support_iff.mp hj, norm_zero] using hC

/-- The coefficients of the signed local polynomial are bounded independently of their index.
The exponent 15 is only used to give a common open domain for the two expansions. -/
theorem norm_signed_uPolynomial_coeff_le {p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    {α β e : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (he : ‖e‖ ≤ 1) (j : ℕ) :
    ‖((uPolynomial p α β k).comp (Polynomial.C e * Polynomial.X)).coeff j‖ ≤
      (p : ℝ) ^ (15 * k) := by
  apply norm_coeff_le_unit_circle _ _ (by positivity)
  intro z hz
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, eval_uPolynomial]
  have hez : ‖e * z‖ ≤ 1 := by simpa [norm_mul, hz] using he
  have hb := norm_uCoeff_cpow_le hp hα hβ hez (A := 0) (w := 0) le_rfl (by simp) hk
  simp only [neg_zero, Complex.cpow_zero, mul_one, mul_zero, zero_add] at hb
  rw [show (15 : ℝ) * (k : ℝ) = ((15 * k : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at hb
  exact hb

private theorem norm_sectorSign_le_one {m : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (n p : ℕ) : ‖sectorSign ψ n p‖ ≤ 1 := by
  unfold sectorSign
  rw [norm_mul]
  have h : ‖(jacobiSym (p : ℤ) (n / p ^ n.factorization p) : ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy (p : ℤ) (n / p ^ n.factorization p) with h | h | h <;>
      rw [h] <;> norm_num
  exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans h

theorem norm_wCorrectionCoefficients_le {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) {n : ℕ} (hn : n ≠ 0)
    (hα : ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1) (hβ : ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    (r : ℕ) : ‖wCorrectionCoefficients α β ψ n r‖ ≤ (n : ℝ) ^ (15 : ℕ) := by
  by_cases hr : r = 0
  · simp [hr]
  unfold wCorrectionCoefficients
  rw [finiteEuler_apply _ _ (fun _ => Nat.prime_of_mem_primeFactors) hr]
  split
  · rw [norm_prod]
    calc
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (15 * n.factorization p) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro p hp
        rw [Polynomial.coeff_coe]
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact norm_signed_uPolynomial_coeff_le hpr
          (hpr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))
          (hα p hp) (hβ p hp) (norm_sectorSign_le_one ψ n p) _
      _ = (n : ℝ) ^ (15 : ℕ) := by
        simp_rw [Nat.mul_comm 15, pow_mul]
        rw [Finset.prod_pow]
        exact congrArg (· ^ (15 : ℕ)) (by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm :
          (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ))
  · rw [norm_zero]
    positivity

theorem norm_wRowCoefficients_le {m q B : ℕ} [NeZero m] [NeZero q] [NeZero B]
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q)
    {n : ℕ} (hn : n ≠ 0)
    (hα : ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1) (hβ : ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    (r : ℕ) : ‖wRowCoefficients α β ψ (B := B) χ n r‖ ≤ (r : ℝ) * (n : ℝ) ^ (15 : ℕ) := by
  let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
  let A := toArithmeticFunction (fun a : ℕ => η a)
  change ‖(A * wCorrectionCoefficients α β ψ n) r‖ ≤ _
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => A a * wCorrectionCoefficients α β ψ n b)]
  calc
    _ ≤ ∑ a ∈ r.divisors, ‖A a * wCorrectionCoefficients α β ψ n (r / a)‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ r.divisors, (n : ℝ) ^ (15 : ℕ) := by
      apply Finset.sum_le_sum
      intro a ha
      rw [norm_mul]
      have hA : ‖A a‖ ≤ 1 := by
        rw [show A a = η (a : ZMod (q * B)) from
          (η.apply_eq_toArithmeticFunction_apply (Nat.pos_of_mem_divisors ha).ne').symm]
        exact η.norm_le_one _
      exact (mul_le_of_le_one_left (norm_nonneg _) hA).trans
        (norm_wCorrectionCoefficients_le α β ψ hn hα hβ _)
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.card_divisors_le_self r) (by positivity)

private theorem finiteCorrection_eq_zero_of_not_coprime {m r B : ℕ} (hm : m.Coprime B)
    (F : ℕ → PowerSeries ℂ) (hr : ¬ r.Coprime B) :
    (∏ p ∈ m.primeFactors, ofPowerSeries p (F p)) r = 0 := by
  by_cases hr₀ : r = 0
  · simp [hr₀]
  rw [finiteEuler_apply _ _ (fun _ => Nat.prime_of_mem_primeFactors) hr₀, ite_eq_right]
  intro hsub
  obtain ⟨p, hp, hpr, hpB⟩ := Nat.Prime.not_coprime_iff_dvd.mp hr
  exact hp.coprime_iff_not_dvd.mp
    (hm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors (hsub (hp.mem_primeFactors hpr hr₀)))) hpB

private theorem convolution_eq_zero_of_not_coprime {B : ℕ} (A F : ArithmeticFunction ℂ)
    (hA : ∀ a, ¬ a.Coprime B → A a = 0) (hF : ∀ b, ¬ b.Coprime B → F b = 0)
    {n : ℕ} (hn : ¬ n.Coprime B) : (A * F) n = 0 := by
  rw [ArithmeticFunction.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨a,b⟩ hab
  have he := (Nat.mem_divisorsAntidiagonal.mp hab).1
  by_cases ha : a.Coprime B
  · rw [hF b (fun hb => hn (he ▸ ha.mul_left hb)), mul_zero]
  · rw [hA a ha, zero_mul]

private theorem wRowCoefficients_zero {m q B : ℕ} (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q)
    {n r : ℕ} (hn : n.Coprime B) (hr : ¬ r.Coprime B) :
    wRowCoefficients α β ψ (B := B) χ n r = 0 := by
  apply convolution_eq_zero_of_not_coprime _ _ _ _ hr
  · intro a ha
    by_cases h : a = 0
    · simp [h]
    let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
    rw [← η.apply_eq_toArithmeticFunction_apply h]
    apply MulChar.map_nonunit
    exact fun hunit => ha (((ZMod.isUnit_iff_coprime _ _).mp hunit).coprime_dvd_right (dvd_mul_left B q))
  · exact fun _ => finiteCorrection_eq_zero_of_not_coprime hn _

private theorem sColumnCoefficients_zero {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) {m n : ℕ} (hm : m.Coprime (2 * I.conductor E))
    (hn : ¬ n.Coprime (2 * I.conductor E)) :
    (incompleteTwistCoefficients I E d * sCorrectionCoefficients P E d m) n = 0 := by
  apply convolution_eq_zero_of_not_coprime _ _ _ _ hn
  · intro a ha
    change (if a = 0 then 0 else if a.Coprime (2 * I.conductor E) then _ else 0) = 0
    rw [ite_eq_right ha, ite_self]
  · exact fun _ => finiteCorrection_eq_zero_of_not_coprime hm _

/-- Absolute summability of the two-index coefficient array on an explicit common tube. -/
theorem summable_common_row_terms {m B : ℕ} [NeZero m] [NeZero B] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n)) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hc₀ : c 0 = 0)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {s w : ℂ} (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) :
    Summable (fun z : ℕ × ℕ => ‖(z.1 : ℂ) ^ (-s) *
      LSeries.term (fun r => c z.1 * wRowCoefficients α β ψ (B := B) (χ z.1) z.1 r) w z.2‖) := by
  let F (n : ℕ) : ℝ := (n : ℝ) ^ (-2 : ℝ)
  have hF : Summable F := Real.summable_nat_rpow.mpr (by norm_num)
  have hF₀ (n : ℕ) : 0 ≤ F n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hF.mul_of_nonneg hF hF₀ hF₀)
  rintro ⟨n,r⟩
  simp only [norm_mul, LSeries.norm_term_eq]
  by_cases hr : r = 0
  · simp [hr, F]
  rw [ite_eq_right hr]
  by_cases hcn : c n = 0
  · simp [hcn, F, mul_nonneg]
  have hn : n ≠ 0 := fun h => hcn (h ▸ hc₀)
  have hpn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpr : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have h1r : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
  have := hq n
  have hrow := (mul_le_of_le_one_left (norm_nonneg _) (hc n)).trans
    (norm_wRowCoefficients_le (B := B) α β ψ (χ n) hn (hα n hcn) (hβ n hcn) r)
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re]
  calc
    _ ≤ (n : ℝ) ^ (-s.re) * ((r : ℝ) * (n : ℝ) ^ (15 : ℕ) / (r : ℝ) ^ w.re) := by
      gcongr
    _ = (n : ℝ) ^ (-s.re + 15) * (r : ℝ) ^ (1 - w.re) := by
      rw [Real.rpow_add hpn, Real.rpow_sub hpr, Real.rpow_one,
        show (15 : ℝ) = ((15 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_exponent_le h1n (by linarith : -s.re + 15 ≤ -2))
      (Real.rpow_le_rpow_of_exponent_le h1r (by linarith : 1 - w.re ≤ -2))
      (Real.rpow_nonneg hpr.le _) (hF₀ n)

/-- The signed elliptic column sum, indexed by the unique factorization
`r = squarefreePart r * squarePart r ^ 2`. -/
def signedColumnTerm {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {m : ℕ} (ψ : DirichletCharacter ℂ m) (σ : ℤ)
    (s w : ℂ) (r : ℕ) : ℂ :=
  if r ≠ 0 ∧ r.Coprime (2 * I.conductor E) then
    let d := σ * (squarefreePart r : ℤ)
    ψ (r : ZMod m) * P.incompleteL E d s * P.correction E d (squarePart r) s / (r : ℂ) ^ w
  else 0

/-- The coefficient of the twist-sign character in the Dirichlet row expansion. -/
def signedRowWeight (B : ℕ) (σ : ℤ) (n : ℕ) : ℂ :=
  if n ≠ 0 ∧ n.Coprime B then twistSignSectorCharacter σ (n : ZMod 4) else 0

private theorem signed_parts {B r : ℕ} (hr : r ≠ 0) (hrB : r.Coprime B) :
    (squarefreePart r).Coprime B ∧ (squarePart r).Coprime B := by
  rw [← squarefreePart_mul_squarePart r hr, Nat.coprime_mul_iff_left,
    Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ))] at hrB
  exact hrB

/-- Coefficient identity including the zero extensions at the omitted primes.
It can be twisted in the n variable by any Dirichlet character. -/
theorem signedCoefficient_eq_row {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v) (n r : ℕ) (hr : r ≠ 0) :
    (if r ≠ 0 ∧ r.Coprime (2 * I.conductor E) then ψ (r : ZMod m) *
      ((incompleteTwistCoefficients I E (σ * (squarefreePart r : ℤ)) *
        sCorrectionCoefficients P E (σ * (squarefreePart r : ℤ)) (squarePart r)) n) else 0) =
      signedRowWeight (2 * I.conductor E) σ n *
        wRowCoefficients (P.alpha E) (P.beta E) ψ (B := 2 * I.conductor E) (rowJacobiCharacter ψ n) n r := by
  let B := 2 * I.conductor E
  let c := signedRowWeight B σ
  let d (r : ℕ) : ℤ := σ * (squarefreePart r : ℤ)
  let A (r : ℕ) := incompleteTwistCoefficients I E (d r) * sCorrectionCoefficients P E (d r) (squarePart r)
  let H (n r : ℕ) : ℂ := if r ≠ 0 ∧ r.Coprime B then ψ (r : ZMod m) * A r n else 0
  have hc₀ : c 0 = 0 := by simp [c, signedRowWeight]
  have hcB (n : ℕ) (hn : c n ≠ 0) : n.Coprime B := by
    by_contra h
    exact hn (by simp [c, signedRowWeight, h])
  change H n r = c n * _
  by_cases hrB : r.Coprime B
  · rw [show H n r = ψ (r : ZMod m) * A r n from ite_eq_left ⟨hr,hrB⟩]
    by_cases hn : n = 0
    · simp [hn, hc₀]
    by_cases hnB : n.Coprime B
    · rw [show c n = twistSignSectorCharacter σ (n : ZMod 4) from ite_eq_left ⟨hn,hnB⟩]
      exact actualTwistColumn_eq_actualRow P E ψ hn hr hnB hrB hgood hσ
    · have hz : A r n = 0 := sColumnCoefficients_zero P E (d r) (signed_parts hr hrB).2 hnB
      simp [hz, c, signedRowWeight, hnB]
  · rw [show H n r = 0 from ite_eq_right (fun h => hrB h.2)]
    by_cases hcn : c n = 0
    · simp [hcn]
    rw [wRowCoefficients_zero _ _ _ _ (hcB n hcn) hrB, mul_zero]

/-- Equations (2.6) and (2.10) have equal sums on a common right tube.
Both the elliptic twist and the row character are those of the input curve. -/
theorem signedColumnSum_eq_wSectorSeries {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v)
    {s w : ℂ} (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) :
    (∑' r, signedColumnTerm P E ψ σ s w r) =
      ∑' n, @wSectorTerm m (m * squarefreePart n)
        ⟨mul_ne_zero (NeZero.ne m) (squarefree_squarefreePart n).ne_zero⟩
        (P.alpha E) (P.beta E) ψ (rowJacobiCharacter ψ n) (2 * I.conductor E).primeFactors
        (signedRowWeight (2 * I.conductor E) σ n) n s w := by
  let B := 2 * I.conductor E
  have : NeZero B := ⟨Nat.mul_ne_zero (by decide) (I.conductor_pos E).ne'⟩
  let q (n : ℕ) := m * squarefreePart n
  let hq (n : ℕ) : NeZero (q n) := ⟨mul_ne_zero (NeZero.ne m) (squarefree_squarefreePart n).ne_zero⟩
  let c := signedRowWeight B σ
  let d (r : ℕ) : ℤ := σ * (squarefreePart r : ℤ)
  let A (r : ℕ) := incompleteTwistCoefficients I E (d r) * sCorrectionCoefficients P E (d r) (squarePart r)
  let H (n r : ℕ) : ℂ := if r ≠ 0 ∧ r.Coprime B then ψ (r : ZMod m) * A r n else 0
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    dsimp only [c, signedRowWeight]
    split
    · exact (twistSignSectorCharacter σ).norm_le_one _
    · simp
  have hc₀ : c 0 = 0 := by simp [c, signedRowWeight]
  have hcB (n : ℕ) (hn : c n ≠ 0) : n.Coprime B := by
    by_contra h
    exact hn (by simp [c, signedRowWeight, h])
  have hSat (n : ℕ) (hn : c n ≠ 0) (p : ℕ) (hp : p ∈ n.primeFactors) :=
    P.satake_norm E p (Nat.prime_of_mem_primeFactors hp)
      ((hcB n hn).coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp))
  have hH (n r : ℕ) (hr : r ≠ 0) : H n r =
      c n * wRowCoefficients (P.alpha E) (P.beta E) ψ (B := B) (rowJacobiCharacter ψ n) n r := by
    exact signedCoefficient_eq_row P E ψ hσ hgood n r hr
  have hsum := summable_common_row_terms (B := B) (P.alpha E) (P.beta E) ψ q hq
    (rowJacobiCharacter ψ) c hc hc₀ (fun n hn p hp => (hSat n hn p hp).1.le)
    (fun n hn p hp => (hSat n hn p hp).2.le) hs hw
  have heq (n r : ℕ) : LSeries.term (H n) w r =
      LSeries.term (fun j => c n * wRowCoefficients (P.alpha E) (P.beta E) ψ
        (B := B) (rowJacobiCharacter ψ n) n j) w r :=
    LSeries.term_congr (fun h => hH n _ h) w r
  refine Eq.trans ?_ (tsum_eq_wSectorSeries (B := B) _ _ ψ q hq (rowJacobiCharacter ψ) c H s
    (by linarith : 1 < w.re) hH (hsum.of_norm.congr (fun z => by rw [heq])))
  apply tsum_congr
  intro r
  by_cases hr : r ≠ 0 ∧ r.Coprime B
  · have hdabs : (d r).natAbs = squarefreePart r := by
      rcases hσ with rfl | rfl <;> simp [d]
    have hd : TwistAdmissible (I.conductor E) (d r) :=
      ⟨fun h => (squarefree_squarefreePart r).ne_zero (by simpa [h] using hdabs.symm),
        hdabs.symm ▸ squarefree_squarefreePart r, hdabs.symm ▸ (signed_parts hr.1 hr.2).1⟩
    have hcol : LSeries (A r) s = P.incompleteL E (d r) s * P.correction E (d r) (squarePart r) s := by
      rw [show LSeries (A r) s = _ from ArithmeticFunction.LSeries_mul'
        (incompleteTwistCoefficients_summable I E (d r) (by linarith : 4 < s.re))
        (sCorrectionCoefficients_eval P E (d r) (squarePart r) s).1,
        incompleteTwistCoefficients_LSeries, ← P.incompleteL_eq_series E (d r) s hd (by linarith),
        (sCorrectionCoefficients_eval P E (d r) (squarePart r) s).2]
    have hterm (n : ℕ) : (n : ℂ) ^ (-s) * LSeries.term (H n) w r =
        (ψ (r : ZMod m) / (r : ℂ) ^ w) * LSeries.term (A r) s n := by
      rw [LSeries.term_of_ne_zero hr.1, show H n r = _ from ite_eq_left hr]
      by_cases hn : n = 0
      · simp [hn]
      rw [LSeries.term_of_ne_zero hn, Complex.cpow_neg]
      ring
    simp only [hterm, tsum_mul_left]
    change _ = (ψ (r : ZMod m) / (r : ℂ) ^ w) * LSeries (A r) s
    rw [hcol, signedColumnTerm, ite_eq_left hr]
    dsimp only [d]
    ring
  · have hterm (n : ℕ) : LSeries.term (H n) w r = 0 := by
      by_cases hr₀ : r = 0
      · simp [hr₀]
      rw [LSeries.term_of_ne_zero hr₀, show H n r = 0 from ite_eq_right hr, zero_div]
    simp [signedColumnTerm, hr, hterm, B]

theorem coprime_residueClassModulus {I : CurveInvariants} (E : RationalCurve) {r : ℕ}
    (hr : r.Coprime (2 * I.conductor E)) : r.Coprime (residueClassModulus I E) := by
  obtain ⟨h₂, hN⟩ := Nat.coprime_mul_iff_right.mp hr
  apply Nat.Coprime.mul_right
  · exact (h₂.pow_right 3 : r.Coprime (2 ^ 3))
  · exact Nat.Coprime.prod_right fun _ hp => hN.coprime_dvd_right
      (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase hp))

/-- The numerator of (2.6) has the character at the squarefree part; the row character
is formed at precisely the finite modulus of the paper. -/
theorem squarefreeTwistSum_eq_wSectorSeries {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (ψ : DirichletCharacter ℂ (residueClassModulus I E)) (hψ : ψ.IsQuadratic)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v) {s w : ℂ} (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) :
    (∑' i : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime (2 * I.conductor E)},
      ψ (i.val.1 : ZMod _) * P.term E s w (σ * (i.val.1 : ℤ), i.val.2)) =
      ∑' n, @wSectorTerm _ (residueClassModulus I E * squarefreePart n)
        ⟨mul_ne_zero (NeZero.ne _) (squarefree_squarefreePart n).ne_zero⟩
        (P.alpha E) (P.beta E) ψ (rowJacobiCharacter ψ n) (2 * I.conductor E).primeFactors
        (signedRowWeight (2 * I.conductor E) σ n) n s w := by
  refine Eq.trans ?_ (signedColumnSum_eq_wSectorSeries P E ψ hσ hgood hs hw)
  rw [tsum_squarefreeIndex _ (fun i : ℕ × ℕ => ψ (i.1 : ZMod _) * P.term E s w (σ * (i.1 : ℤ), i.2))]
  have hsup : Function.support (signedColumnTerm P E ψ σ s w) ⊆
      {r : ℕ | 0 < r ∧ r.Coprime (2 * I.conductor E)} := by
    intro r hr
    by_contra ht
    exact hr (ite_eq_right (fun h => ht ⟨Nat.pos_of_ne_zero h.1,h.2⟩))
  refine (tsum_congr ?_).trans (tsum_subtype_eq_of_support_subset hsup)
  intro r
  have hr := r.property.1.ne'
  have hd := signed_parts hr r.property.2
  have habs : (σ * (squarefreePart r.val : ℤ)).natAbs = squarefreePart r.val := by
    rcases hσ with rfl | rfl <;> simp
  have hd₀ : σ * (squarefreePart r.val : ℤ) ≠ 0 := fun h =>
    (squarefree_squarefreePart r.val).ne_zero (by simpa [h] using habs.symm)
  have hi : SeriesIndex (I.conductor E) (σ * (squarefreePart r.val : ℤ), squarePart r.val) :=
    ⟨⟨hd₀,
        habs.symm ▸ squarefree_squarefreePart _, habs.symm ▸ hd.1⟩,
      Nat.pos_of_ne_zero (squarePart_ne_zero _), hd.2⟩
  rw [DirichletInputs.term, ite_eq_left hi, signedColumnTerm, ite_eq_left ⟨hr,r.property.2⟩]
  simp only [habs, squarefreePart_mul_squarePart _ hr]
  rw [quadraticCharacter_apply_squarefreePart ψ hψ hr (coprime_residueClassModulus E r.property.2)]
  ring

private abbrev UnsignedIndex (N : ℕ) :=
  {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime (2 * N)}

private def signedIndexEquiv (N : ℕ) :
    {i : ℤ × ℕ // SeriesIndex N i} ≃ Bool × UnsignedIndex N where
  toFun i := (decide (0 < i.val.1), ⟨(i.val.1.natAbs, i.val.2), i.property.1.2.1,
    i.property.2.1, i.property.1.2.2.mul_left i.property.2.2⟩)
  invFun := fun ⟨b,i⟩ => ⟨(if b then (i.val.1 : ℤ) else -(i.val.1 : ℤ), i.val.2), by
    have hd := i.property.1
    have hm := i.property.2.1
    have hc := Nat.coprime_mul_iff_left.mp i.property.2.2
    cases b <;> simpa [SeriesIndex, TwistAdmissible, hd.ne_zero] using And.intro
      (And.intro hd hc.1) (And.intro hm hc.2)⟩
  left_inv := by
    rintro ⟨⟨d,m⟩,hi⟩
    apply Subtype.ext
    change (if decide (0 < d) then (d.natAbs : ℤ) else -(d.natAbs : ℤ), m) = (d,m)
    congr 1
    rw [Int.natCast_natAbs]
    by_cases h : 0 < d
    · simp [h, abs_of_pos h]
    · simp [h, abs_of_nonpos (le_of_not_gt h)]
  right_inv := by
    rintro ⟨b,⟨⟨d,m⟩,hi⟩⟩
    have hd : 0 < d := Nat.pos_of_ne_zero hi.1.ne_zero
    cases b <;> apply Prod.ext
    · simp
    · apply Subtype.ext
      simp
    · simpa
    · apply Subtype.ext
      simp

/-- The squarefree-index columns used in the common-domain calculation are
exactly the signed and weighted portions of the integer-index series. -/
theorem tsum_signedColumn_reindex {I : CurveInvariants} (P : DirichletInputs I) (E : RationalCurve)
    (sign : Bool) (weight : ℕ → ℂ) (s w : ℂ) :
    (∑' i : ℤ × ℕ, (if decide (0 < i.1) = sign then weight i.1.natAbs else 0) * P.term E s w i) =
      ∑' i : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime (2 * I.conductor E)},
        weight i.val.1 * P.term E s w ((if sign then (i.val.1 : ℤ) else -(i.val.1 : ℤ)), i.val.2) := by
  classical
  let N := I.conductor E
  let e := signedIndexEquiv N
  let f : ℤ × ℕ → ℂ := fun i =>
    (if decide (0 < i.1) = sign then weight i.1.natAbs else 0) * P.term E s w i
  let g : Bool × UnsignedIndex N → ℂ := fun i => f (e.symm i).val
  let embed : UnsignedIndex N → Bool × UnsignedIndex N := fun i => (sign, i)
  have hf : Function.support f ⊆ {i | SeriesIndex N i} := by
    intro i hi
    by_contra hn
    have hn' : ¬ SeriesIndex (I.conductor E) i := hn
    exact hi (by simp [f, DirichletInputs.term, hn'])
  have hsign (i : Bool × UnsignedIndex N) : decide (0 < (e.symm i).val.1) = i.1 :=
    congrArg Prod.fst (e.apply_symm_apply i)
  have habs (i : Bool × UnsignedIndex N) : (e.symm i).val.1.natAbs = i.2.val.1 :=
    congrArg (fun j : Bool × UnsignedIndex N => j.2.val.1) (e.apply_symm_apply i)
  have hg : Function.support g ⊆ Set.range embed := by
    rintro ⟨b, i⟩ hi
    have hb : b = sign := by
      by_contra hn
      exact hi (by simp [g, f, hsign, hn])
    exact ⟨i, Prod.ext hb.symm rfl⟩
  have hInjective : Function.Injective embed := fun _ _ h => congrArg Prod.snd h
  calc
    _ = ∑' i : {i // SeriesIndex N i}, f i.val := (tsum_subtype_eq_of_support_subset hf).symm
    _ = ∑' i : Bool × UnsignedIndex N, g i := (e.symm.tsum_eq _).symm
    _ = ∑' i : UnsignedIndex N, g (embed i) := (hInjective.tsum_eq hg).symm
    _ = _ := by
      apply tsum_congr
      intro i
      dsimp only [g, f, embed]
      rw [hsign, ite_eq_left rfl, habs]
      rfl

/-- The original series (1.2) is the half sum of the two genuine row series (2.10)
on their overlap, with the paper's local modulus and both twist signs. -/
theorem initialSeries_eq_average_wSectorSeries {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve)
    (hgood : ∀ v : RationalEulerPlace, (rationalPlacePrime v).Coprime (2 * I.conductor E) →
      rationalPlaceGoodAt E v) {s w : ℂ} (hs : 17 ≤ s.re) (hw : 3 ≤ w.re) :
    (∑' i, P.term E s w i) / 2 =
      (∑ b : Bool, ∑' n, @wSectorTerm (residueClassModulus I E) (residueClassModulus I E * squarefreePart n)
        ⟨mul_ne_zero (NeZero.ne _) (squarefree_squarefreePart n).ne_zero⟩
        (P.alpha E) (P.beta E) 1 (rowJacobiCharacter (1 : DirichletCharacter ℂ (residueClassModulus I E)) n)
        (2 * I.conductor E).primeFactors (signedRowWeight (2 * I.conductor E) (if b then 1 else -1) n)
        n s w) / 2 := by
  let N := I.conductor E
  let e := signedIndexEquiv N
  let f := P.term E s w
  have hsub : Function.support f ⊆ {i | SeriesIndex N i} := by
    intro i hi
    by_contra h
    exact hi (ite_eq_right h)
  obtain ⟨M, hM, hb⟩ := initialSeries_normalConvergence_two P E hgood
  have hf : Summable f := Summable.of_norm_bounded hM (fun i => hb i s w (by linarith) (by linarith))
  have hsum : Summable (fun j : Bool × UnsignedIndex N => f (e.symm j).val) :=
    (hf.subtype (SeriesIndex N)).comp_injective e.symm.injective
  congr 1
  calc
    _ = ∑' i : {i // SeriesIndex N i}, f i.val := (tsum_subtype_eq_of_support_subset hsub).symm
    _ = ∑' j : Bool × UnsignedIndex N, f (e.symm j).val := (e.symm.tsum_eq _).symm
    _ = ∑ b : Bool, ∑' i : UnsignedIndex N, f (e.symm (b,i)).val := by
      rw [hsum.tsum_prod, tsum_fintype]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      let ψ : DirichletCharacter ℂ (residueClassModulus I E) := 1
      have hψ : ψ.IsQuadratic := by
        intro a
        by_cases h : IsUnit a
        · exact Or.inr (Or.inl (MulChar.one_apply h))
        · exact Or.inl (MulChar.map_nonunit 1 h)
      refine Eq.trans ?_ (squarefreeTwistSum_eq_wSectorSeries P E ψ hψ
        (σ := if b then 1 else -1) (by cases b <;> simp) hgood hs hw)
      apply tsum_congr
      intro i
      have hcop := coprime_residueClassModulus E (Nat.coprime_mul_iff_left.mp i.property.2.2).1
      rw [show ψ (i.val.1 : ZMod _) = 1 from MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop),
        one_mul]
      cases b <;> simp [e, signedIndexEquiv, f]

end
end AbcLFunctions.DirichletSide
