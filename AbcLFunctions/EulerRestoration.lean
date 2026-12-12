import AbcLFunctions.DoubleDirichlet
import AbcLFunctions.LocalEuler
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Finite Euler factor restoration for the Hasse–Weil L-series. -/

open scoped BigOperators
open Classical
open ArithmeticFunction IsDedekindDomain HeightOneSpectrum NumberField
open Filter Polynomial

namespace AbcLFunctions

noncomputable section

section FormalPrimeExpansions

variable {R : Type*} [CommRing R]

/-- Restrict coefficients of an arithmetic function to powers of one prime.
Dirichlet convolution becomes multiplication of power series on this sequence. -/
def primeExpansion {p : ℕ} (hp : p.Prime) : ArithmeticFunction R →* PowerSeries R where
  toFun f := PowerSeries.mk (fun k => f (p ^ k))
  map_one' := by
    ext k
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_mk, ArithmeticFunction.one_apply_ne (one_lt_pow' hp.one_lt
        k.succ_ne_zero).ne', PowerSeries.coeff_one]
      simp
  map_mul' f g := by
    classical
    ext k
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, ArithmeticFunction.mul_apply]
    let e : ℕ ↪ ℕ := ⟨fun j => p ^ j, Nat.pow_right_injective hp.one_lt⟩
    have hm : (Finset.antidiagonal k).map (e.prodMap e) = (p ^ k).divisorsAntidiagonal := by
      refine Finset.Subset.antisymm (Nat.antidiagonal_map_subset_divisorsAntidiagonal_pow hp.one_lt k) ?_
      rintro ⟨a,b⟩ hab
      have h := Nat.mem_divisorsAntidiagonal.mp hab
      have ha : a ∣ p ^ k := ⟨b, h.1.symm⟩
      have hb : b ∣ p ^ k := ⟨a, by rw [mul_comm]; exact h.1.symm⟩
      obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp ha
      obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
      have hab' : i + j = k := Nat.pow_right_injective hp.one_lt (by
        change p ^ (i + j) = p ^ k
        rw [pow_add]
        exact h.1)
      exact Finset.mem_map.mpr ⟨(i,j), Finset.mem_antidiagonal.mpr hab', rfl⟩
    rw [← hm, Finset.sum_map]
    rfl

@[simp]
theorem primeExpansion_coeff {p : ℕ} (hp : p.Prime) (f : ArithmeticFunction R) (k : ℕ) :
    PowerSeries.coeff k (primeExpansion hp f) = f (p ^ k) := by
  change PowerSeries.coeff k (PowerSeries.mk (fun j => f (p ^ j))) = _
  exact PowerSeries.coeff_mk ..

@[simp]
theorem primeExpansion_ofPowerSeries {p : ℕ} (hp : p.Prime) (f : PowerSeries R) :
    primeExpansion hp (ArithmeticFunction.ofPowerSeries p f) = f := by
  ext k
  rw [primeExpansion_coeff, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]

private theorem primePower_ne_of_distinct {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {k : ℕ} (hk : k ≠ 0) (j : ℕ) : q ^ j ≠ p ^ k := by
  intro h
  have hj : j ≠ 0 := by
    rintro rfl
    exact (one_lt_pow' hp.one_lt hk).ne' h.symm
  have hdp : q ∣ p := hq.dvd_of_dvd_pow (h ▸ dvd_pow_self q hj)
  exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdp).symm

theorem primeExpansion_ofPowerSeries_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (f : PowerSeries R) (hf : f.constantCoeff = 1) :
    primeExpansion hp (ArithmeticFunction.ofPowerSeries q f) = 1 := by
  ext k
  rw [primeExpansion_coeff]
  cases k with
  | zero => simp [hf]
  | succ k =>
    rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · simp [PowerSeries.coeff_one]
    · rintro ⟨j, hj⟩
      exact primePower_ne_of_distinct hp hq hpq k.succ_ne_zero j hj

private theorem primeExpansion_prod_local {p : ℕ} (hp : p.Prime)
    {ι : Type*} (q : ι → ℕ) (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (f : ι → PowerSeries R) (hf : ∀ i, (f i).constantCoeff = 1)
    (s : Finset ι) (j : ι) (hj : q j = p) :
    primeExpansion hp (∏ i ∈ s, ArithmeticFunction.ofPowerSeries (q i) (f i)) =
      if j ∈ s then f j else 1 := by
  classical
  rw [map_prod]
  by_cases hmem : j ∈ s
  · rw [ite_eq_left hmem, ← Finset.insert_erase hmem, Finset.prod_insert (Finset.notMem_erase _ _)]
    have hhead : primeExpansion hp (ArithmeticFunction.ofPowerSeries (q j) (f j)) = f j := by
      rw [hj, primeExpansion_ofPowerSeries]
    have htail : (∏ i ∈ s.erase j, primeExpansion hp (ArithmeticFunction.ofPowerSeries (q i) (f i))) = 1 :=
      Finset.prod_eq_one fun i hi => primeExpansion_ofPowerSeries_of_ne hp (hq i)
        (fun h => (Finset.mem_erase.mp hi).1 (hqinj (h.symm.trans hj.symm))) (f i) (hf i)
    rw [hhead, htail, mul_one]
  · rw [ite_eq_right hmem]
    exact Finset.prod_eq_one fun i hi => primeExpansion_ofPowerSeries_of_ne hp (hq i)
      (fun h => hmem (by rw [hqinj (hj.trans h)]; exact hi)) (f i) (hf i)

theorem primeExpansion_eulerProduct {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (f : ι → PowerSeries R) (hf : ∀ i, (f i).constantCoeff = 1) (j : ι) :
    primeExpansion (hq j) (ArithmeticFunction.eulerProduct
      (fun i => ArithmeticFunction.ofPowerSeries (q i) (f i))) = f j := by
  classical
  ext k
  rw [primeExpansion_coeff]
  have he := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q f hf (q j ^ k)
  have hm : ∀ᶠ s : Finset ι in atTop, j ∈ s := (eventually_ge_atTop ({j} : Finset ι)).mono
    (fun _ hs => hs (Finset.mem_singleton_self j))
  obtain ⟨s, hs, hmem⟩ := (he.and hm).exists
  rw [← hs, ← primeExpansion_coeff (hq j), primeExpansion_prod_local (hq j) q hq hqinj f hf s j rfl,
    ite_eq_left hmem]

/-- Remove the coefficients indexed by non-coprime positive integers. -/
def coprimeTruncation (A : ArithmeticFunction R) (M : ℕ) : ArithmeticFunction R :=
  ⟨fun n => if n.Coprime M then A n else 0, by simp⟩

theorem isMultiplicative_coprimeTruncation {A : ArithmeticFunction R}
    (hA : A.IsMultiplicative) (M : ℕ) : (coprimeTruncation A M).IsMultiplicative := by
  refine ⟨by simp [coprimeTruncation, hA.map_one], ?_⟩
  intro m n hmn
  change (if (m * n).Coprime M then A (m * n) else 0) =
    (if m.Coprime M then A m else 0) * (if n.Coprime M then A n else 0)
  simp only [Nat.coprime_mul_iff_left]
  by_cases hm : m.Coprime M <;> by_cases hn : n.Coprime M
  · rw [ite_eq_left ⟨hm, hn⟩, ite_eq_left hm, ite_eq_left hn, hA.map_mul_of_coprime hmn]
  · rw [ite_eq_right (fun h => hn h.2), ite_eq_left hm, ite_eq_right hn, mul_zero]
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm, ite_eq_left hn, zero_mul]
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm, ite_eq_right hn, zero_mul]

/-- Formal cancellation of finitely many inverse-prime factors in an
Euler product gives precisely the coprime truncation of its coefficients. -/
theorem eulerProduct_mul_omitted {ι : Type*} (q : ι → ℕ) [Northcott q]
    (hq : ∀ i, (q i).Prime) (hqinj : Function.Injective q)
    (hcover : ∀ p, p.Prime → ∃ i, q i = p)
    (P : ι → PowerSeries R) (hP : ∀ i, (P i).constantCoeff = 1)
    (S : Finset ι) (M : ℕ) (hS : ∀ i, i ∈ S ↔ q i ∣ M) :
    let A := ArithmeticFunction.eulerProduct fun i =>
      ArithmeticFunction.ofPowerSeries (q i) (PowerSeries.invOfUnit (P i) 1)
    A * (∏ i ∈ S, ArithmeticFunction.ofPowerSeries (q i) (P i)) =
      coprimeTruncation A M := by
  let f := fun i => PowerSeries.invOfUnit (P i) 1
  have hf (i : ι) : (f i).constantCoeff = 1 := by
    simp [f, PowerSeries.constantCoeff_invOfUnit]
  let A := ArithmeticFunction.eulerProduct fun i => ArithmeticFunction.ofPowerSeries (q i) (f i)
  let B := ∏ i ∈ S, ArithmeticFunction.ofPowerSeries (q i) (P i)
  have hprimePow (i : ι) : IsPrimePow (q i) :=
    ⟨q i, 1, Nat.prime_iff.mp (hq i), by decide, pow_one _⟩
  have hA : A.IsMultiplicative := ArithmeticFunction.isMultiplicative_eulerProduct _ fun i =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ (hprimePow i) _ (hf i)
  have hB : B.IsMultiplicative := ArithmeticFunction.isMultiplicative_finsetProd _ _ fun i _ =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _ (hprimePow i) _ (hP i)
  change A * B = coprimeTruncation A M
  apply (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (hA.mul hB) _ (isMultiplicative_coprimeTruncation hA M)).mpr
  intro p k hp
  obtain ⟨i, rfl⟩ := hcover p hp
  have ha : primeExpansion (hq i) A = f i :=
    primeExpansion_eulerProduct q hq hqinj f hf i
  have hb : primeExpansion (hq i) B = if i ∈ S then P i else 1 :=
    primeExpansion_prod_local (hq i) q hq hqinj P hP S i rfl
  rw [← primeExpansion_coeff (hq i), map_mul, ha, hb]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi, show f i * P i = 1 by exact PowerSeries.invOfUnit_mul _ 1 (hP i)]
    cases k with
    | zero => simp [coprimeTruncation, hA.map_one]
    | succ k =>
      have hnot : ¬ (q i).Coprime M :=
        fun h => ((hq i).coprime_iff_not_dvd.mp h) ((hS i).mp hi)
      change PowerSeries.coeff (k + 1) 1 =
        if (q i ^ (k + 1)).Coprime M then A (q i ^ (k + 1)) else 0
      simp [PowerSeries.coeff_one, Nat.coprime_pow_left_iff k.succ_pos, hnot]
  · rw [ite_eq_right hi, mul_one, ← ha, primeExpansion_coeff]
    have hcop : (q i).Coprime M := (hq i).coprime_iff_not_dvd.mpr ((hS i).not.mp hi)
    change A (q i ^ k) = if (q i ^ k).Coprime M then A (q i ^ k) else 0
    rw [ite_eq_left (hcop.pow_left k)]

end FormalPrimeExpansions

/-! The canonical adic places indexing Mathlib's Hasse–Weil Euler product. -/

abbrev RationalEulerPlace := HeightOneSpectrum (𝓞 ℚ)

abbrev rationalPlacePrime (v : RationalEulerPlace) : ℕ :=
  (Rat.HeightOneSpectrum.primesEquiv v).val

theorem rationalPlacePrime_prime (v : RationalEulerPlace) : (rationalPlacePrime v).Prime :=
  (Rat.HeightOneSpectrum.primesEquiv v).property

theorem rationalPlacePrime_injective : Function.Injective rationalPlacePrime :=
  Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective

theorem rationalPlacePrime_cover (p : ℕ) (hp : p.Prime) :
    ∃ v : RationalEulerPlace, rationalPlacePrime v = p :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨p, hp⟩,
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply ⟨p,hp⟩)⟩

instance rationalPlacePrime_northcott : Northcott rationalPlacePrime :=
  ⟨fun b => (Set.finite_Iic b).preimage rationalPlacePrime_injective.injOn⟩

theorem rationalPlace_residue_card (v : RationalEulerPlace) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = rationalPlacePrime v := by
  let : Fact (rationalPlacePrime v).Prime := ⟨rationalPlacePrime_prime v⟩
  let e : v.adicCompletionIntegers ℚ ≃+* ℤ_[rationalPlacePrime v] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  exact (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv).trans (padicResidue_card _)

/-- Mathlib's local Euler polynomial of the rational curve at its canonical place. -/
def rationalPlacePolynomial (E : RationalCurve) (v : RationalEulerPlace) : ℤ[X] :=
  (E.val.baseChange (v.adicCompletion ℚ)).localPolynomial (v.adicCompletionIntegers ℚ)

theorem rationalPlacePolynomial_coeff_zero (E : RationalCurve) (v : RationalEulerPlace) :
    (rationalPlacePolynomial E v).coeff 0 = 1 := by
  unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
  split_ifs <;> simp

theorem rationalLFunction_eulerProduct (E : RationalCurve) :
    E.val.LFunction = ArithmeticFunction.eulerProduct (fun v : RationalEulerPlace =>
      ArithmeticFunction.ofPowerSeries (rationalPlacePrime v)
        (PowerSeries.invOfUnit (rationalPlacePolynomial E v : PowerSeries ℤ) 1)) := by
  unfold WeierstrassCurve.LFunction WeierstrassCurve.localEulerFactor
    WeierstrassCurve.localPowerSeries
  simp_rw [rationalPlace_residue_card]
  rfl

/-- The canonical places lying over the distinct prime factors of M. -/
def rationalOmittedPlaces (M : ℕ) : Finset RationalEulerPlace :=
  ((M.primeFactors.finite_toSet).preimage rationalPlacePrime_injective.injOn).toFinset

@[simp]
theorem mem_rationalOmittedPlaces {M : ℕ} {v : RationalEulerPlace} :
    v ∈ rationalOmittedPlaces M ↔ rationalPlacePrime v ∈ M.primeFactors := by
  simp only [rationalOmittedPlaces, Set.Finite.mem_toFinset, Set.mem_preimage, Finset.mem_coe]

/-- The finite reciprocal Euler product considered as a formal Dirichlet series. -/
def rationalOmittedPolynomialSeries (E : RationalCurve) (M : ℕ) : ArithmeticFunction ℤ :=
  ∏ v ∈ rationalOmittedPlaces M, ArithmeticFunction.ofPowerSeries (rationalPlacePrime v)
    (rationalPlacePolynomial E v : PowerSeries ℤ)

theorem rationalLFunction_mul_omitted (E : RationalCurve) {M : ℕ} (hM : M ≠ 0) :
    E.val.LFunction * rationalOmittedPolynomialSeries E M =
      coprimeTruncation E.val.LFunction M := by
  rw [rationalLFunction_eulerProduct E]
  exact eulerProduct_mul_omitted rationalPlacePrime rationalPlacePrime_prime
    rationalPlacePrime_injective rationalPlacePrime_cover
    (fun v => (rationalPlacePolynomial E v : PowerSeries ℤ))
    (fun v => (Polynomial.constantCoeff_coe _).trans (rationalPlacePolynomial_coeff_zero E v))
    (rationalOmittedPlaces M) M (fun v => by
      rw [mem_rationalOmittedPlaces, Nat.mem_primeFactors]
      simp [rationalPlacePrime_prime v, hM])

private theorem polynomialSeries_eval {p : ℕ} (hp : p.Prime) (P : ℤ[X]) (z : ℂ) :
    let A := ArithmeticFunction.ofPowerSeries p (P : PowerSeries ℤ)
    LSeriesSummable (fun n => (A n : ℂ)) z ∧
      LSeries (fun n => (A n : ℂ)) z =
        P.eval₂ (Int.castRingHom ℂ) ((p : ℂ) ^ (-z)) := by
  dsimp only
  let A := ArithmeticFunction.ofPowerSeries p (P : PowerSeries ℤ)
  let T := (Finset.range (P.natDegree + 1)).image (fun k => p ^ k)
  have hzero : ∀ n ∉ T, LSeries.term (fun n => (A n : ℂ)) z n = 0 := by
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
    simp [LSeries.term, hA]
  have hsum : HasSum (LSeries.term (fun n => (A n : ℂ)) z)
      (∑ n ∈ T, LSeries.term (fun n => (A n : ℂ)) z n) := hasSum_sum_of_ne_finset_zero hzero
  refine ⟨hsum.summable, ?_⟩
  change LSeries (fun n => (A n : ℂ)) z = _
  unfold LSeries
  rw [tsum_eq_sum hzero, Finset.sum_image (Nat.pow_right_injective hp.one_lt).injOn,
    Polynomial.eval₂_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero)]
  simp only [A, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt, Polynomial.coeff_coe,
    Int.coe_castRingHom, Nat.cast_pow, div_eq_mul_inv]
  rw [← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_neg, ← mul_neg, Complex.cpow_nat_mul]

/-- The reciprocal Euler polynomial product as an entire complex function. -/
def rationalOmittedPolynomialProduct (E : RationalCurve) (M : ℕ) (z : ℂ) : ℂ :=
  ∏ v ∈ rationalOmittedPlaces M, (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
    ((rationalPlacePrime v : ℂ) ^ (-z))

set_option maxHeartbeats 1000000 in
private theorem polynomialProduct_series (E : RationalCurve) (S : Finset RationalEulerPlace)
    (z : ℂ) :
    let B := ∏ v ∈ S, ArithmeticFunction.ofPowerSeries (rationalPlacePrime v)
      (rationalPlacePolynomial E v : PowerSeries ℤ)
    LSeriesSummable (fun n => (B n : ℂ)) z ∧
      LSeries (fun n => (B n : ℂ)) z = ∏ v ∈ S,
        (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
          ((rationalPlacePrime v : ℂ) ^ (-z)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hcast : (fun n : ℕ => ((1 : ArithmeticFunction ℤ) n : ℂ)) = LSeries.delta := by
      funext n
      by_cases hn : n = 1 <;> simp [LSeries.delta, hn]
    rw [hcast, LSeries_delta]
    have hzero : ∀ n ∉ ({1} : Finset ℕ), LSeries.term LSeries.delta z n = 0 := by
      intro n hn
      rw [LSeries.term_delta, ite_eq_right (by simpa using hn)]
    have hsum : HasSum (LSeries.term LSeries.delta z)
        (∑ n ∈ ({1} : Finset ℕ), LSeries.term LSeries.delta z n) :=
      hasSum_sum_of_ne_finset_zero hzero
    exact ⟨hsum.summable, rfl⟩
  | insert v S hv ih =>
    let Pv := ArithmeticFunction.ofPowerSeries (rationalPlacePrime v)
      (rationalPlacePolynomial E v : PowerSeries ℤ)
    let B := ∏ w ∈ S, ArithmeticFunction.ofPowerSeries (rationalPlacePrime w)
      (rationalPlacePolynomial E w : PowerSeries ℤ)
    have hl := polynomialSeries_eval (rationalPlacePrime_prime v) (rationalPlacePolynomial E v) z
    simp only [Finset.prod_insert hv]
    change LSeriesSummable (((Pv * B : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) : ℕ → ℂ) z ∧
      LSeries (((Pv * B : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) : ℕ → ℂ) z = _
    rw [ArithmeticFunction.intCoe_mul]
    have hPv : LSeriesSummable ((↑Pv : ArithmeticFunction ℂ) : ℕ → ℂ) z := hl.1
    have hB : LSeriesSummable ((↑B : ArithmeticFunction ℂ) : ℕ → ℂ) z := ih.1
    have hPv_eval : LSeries ((↑Pv : ArithmeticFunction ℂ) : ℕ → ℂ) z =
        (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ)
          ((rationalPlacePrime v : ℂ) ^ (-z)) := hl.2
    have hB_eval : LSeries ((↑B : ArithmeticFunction ℂ) : ℕ → ℂ) z = _ := ih.2
    have hSum := ArithmeticFunction.LSeriesSummable_mul
      (f := (↑Pv : ArithmeticFunction ℂ)) (g := (↑B : ArithmeticFunction ℂ)) hPv hB
    have hVal := ArithmeticFunction.LSeries_mul'
      (f := (↑Pv : ArithmeticFunction ℂ)) (g := (↑B : ArithmeticFunction ℂ)) hPv hB
    exact ⟨hSum, hVal.trans (congrArg₂ (· * ·) hPv_eval hB_eval)⟩

theorem rationalOmittedPolynomialSeries_eval (E : RationalCurve) (M : ℕ) (z : ℂ) :
    LSeriesSummable (fun n => (rationalOmittedPolynomialSeries E M n : ℂ)) z ∧
      LSeries (fun n => (rationalOmittedPolynomialSeries E M n : ℂ)) z =
        rationalOmittedPolynomialProduct E M z :=
  polynomialProduct_series E (rationalOmittedPlaces M) z

theorem rationalOmittedPolynomialProduct_differentiable (E : RationalCurve) (M : ℕ) :
    Differentiable ℂ (rationalOmittedPolynomialProduct E M) := by
  unfold rationalOmittedPolynomialProduct
  apply Differentiable.fun_finsetProd
  intro v _
  simp only [Polynomial.eval₂_eq_sum_range]
  apply Differentiable.fun_sum
  intro k _
  have : NeZero (rationalPlacePrime v : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr (rationalPlacePrime_prime v).ne_zero⟩
  exact (differentiable_const ((Int.castRingHom ℂ) ((rationalPlacePolynomial E v).coeff k))).mul
    (((differentiable_const_cpow_of_neZero _).comp differentiable_id.neg).pow k)

/-- The Euler factor at one over the canonical adic completion used by
Mathlib's Hasse–Weil Euler product. -/
def rationalPlaceEulerAtOne (E : RationalCurve) (v : RationalEulerPlace) : ℝ :=
  localEulerAtOne (v.adicCompletionIntegers ℚ) (E.val.baseChange (v.adicCompletion ℚ))

def rationalPlaceGoodAt (E : RationalCurve) (v : RationalEulerPlace) : Prop :=
  ((E.val.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).HasGoodReduction
    (v.adicCompletionIntegers ℚ)

/-- The finite Euler product of the canonical local factors at one. -/
def rationalCanonicalOmittedEulerProduct (E : RationalCurve) (M : ℕ) : ℝ :=
  ∏ v ∈ rationalOmittedPlaces M, rationalPlaceEulerAtOne E v

theorem rationalPlaceEulerAtOne_pos (E : RationalCurve) (v : RationalEulerPlace) :
    0 < rationalPlaceEulerAtOne E v := by
  let R := v.adicCompletionIntegers ℚ
  let W := E.val.baseChange (v.adicCompletion ℚ)
  have hq : 2 ≤ Nat.card (IsLocalRing.ResidueField R) :=
    (rationalPlace_residue_card v).symm ▸ (rationalPlacePrime_prime v).two_le
  change 0 < localEulerAtOne R W
  by_cases hgood : (W.minimal R).HasGoodReduction R
  · have hq' : 0 < Nat.card (IsLocalRing.ResidueField R) := zero_lt_two.trans_le hq
    have : Finite (IsLocalRing.ResidueField R) := Nat.finite_of_card_ne_zero hq'.ne'
    have hcount := (weierstrassPoint_card_bounds ((W.minimal R).reduction R)).1
    rw [localEulerAtOne_good R W hgood hq']
    exact div_pos (Nat.cast_pos.mpr hq') (Nat.cast_pos.mpr hcount)
  · exact (by positivity : 0 < (1 + (Nat.card (IsLocalRing.ResidueField R) : ℝ)⁻¹)⁻¹).trans_le
      (localEulerAtOne_bad_lower R W hgood hq)

/-- The local lower bound for the canonical factors, indexed by the primes dividing N. -/
theorem rationalCanonicalOmittedEulerProduct_lower (E : RationalCurve) {N : ℕ} (hN : 0 < N)
    (hbad : ∀ v : RationalEulerPlace, rationalPlacePrime v ∣ N → rationalPlacePrime v ≠ 2 →
      ¬rationalPlaceGoodAt E v) :
    (2 / 5 : ℝ) * (∏ p ∈ N.primeFactors.erase 2, (1 + (p : ℝ)⁻¹)⁻¹) ≤
      rationalCanonicalOmittedEulerProduct E (2 * N) := by
  let e := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  let factor := fun p : ℕ => if hp : p.Prime then rationalPlaceEulerAtOne E (e.symm ⟨p,hp⟩) else 1
  have hf (v : RationalEulerPlace) : factor (rationalPlacePrime v) = rationalPlaceEulerAtOne E v := by
    dsimp only [factor]
    rw [dite_eq_left (rationalPlacePrime_prime v)]
    congr
    exact e.symm_apply_apply v
  have himage : (rationalOmittedPlaces (2 * N)).image rationalPlacePrime = (2 * N).primeFactors := by
    ext p
    constructor
    · intro hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact mem_rationalOmittedPlaces.mp hv
    · intro hp
      obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p (Nat.prime_of_mem_primeFactors hp)
      exact Finset.mem_image.mpr ⟨v, mem_rationalOmittedPlaces.mpr hp, rfl⟩
  have hTwo : (2 / 5 : ℝ) ≤ factor 2 := by
    obtain ⟨v, hv⟩ := rationalPlacePrime_cover 2 Nat.prime_two
    rw [← hv, hf]
    exact (localEulerAtOne_two_bounds _ _ ((rationalPlace_residue_card v).trans hv)).1
  have hOdd (p : ℕ) (hp : p ∈ N.primeFactors.erase 2) :
      (1 + (p : ℝ)⁻¹)⁻¹ ≤ factor p := by
    have hp' := Finset.mem_of_mem_erase hp
    obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p (Nat.prime_of_mem_primeFactors hp')
    rw [hf, ← rationalPlace_residue_card v]
    exact localEulerAtOne_bad_lower _ _
      (hbad v (Nat.dvd_of_mem_primeFactors hp') (Finset.mem_erase.mp hp).1)
      ((rationalPlace_residue_card v).symm ▸ (rationalPlacePrime_prime v).two_le)
  have hfin := omittedEulerProduct_pointwise_lower hN factor hTwo hOdd
  rw [← himage, Finset.prod_image rationalPlacePrime_injective.injOn] at hfin
  simpa only [rationalCanonicalOmittedEulerProduct, hf] using hfin

/-- Odd-prime unit twists preserve good reduction on the canonical DVR
used by the Hasse–Weil Euler product. -/
theorem rationalPlaceGoodAt_quadraticTwist_iff (E : RationalCurve) {d : ℤ} (hd : d ≠ 0)
    (v : RationalEulerPlace) (hodd : rationalPlacePrime v ≠ 2)
    (hcop : d.natAbs.Coprime (rationalPlacePrime v)) :
    rationalPlaceGoodAt (quadraticTwist E d hd) v ↔ rationalPlaceGoodAt E v := by
  let p := rationalPlacePrime v
  let : Fact p.Prime := ⟨rationalPlacePrime_prime v⟩
  let R := v.adicCompletionIntegers ℚ
  let K := v.adicCompletion ℚ
  let e : ℤ_[p] ≃+* R :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).symm.toRingEquiv
  have hunit (n : ℤ) (hn : ¬(p : ℤ) ∣ n) : IsUnit (n : R) := by
    have hp : IsUnit (n : ℤ_[p]) := by
      by_contra h
      exact hn ((PadicInt.norm_int_lt_one_iff_dvd n).mp (PadicInt.not_isUnit_iff.mp h))
    simpa only [map_intCast] using hp.map e.toRingHom
  have h₂ : ¬(p : ℤ) ∣ (2 : ℤ) := by
    intro h
    exact hodd (Nat.le_antisymm (Nat.le_of_dvd (by decide) (by exact_mod_cast h))
      (rationalPlacePrime_prime v).two_le)
  have hd' : ¬(p : ℤ) ∣ d := fun h =>
    ((rationalPlacePrime_prime v).coprime_iff_not_dvd.mp hcop.symm) (Int.natCast_dvd.mp h)
  have ht : IsUnit (2 : R) := by simpa using hunit 2 h₂
  let du := (hunit d hd').unit
  have hdu : (du : R) = d := (hunit d hd').unit_spec
  have hcoef : algebraMap R K (du : R) = algebraMap ℚ K (d : ℚ) := by
    rw [hdu, map_intCast, map_intCast]
  change (((completedSquareTwist E.val (d : ℚ)).baseChange K).minimal R).HasGoodReduction R ↔
    ((E.val.baseChange K).minimal R).HasGoodReduction R
  rw [WeierstrassCurve.baseChange, completedSquareTwist_map, ← hcoef]
  exact completedSquareTwist_good_iff R (E.val.baseChange K) ht.unit ht.unit_spec du

theorem rationalCanonicalOmittedEulerProduct_quadraticTwist_lower
    (E : RationalCurve) {d : ℤ} (hd : d ≠ 0) {N : ℕ} (hN : 0 < N)
    (hcop : d.natAbs.Coprime (2 * N))
    (hbad : ∀ v : RationalEulerPlace, rationalPlacePrime v ∣ N → rationalPlacePrime v ≠ 2 →
      ¬rationalPlaceGoodAt E v) :
    (2 / 5 : ℝ) * (∏ p ∈ N.primeFactors.erase 2, (1 + (p : ℝ)⁻¹)⁻¹) ≤
      rationalCanonicalOmittedEulerProduct (quadraticTwist E d hd) (2 * N) := by
  apply rationalCanonicalOmittedEulerProduct_lower _ hN
  intro v hv hodd hgood
  have hcop' := hcop.coprime_dvd_right (hv.trans (dvd_mul_left _ _))
  exact hbad v hv hodd ((rationalPlaceGoodAt_quadraticTwist_iff E hd v hodd hcop').mp hgood)

private theorem rationalPlace_eval_one (E : RationalCurve) (v : RationalEulerPlace) :
    (rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℂ) ((rationalPlacePrime v : ℂ) ^ (-(1 : ℂ))) =
      ↑(((rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℝ)
        (rationalPlacePrime v : ℝ)⁻¹) : ℝ) := by
  simp only [Polynomial.eval₂_eq_sum_range, Int.coe_castRingHom, Complex.cpow_neg, Complex.cpow_one]
  change _ = Complex.ofRealHom (∑ k ∈ Finset.range ((rationalPlacePolynomial E v).natDegree + 1),
    (((rationalPlacePolynomial E v).coeff k : ℤ) : ℝ) * ((rationalPlacePrime v : ℝ)⁻¹) ^ k)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp

theorem rationalOmittedPolynomial_one_mul (E : RationalCurve) (M : ℕ) :
    rationalOmittedPolynomialProduct E M 1 * (rationalCanonicalOmittedEulerProduct E M : ℂ) = 1 := by
  unfold rationalOmittedPolynomialProduct rationalCanonicalOmittedEulerProduct
  rw [Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro v _
  rw [rationalPlace_eval_one, ← Complex.ofReal_mul]
  norm_cast
  have hh : rationalPlaceEulerAtOne E v =
      ((rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℝ) (rationalPlacePrime v : ℝ)⁻¹)⁻¹ := by
    unfold rationalPlaceEulerAtOne localEulerAtOne rationalPlacePolynomial
    rw [rationalPlace_residue_card]
  have hn : ((rationalPlacePolynomial E v).eval₂ (Int.castRingHom ℝ)
      (rationalPlacePrime v : ℝ)⁻¹) ≠ 0 := by
    intro hz
    have hpos := rationalPlaceEulerAtOne_pos E v
    rw [hh, hz, inv_zero] at hpos
    exact (lt_irrefl _ hpos)
  rw [hh, mul_inv_cancel₀ hn]

set_option maxHeartbeats 1000000 in
/-- Restore the finite Euler factors by analytic uniqueness.
Only a point of absolute convergence is needed for the full coefficient series. -/
theorem rational_restoreEuler_of_summable_at {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {d : ℤ} (hd : TwistAdmissible (I.conductor E) d)
    {s₀ : ℂ} (hs₀ : LSeriesSummable (fun n => ((twistAt E d).val.LFunction n : ℂ)) s₀) :
    I.centralValue (twistAt E d) =
      rationalCanonicalOmittedEulerProduct (twistAt E d) (2 * I.conductor E) *
        P.incompleteCentral E d := by
  let W := twistAt E d
  let M := 2 * I.conductor E
  let F := fun z : ℂ => I.lFunction W (z + 1 / 2) *
    rationalOmittedPolynomialProduct W M (z + 1 / 2)
  have hF : Differentiable ℂ F :=
    ((I.lFunction_entire W).comp (differentiable_id.add_const _)).mul
      ((rationalOmittedPolynomialProduct_differentiable W M).comp
        (differentiable_id.add_const _))
  have hM : M ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (I.conductor_pos E))
  have hEq (z : ℂ) (hz : 2 < z.re) (hz' : s₀.re ≤ (z + 1 / 2).re) :
      F z = P.incompleteL E d z := by
    have hRe : 2 < (z + 1 / 2).re := by simp; linarith
    have hsum := LSeriesSummable.of_re_le_re hz' hs₀
    have hPoly := rationalOmittedPolynomialSeries_eval W M (z + 1 / 2)
    have hcoeff : ((coprimeTruncation W.val.LFunction M : ArithmeticFunction ℤ) :
        ArithmeticFunction ℂ) = (↑W.val.LFunction : ArithmeticFunction ℂ) *
          ↑(rationalOmittedPolynomialSeries W M) := by
      rw [← rationalLFunction_mul_omitted W hM, ArithmeticFunction.intCoe_mul]
    have htrunc : (fun n => if n.Coprime M then (W.val.LFunction n : ℂ) else 0) =
        (↑(coprimeTruncation W.val.LFunction M) : ArithmeticFunction ℂ) := by
      funext n
      change _ = (((if n.Coprime M then W.val.LFunction n else 0) : ℤ) : ℂ)
      by_cases hn : n.Coprime M <;> simp [hn]
    have hMul := ArithmeticFunction.LSeries_mul'
      (f := (↑W.val.LFunction : ArithmeticFunction ℂ))
      (g := (↑(rationalOmittedPolynomialSeries W M) : ArithmeticFunction ℂ)) hsum hPoly.1
    unfold F
    rw [I.lFunction_eq_series W _ hRe, P.incompleteL_eq_series E d z hd hz,
      incompleteLSeries, ← hPoly.2]
    unfold WeierstrassCurve.LSeries
    rw [show (2 * I.conductor E) = M from rfl, htrunc, hcoeff, hMul]
    rfl
  let b : ℝ := max 2 s₀.re + 1
  have hb2 : 2 < ((b : ℂ) : ℂ).re := by simpa only [Complex.ofReal_re, b] using
    (lt_add_of_le_of_pos (le_max_left 2 s₀.re) (by norm_num : (0 : ℝ) < 1))
  have hbS : s₀.re < ((b : ℂ) : ℂ).re := by simpa only [Complex.ofReal_re, b] using
    (lt_add_of_le_of_pos (le_max_right 2 s₀.re) (by norm_num : (0 : ℝ) < 1))
  have hneigh : F =ᶠ[nhds (b : ℂ)] P.incompleteL E d := by
    have hh : ∀ᶠ z : ℂ in nhds (b : ℂ), 2 < z.re :=
      IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hb2
    have hh' : ∀ᶠ z : ℂ in nhds (b : ℂ), s₀.re < z.re :=
      IsOpen.mem_nhds (isOpen_lt continuous_const Complex.continuous_re) hbS
    filter_upwards [hh, hh'] with z hz hz'
    exact hEq z hz (by simp; linarith)
  have he : F = P.incompleteL E d := AnalyticOnNhd.eq_of_eventuallyEq
    (fun z _ => hF.analyticAt z) (fun z _ => (P.incompleteL_entire E d hd).analyticAt z) hneigh
  have hc := congrFun he (1 / 2 : ℂ)
  change I.lFunction W ((1 / 2 : ℂ) + 1 / 2) *
    rationalOmittedPolynomialProduct W M ((1 / 2 : ℂ) + 1 / 2) = _ at hc
  rw [show ((1 / 2 : ℂ) + 1 / 2) = 1 by norm_num] at hc
  have hval : I.lFunction W 1 = (rationalCanonicalOmittedEulerProduct W M : ℂ) *
      P.incompleteL E d (1 / 2) := by
    calc
      I.lFunction W 1 = I.lFunction W 1 *
          (rationalOmittedPolynomialProduct W M 1 * (rationalCanonicalOmittedEulerProduct W M : ℂ)) := by
        rw [rationalOmittedPolynomial_one_mul, mul_one]
      _ = _ := by rw [← hc]; ring
  change (I.lFunction W 1).re =
    rationalCanonicalOmittedEulerProduct W M * (P.incompleteL E d (1 / 2)).re
  rw [hval]
  simp [Complex.mul_re]

private theorem rationalPlacePolynomial_form (E : RationalCurve) (v : RationalEulerPlace) :
    ∃ a b : ℤ, rationalPlacePolynomial E v =
        (1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2) ∧
      |(a : ℝ)| ≤ (rationalPlacePrime v : ℝ) ^ (2 : ℕ) ∧
      |(b : ℝ)| ≤ (rationalPlacePrime v : ℝ) := by
  let R := v.adicCompletionIntegers ℚ
  let W := E.val.baseChange (v.adicCompletion ℚ)
  let q := rationalPlacePrime v
  have hq : Nat.card (IsLocalRing.ResidueField R) = q := rationalPlace_residue_card v
  have hq₂ : 2 ≤ q := (rationalPlacePrime_prime v).two_le
  have hqR : (2 : ℝ) ≤ q := by dsimp only [q]; exact_mod_cast hq₂
  unfold rationalPlacePolynomial WeierstrassCurve.localPolynomial
  split_ifs with hg hs hm
  · have : Finite (IsLocalRing.ResidueField R) :=
      Nat.finite_of_card_ne_zero (hq.symm ▸ (rationalPlacePrime_prime v).ne_zero)
    let n := Nat.card (((W.minimal R).reduction R).toAffine.Point)
    have hc := weierstrassPoint_card_bounds ((W.minimal R).reduction R)
    have hn1 : (1 : ℝ) ≤ n := by dsimp only [n]; exact_mod_cast hc.1
    have hn2' : n ≤ q ^ (2 : ℕ) + 1 := by rw [← hq]; exact hc.2
    have hn2 : (n : ℝ) ≤ (q : ℝ)^2 + 1 := by exact_mod_cast hn2'
    refine ⟨(q : ℤ) + 1 - n, q, ?_, ?_, by simp [q]⟩
    · rw [show Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) = q from hq]
    · push_cast
      exact abs_le.mpr ⟨by linarith, by nlinarith⟩
  · refine ⟨1, 0, by simp, ?_, by positivity⟩
    norm_num
    nlinarith
  · refine ⟨-1, 0, by simp [sub_eq_add_neg], ?_, by positivity⟩
    norm_num
    nlinarith
  · exact ⟨0, 0, by simp, by positivity, by positivity⟩

/-- The finite reciprocal Euler product for a fixed set of primes is bounded
uniformly in the curve on each closed right half-plane. -/
theorem norm_rationalOmittedPolynomialProduct_le_of_re_lower (E : RationalCurve) (M : ℕ)
    {a : ℝ} {z : ℂ} (hz : a ≤ z.re) :
    ‖rationalOmittedPolynomialProduct E M z‖ ≤
      ∏ v ∈ rationalOmittedPlaces M,
        (1 + (rationalPlacePrime v : ℝ) ^ 2 * (rationalPlacePrime v : ℝ) ^ (-a) +
          (rationalPlacePrime v : ℝ) * ((rationalPlacePrime v : ℝ) ^ (-a)) ^ 2) := by
  unfold rationalOmittedPolynomialProduct
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro v _
  let q : ℝ := rationalPlacePrime v
  let x : ℂ := (rationalPlacePrime v : ℂ) ^ (-z)
  have hq₁ : 1 ≤ q := by
    dsimp only [q]
    exact_mod_cast (rationalPlacePrime_prime v).one_lt.le
  have hx : ‖x‖ ≤ q ^ (-a) := by
    change ‖(q : ℂ) ^ (-z)‖ ≤ q ^ (-a)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hq₁), Complex.neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hq₁ (neg_le_neg hz)
  obtain ⟨a, b, hpoly, ha, hb⟩ := rationalPlacePolynomial_form E v
  rw [hpoly]
  change ‖(1 - Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ 2 :
    Polynomial ℤ).eval₂ (Int.castRingHom ℂ) x‖ ≤ _
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one,
    Int.coe_castRingHom]
  have ha' : ‖(a : ℂ)‖ ≤ q ^ 2 := by
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hb' : ‖(b : ℂ)‖ ≤ q := by
    rwa [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have hax := mul_le_mul ha' hx (norm_nonneg x) (by positivity : 0 ≤ q ^ (2 : ℕ))
  have hbx := mul_le_mul hb' (pow_le_pow_left₀ (norm_nonneg x) hx 2) (by positivity) (by positivity : 0 ≤ q)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    simpa only [norm_one] using add_le_add_right hax 1
  ·
    rw [norm_mul, norm_pow]
    exact hbx

/-- The bound on the closed right half-plane with boundary zero. -/
theorem norm_rationalOmittedPolynomialProduct_le (E : RationalCurve) (M : ℕ)
    {z : ℂ} (hz : 0 ≤ z.re) :
    ‖rationalOmittedPolynomialProduct E M z‖ ≤
      ∏ v ∈ rationalOmittedPlaces M,
        (1 + (rationalPlacePrime v : ℝ) ^ 2 + (rationalPlacePrime v : ℝ)) := by
  simpa using norm_rationalOmittedPolynomialProduct_le_of_re_lower E M hz

private theorem quadratic_inverse_coeff_bound (q : ℝ) (hq : 2 ≤ q) (a b : ℤ)
    (ha : |(a : ℝ)| ≤ q ^ (2 : ℕ)) (hb : |(b : ℝ)| ≤ q) (k : ℕ) :
    let P : PowerSeries ℤ := 1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ (2 : ℕ)
    |((PowerSeries.coeff k (PowerSeries.invOfUnit P 1) : ℤ) : ℝ)| ≤ (q^3 : ℝ)^k := by
  let P : PowerSeries ℤ := 1 - PowerSeries.C a * PowerSeries.X +
    PowerSeries.C b * PowerSeries.X ^ (2 : ℕ)
  let G := PowerSeries.invOfUnit P 1
  let g := fun n => PowerSeries.coeff n G
  change |(g k : ℝ)| ≤ (q^3 : ℝ)^k
  have hconst : P.constantCoeff = 1 := by simp [P]
  have hmul : P * G = 1 := PowerSeries.mul_invOfUnit _ 1 hconst
  have h0 : g 0 = 1 := by
    dsimp only [g, G]
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_invOfUnit]
    simp
  have hlin (n : ℕ) :
      PowerSeries.coeff (n + 1) (PowerSeries.C a * PowerSeries.X * G) = a * g n := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
  have hquad (n : ℕ) :
      PowerSeries.coeff (n + 2) (PowerSeries.C b * PowerSeries.X ^ (2 : ℕ) * G) = b * g n := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul]
  have hquadOne :
      PowerSeries.coeff 1 (PowerSeries.C b * PowerSeries.X ^ (2 : ℕ) * G) = 0 := by
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    simp
  have h1 : g 1 = a := by
    have h := congrArg (PowerSeries.coeff 1) hmul
    change PowerSeries.coeff 1 ((1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ (2 : ℕ)) * G) = _ at h
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, hlin 0, hquadOne, h0, mul_one,
      add_zero, PowerSeries.coeff_one] at h
    exact sub_eq_zero.mp (by simpa [g] using h)
  have hrec (n : ℕ) : g (n + 2) = a * g (n + 1) - b * g n := by
    have h := congrArg (PowerSeries.coeff (n + 2)) hmul
    change PowerSeries.coeff (n + 2) ((1 - PowerSeries.C a * PowerSeries.X +
      PowerSeries.C b * PowerSeries.X ^ (2 : ℕ)) * G) = _ at h
    simp only [add_mul, sub_mul, one_mul, map_add, map_sub, hlin (n + 1), hquad n,
      PowerSeries.coeff_one, show n + 2 ≠ 0 by omega, ite_false] at h
    change g (n + 2) - a * g (n + 1) + b * g n = 0 at h
    linarith only [h]
  have hq₀ : 0 ≤ q := zero_le_two.trans hq
  have hq₁ : 1 ≤ q := one_le_two.trans hq
  have hpows : q^5 + q ≤ q^6 := calc
    _ ≤ q^5 + q * q^4 := add_le_add le_rfl
      (le_mul_of_one_le_right hq₀ (one_le_pow₀ hq₁))
    _ = 2 * q^5 := by ring
    _ ≤ q * q^5 := mul_le_mul_of_nonneg_right hq (pow_nonneg hq₀ _)
    _ = _ := by ring
  induction k using Nat.twoStepInduction with
  | zero => simp [h0]
  | one => simpa [h1] using ha.trans (pow_right_mono₀ hq₁ (by norm_num : 2 ≤ 3))
  | more n h₀ h₁ =>
    rw [hrec, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    calc
      _ ≤ |(a : ℝ) * (g (n + 1) : ℝ)| + |(b : ℝ) * (g n : ℝ)| := by
        simpa using abs_sub_le ((a : ℝ) * (g (n + 1) : ℝ)) 0 ((b : ℝ) * (g n : ℝ))
      _ ≤ q^2 * (q^3)^ (n + 1) + q * (q^3)^n := by
        simp only [abs_mul]
        exact add_le_add
          (mul_le_mul ha h₁ (abs_nonneg _) (by positivity))
          (mul_le_mul hb h₀ (abs_nonneg _) hq₀)
      _ = (q^5 + q) * (q^3)^n := by rw [pow_succ (q^3) n]; ring
      _ ≤ q^6 * (q^3)^n := mul_le_mul_of_nonneg_right hpows (by positivity)
      _ = _ := by rw [pow_add]; ring

/-- A curve-independent cubic bound for the actual Hasse–Weil coefficients. -/
theorem norm_rationalLFunction_le_cube (E : RationalCurve) {n : ℕ} (hn : n ≠ 0) :
    ‖(E.val.LFunction n : ℂ)‖ ≤ (n : ℝ) ^ 3 := by
  rw [rationalLFunction_eulerProduct E]
  let P := fun v => (rationalPlacePolynomial E v : PowerSeries ℤ)
  let f := fun v => PowerSeries.invOfUnit (P v) 1
  let A := ArithmeticFunction.eulerProduct fun v =>
    ArithmeticFunction.ofPowerSeries (rationalPlacePrime v) (f v)
  have hf (v : RationalEulerPlace) : (f v).constantCoeff = 1 := by
    simp [f, PowerSeries.constantCoeff_invOfUnit]
  have hA : A.IsMultiplicative := ArithmeticFunction.isMultiplicative_eulerProduct _ fun v =>
    ArithmeticFunction.isMultiplicative_ofPowerSeries_of_isPrimePow _
      ⟨rationalPlacePrime v, 1, Nat.prime_iff.mp (rationalPlacePrime_prime v), by decide, pow_one _⟩
      _ (hf v)
  have hlocal (p k : ℕ) (hp : p.Prime) :
      |(A (p ^ k) : ℝ)| ≤ ((p : ℝ)^3)^k := by
    obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
    rw [← primeExpansion_coeff (rationalPlacePrime_prime v),
      primeExpansion_eulerProduct rationalPlacePrime rationalPlacePrime_prime
        rationalPlacePrime_injective f hf v]
    obtain ⟨a,b,hPoly,ha,hb⟩ := rationalPlacePolynomial_form E v
    dsimp only [f, P]
    rw [hPoly]
    push_cast
    exact quadratic_inverse_coeff_bound _ (by exact_mod_cast (rationalPlacePrime_prime v).two_le)
      a b ha hb k
  change ‖(A n : ℂ)‖ ≤ (n : ℝ) ^ 3
  rw [ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ hA hn]
  simp only [Finsupp.prod, Nat.support_factorization, Int.cast_prod, norm_prod]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, ((p : ℝ)^3)^(n.factorization p) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
      exact hlocal p _ (Nat.prime_of_mem_primeFactors hp)
    _ = (∏ p ∈ n.primeFactors, (p : ℝ)^(n.factorization p))^3 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl (fun _ _ => by rw [← pow_mul, ← pow_mul, mul_comm])
    _ = (n : ℝ)^3 := by
      congr 1
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm

theorem rationalLFunction_summable (E : RationalCurve) {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n => (E.val.LFunction n : ℂ)) s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1, fun n hn => ?_⟩
  rw [show ((4 : ℝ) - 1) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_mul]
  exact norm_rationalLFunction_le_cube E hn

/-- Restore the actual canonical omitted Euler factors at the central point. -/
theorem rational_restoreEuler {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {d : ℤ} (hd : TwistAdmissible (I.conductor E) d) :
    I.centralValue (twistAt E d) =
      rationalCanonicalOmittedEulerProduct (twistAt E d) (2 * I.conductor E) *
        P.incompleteCentral E d :=
  rational_restoreEuler_of_summable_at P E hd
    (rationalLFunction_summable (twistAt E d) (s := (5 : ℂ)) (by norm_num))

end
end AbcLFunctions
