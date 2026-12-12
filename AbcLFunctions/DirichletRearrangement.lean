import AbcLFunctions.DirichletSector
import AbcLFunctions.EulerRestoration

/-! Polynomial correction terms and the summation in the Dirichlet-character direction. -/

open scoped BigOperators Polynomial
open PowerSeries

namespace AbcLFunctions.DirichletSide

noncomputable section

private theorem squarefreeDecomposition_unique {d m : ℕ}
    (hd : Squarefree d) (hm : m ≠ 0) :
    squarefreePart (d * m ^ 2) = d ∧ squarePart (d * m ^ 2) = m := by
  have hn : d * m ^ 2 ≠ 0 := Nat.mul_ne_zero hd.ne_zero (pow_ne_zero _ hm)
  have h₁ : squarefreePart (d * m ^ 2) = d := by
    apply Nat.eq_of_factorization_eq (squarefree_squarefreePart _).ne_zero hd.ne_zero
    intro p
    rw [factorization_squarefreePart hn p,
      Nat.factorization_mul hd.ne_zero (pow_ne_zero 2 hm), Nat.factorization_pow,
      Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have hle := hd.natFactorization_le_one p
    omega
  refine ⟨h₁, Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0) ?_⟩
  have h₂ := squarefreePart_mul_squarePart (d * m ^ 2) hn
  rw [h₁] at h₂
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd.ne_zero) h₂

private theorem coprime_mul_square_iff (d m B : ℕ) :
    (d * m ^ 2).Coprime B ↔ (d * m).Coprime B := by
  rw [Nat.coprime_mul_iff_left, Nat.coprime_pow_left_iff (by decide : 0 < (2 : ℕ)),
    Nat.coprime_mul_iff_left]

/-- The summation index `(d,m)` in (2.9) can be replaced by the single index `r = d*m²`. -/
def squarefreeIndexEquiv (B : ℕ) :
    {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime B} ≃
      {r : ℕ // 0 < r ∧ r.Coprime B} where
  toFun i := ⟨i.val.1 * i.val.2 ^ 2,
    Nat.mul_pos (Nat.pos_of_ne_zero i.property.1.ne_zero) (pow_pos i.property.2.1 _),
    (coprime_mul_square_iff _ _ _).mpr i.property.2.2⟩
  invFun r := ⟨(squarefreePart r.val, squarePart r.val), squarefree_squarefreePart r.val,
    Nat.pos_of_ne_zero (squarePart_ne_zero r.val), by
      apply (coprime_mul_square_iff _ _ _).mp
      change (squarefreePart r.val * squarePart r.val ^ 2).Coprime B
      rw [squarefreePart_mul_squarePart r.val r.property.1.ne']
      exact r.property.2⟩
  left_inv i := Subtype.ext (Prod.ext
    (squarefreeDecomposition_unique i.property.1 i.property.2.1.ne').1
    (squarefreeDecomposition_unique i.property.1 i.property.2.1.ne').2)
  right_inv r := Subtype.ext (squarefreePart_mul_squarePart r.val r.property.1.ne')

/-- Reindex (2.9) by the argument of the second Dirichlet variable. -/
theorem tsum_squarefreeIndex (B : ℕ) (F : ℕ × ℕ → ℂ) :
    (∑' i : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime B}, F i.val) =
      ∑' r : {r : ℕ // 0 < r ∧ r.Coprime B}, F (squarefreePart r.val, squarePart r.val) :=
  ((squarefreeIndexEquiv B).symm.tsum_eq _).symm

private def linear {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.C a * PowerSeries.X

private def geometric {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk (fun k => a ^ k)

private def geometricSquare {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk (fun k => if 2 ∣ k then a ^ (k / 2) else 0)

private def polynomialDenominator (p α β : ℂ) : PowerSeries ℂ[X] :=
  let C := Polynomial.C (R := ℂ)
  let Y := Polynomial.X (R := ℂ)
  geometricSquare (C p ^ 2 * Y ^ 2) * geometric (C α ^ 2) * geometric (C β ^ 2) *
    geometric (C α ^ 2 * (C p * Y ^ 2)) * geometric (C β ^ 2 * (C p * Y ^ 2))

private def evenPolynomialSeries (p α β : ℂ) : PowerSeries ℂ[X] :=
  let C := Polynomial.C (R := ℂ)
  let Y := Polynomial.X (R := ℂ)
  ((1 + linear 1) * (1 + linear (C p * Y ^ 2)) * (1 + linear Y) -
      linear ((C α + C β) ^ 2 * Y) * (1 + linear (C p * Y))) *
    polynomialDenominator p α β

private def oddPolynomialSeries (p α β : ℂ) : PowerSeries ℂ[X] :=
  let C := Polynomial.C (R := ℂ)
  let Y := Polynomial.X (R := ℂ)
  PowerSeries.C (C α + C β) * (1 - linear 1 * linear (C p * Y ^ 2)) *
    polynomialDenominator p α β

/-- The coefficient `U_{p,k}` of §2.3 is a finite polynomial in the second variable. -/
def uPolynomial (p α β : ℂ) (k : ℕ) : ℂ[X] :=
  PowerSeries.coeff (k / 2) (if Even k then evenPolynomialSeries p α β else oddPolynomialSeries p α β)

@[simp]
theorem uPolynomial_zero (p α β : ℂ) : uPolynomial p α β 0 = 1 := by
  simp [uPolynomial, PowerSeries.coeff_zero_eq_constantCoeff_apply, evenPolynomialSeries, linear,
    polynomialDenominator, geometric, geometricSquare, PowerSeries.constantCoeff_mk]

private theorem map_linear {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    PowerSeries.map f (linear a) = linear (f a) := by
  simp [linear, PowerSeries.map_C, PowerSeries.map_X]

private theorem map_geometric {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    PowerSeries.map f (geometric a) = geometric (f a) := by
  ext k
  simp [geometric, PowerSeries.coeff_map]

private theorem map_geometricSquare {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (a : R) :
    PowerSeries.map f (geometricSquare a) = geometricSquare (f a) := by
  ext k
  by_cases hk : 2 ∣ k <;> simp [geometricSquare, PowerSeries.coeff_map, hk]

set_option maxHeartbeats 900000 in
/-- Specializing the polynomial recovers the exact `U` coefficient used in the reflection. -/
theorem eval_uPolynomial (p α β y : ℂ) (k : ℕ) :
    (uPolynomial p α β k).eval y = LocalFactors.uCoeff p α β y k := by
  let f := Polynomial.evalRingHom y
  have hfC (a : ℂ) : f (Polynomial.C a) = a := Polynomial.eval_C
  have hfX : f Polynomial.X = y := Polynomial.eval_X
  unfold uPolynomial LocalFactors.uCoeff
  change f (PowerSeries.coeff _ _) = _
  rw [← PowerSeries.coeff_map]
  by_cases hk : Even k
  · simp only [hk, ite_true, evenPolynomialSeries, polynomialDenominator, map_mul, map_add,
      map_sub, map_one, map_linear, map_geometric, map_geometricSquare, map_pow, hfC, hfX]
    rfl
  · simp only [hk, ite_false, oddPolynomialSeries, polynomialDenominator, map_mul, map_add,
      map_sub, map_one, map_linear, map_geometric, map_geometricSquare, map_pow, PowerSeries.map_C,
      hfC, hfX]
    rw [← map_add (PowerSeries.C (R := ℂ))]
    rfl

private theorem polynomialEuler_eval {p : ℕ} (hp : p.Prime) (P : ℂ[X]) (w : ℂ) :
    let A := ArithmeticFunction.ofPowerSeries p (P : PowerSeries ℂ)
    LSeriesSummable A w ∧ LSeries A w = P.eval ((p : ℂ) ^ (-w)) := by
  classical
  let A := ArithmeticFunction.ofPowerSeries p (P : PowerSeries ℂ)
  let T := (Finset.range (P.natDegree + 1)).image (fun k => p ^ k)
  have hzero : ∀ n ∉ T, LSeries.term A w n = 0 := by
    intro n hn
    have hA : A n = 0 := by
      by_cases h : ∃ k, p ^ k = n
      · obtain ⟨k, rfl⟩ := h
        have hdeg : P.natDegree < k := by
          by_contra! hle
          exact hn (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩)
        change ArithmeticFunction.ofPowerSeries p (P : PowerSeries ℂ) (p ^ k) = 0
        rw [ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt, Polynomial.coeff_coe]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
      · dsimp only [A]
        rw [ArithmeticFunction.ofPowerSeries_apply hp.one_lt, Function.extend_apply' _ _ _ h]
        rfl
    simp [LSeries.term, hA]
  refine ⟨(hasSum_sum_of_ne_finset_zero hzero).summable, ?_⟩
  change LSeries A w = _
  unfold LSeries
  rw [tsum_eq_sum hzero, Finset.sum_image (Nat.pow_right_injective hp.one_lt).injOn,
    Polynomial.eval_eq_sum_range]
  apply Finset.sum_congr rfl
  intro k _
  rw [LSeries.term_of_ne_zero (pow_ne_zero _ hp.ne_zero)]
  simp only [A, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt, Polynomial.coeff_coe,
    Nat.cast_pow, div_eq_mul_inv]
  rw [← Complex.natCast_cpow_natCast_mul, ← Complex.cpow_neg, ← mul_neg, Complex.cpow_nat_mul]

/-- Evaluating a finite product of Euler polynomials gives an absolutely convergent
Dirichlet series everywhere. -/
theorem polynomialEulerProduct_eval (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (F : ℕ → ℂ[X]) (w : ℂ) :
    let A := ∏ p ∈ S, ArithmeticFunction.ofPowerSeries p (F p : PowerSeries ℂ)
    LSeriesSummable A w ∧ LSeries A w = ∏ p ∈ S, (F p).eval ((p : ℂ) ^ (-w)) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hOne : ((1 : ArithmeticFunction ℂ) : ℕ → ℂ) = LSeries.delta := by
      funext k
      by_cases hk : k = 1 <;> simp [LSeries.delta, hk]
    rw [hOne, LSeries_delta]
    exact ⟨(hasSum_sum_of_ne_finset_zero (s := ({1} : Finset ℕ)) (by
      intro k hk
      rw [LSeries.term_delta, ite_eq_right (by simpa using hk)])).summable, rfl⟩
  | insert p S hp ih =>
    have h₁ := polynomialEuler_eval (hS p (Finset.mem_insert_self _ _)) (F p) w
    have h₂ := ih (fun r hr => hS r (Finset.mem_insert_of_mem hr))
    dsimp only at h₁ h₂
    simp only [Finset.prod_insert hp]
    exact ⟨ArithmeticFunction.LSeriesSummable_mul h₁.1 h₂.1,
      (ArithmeticFunction.LSeries_mul' h₁.1 h₂.1).trans (congrArg₂ (· * ·) h₁.2 h₂.2)⟩

/-- The arithmetic function built from the finite row-correction polynomials and their signs. -/
def wCorrectionCoefficients {m : ℕ} (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m)
    (n : ℕ) : ArithmeticFunction ℂ :=
  ∏ p ∈ n.primeFactors, ArithmeticFunction.ofPowerSeries p
    (((uPolynomial p (α p) (β p) (n.factorization p)).comp
      (Polynomial.C (sectorSign ψ n p) * Polynomial.X) : ℂ[X]) : PowerSeries ℂ)

theorem wCorrectionCoefficients_eval {m : ℕ} (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m)
    (n : ℕ) (w : ℂ) :
    LSeriesSummable (wCorrectionCoefficients α β ψ n) w ∧
      LSeries (wCorrectionCoefficients α β ψ n) w = wCorrection α β ψ n w := by
  have h := polynomialEulerProduct_eval n.primeFactors
    (fun _ hp => Nat.prime_of_mem_primeFactors hp)
    (fun p => (uPolynomial p (α p) (β p) (n.factorization p)).comp
      (Polynomial.C (sectorSign ψ n p) * Polynomial.X)) w
  exact ⟨h.1, h.2.trans (by
    unfold wCorrection
    apply Finset.prod_congr rfl
    intro p _
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      eval_uPolynomial])⟩

/-- Dirichlet convolution of the incomplete character with the finite correction at fixed `n`. -/
def wRowCoefficients {m q B : ℕ} (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m)
    (χ : DirichletCharacter ℂ q) (n : ℕ) : ArithmeticFunction ℂ :=
  toArithmeticFunction (fun r : ℕ => (DirichletCharacter.changeLevel (dvd_mul_right q B) χ) r) *
    wCorrectionCoefficients α β ψ n

/-- The Dirichlet series of the fixed-`n` convolution is the incomplete Dirichlet
L-function times exactly the correction appearing in (2.10). -/
theorem wRowCoefficients_eval {m q B : ℕ} [NeZero q] [NeZero B]
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q)
    (n : ℕ) {w : ℂ} (hw : 1 < w.re) :
    LSeriesSummable (wRowCoefficients α β ψ (B := B) χ n) w ∧
      LSeries (wRowCoefficients α β ψ (B := B) χ n) w =
        incompleteL χ B.primeFactors w * wCorrection α β ψ n w := by
  let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
  let A := toArithmeticFunction (fun r : ℕ => η r)
  have hη : LSeriesSummable (fun r : ℕ => η r) w := η.LSeriesSummable_of_one_lt_re hw
  have hA : LSeriesSummable A w :=
    (LSeriesSummable_congr w fun hr => η.apply_eq_toArithmeticFunction_apply hr).mp hη
  have hAw : LSeries A w = incompleteL χ B.primeFactors w := by
    rw [incompleteL_eq_changeLevel χ (fun h => by simp [h] at hw),
      DirichletCharacter.LFunction_eq_LSeries _ hw]
    exact LSeries_congr (fun hr => (η.apply_eq_toArithmeticFunction_apply hr).symm) w
  have hU := wCorrectionCoefficients_eval α β ψ n w
  have hprod := ArithmeticFunction.LSeries_mul' hA hU.1
  exact ⟨ArithmeticFunction.LSeriesSummable_mul hA hU.1,
    hprod.trans (congrArg₂ (· * ·) hAw hU.2)⟩

private theorem primeExpansion_ofPowerSeries_constant {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (f : PowerSeries ℂ) :
    primeExpansion hp (ArithmeticFunction.ofPowerSeries q f) =
      PowerSeries.C f.constantCoeff := by
  ext k
  rw [primeExpansion_coeff]
  cases k with
  | zero => simp [ArithmeticFunction.ofPowerSeries_apply_one]
  | succ k =>
    rw [ArithmeticFunction.ofPowerSeries_apply hq.one_lt, Function.extend_apply']
    · simp
    · rintro ⟨j, hj⟩
      have hj0 : j ≠ 0 := fun hj0 =>
        (one_lt_pow' hp.one_lt k.succ_ne_zero).ne' (by simpa [hj0] using hj.symm)
      have hqp : q ∣ p := hq.dvd_of_dvd_pow (hj ▸ dvd_pow_self q hj0)
      exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm

/-- At a prime `p`, the row is the product of the geometric factor for the incomplete
character and the corresponding power series of the signed local polynomial. The other
correction polynomials enter through their constant terms, which may vanish. -/
theorem wRowCoefficients_primeExpansion {m q B : ℕ}
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q)
    (n : ℕ) {p : ℕ} (hp : p.Prime) :
    let F := fun r : ℕ => (uPolynomial r (α r) (β r) (n.factorization r)).comp
      (Polynomial.C (sectorSign ψ n r) * Polynomial.X)
    let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
    primeExpansion hp (wRowCoefficients α β ψ (B := B) χ n) =
      PowerSeries.mk (fun j => η (p : ZMod (q * B)) ^ j) *
        ∏ r ∈ n.primeFactors, (if r = p then (F r : PowerSeries ℂ)
          else PowerSeries.C (F r).constantCoeff) := by
  let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
  let F := fun r : ℕ => (uPolynomial r (α r) (β r) (n.factorization r)).comp
    (Polynomial.C (sectorSign ψ n r) * Polynomial.X)
  have hη : primeExpansion hp (toArithmeticFunction fun r : ℕ => η r) =
      PowerSeries.mk (fun j => η (p : ZMod (q * B)) ^ j) := by
    ext j
    rw [primeExpansion_coeff, PowerSeries.coeff_mk,
      ← η.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hp.ne_zero), Nat.cast_pow, map_pow]
  change primeExpansion hp (toArithmeticFunction (fun r : ℕ => η r) *
    (∏ r ∈ n.primeFactors, ArithmeticFunction.ofPowerSeries r (F r : PowerSeries ℂ))) = _
  rw [map_mul, hη, map_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro r hr
  by_cases he : r = p
  · subst r
    simp [primeExpansion_ofPowerSeries, F]
  · rw [ite_eq_right he,
      primeExpansion_ofPowerSeries_constant hp (Nat.prime_of_mem_primeFactors hr) (Ne.symm he),
      Polynomial.constantCoeff_coe]
    rfl

set_option maxHeartbeats 600000 in
/-- Given the coefficient match for the input expansion and absolute convergence of its
double sum, summing in the `r` variable gives (2.10). -/
theorem tsum_eq_wSectorSeries {m B : ℕ} [NeZero B]
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ)
    (hq : ∀ n, NeZero (q n)) (χ : ∀ n, DirichletCharacter ℂ (q n)) (c : ℕ → ℂ)
    (H : ℕ → ℕ → ℂ) (s : ℂ) {w : ℂ} (hw : 1 < w.re)
    (hH : ∀ n r, r ≠ 0 → H n r = c n * (wRowCoefficients α β ψ (B := B) (χ n) n) r)
    (hSum : Summable (fun (z : ℕ × ℕ) =>
      (z.1 : ℂ) ^ (-s) * LSeries.term (H z.1) w z.2)) :
    (∑' r : ℕ, ∑' n : ℕ, (n : ℂ) ^ (-s) * LSeries.term (H n) w r) =
      ∑' n : ℕ, @wSectorTerm m (q n) (hq n) α β ψ (χ n) B.primeFactors (c n) n s w := by
  have hswap : (∑' r : ℕ, ∑' n : ℕ, (n : ℂ) ^ (-s) * LSeries.term (H n) w r) =
      ∑' n : ℕ, ∑' r : ℕ, (n : ℂ) ^ (-s) * LSeries.term (H n) w r := by
    exact Summable.tsum_comm (f := fun n r : ℕ => (n : ℂ) ^ (-s) * LSeries.term (H n) w r) hSum
  rw [hswap]
  apply tsum_congr
  intro n
  have hEval := @wRowCoefficients_eval m (q n) B (hq n) _ α β ψ (χ n) n w hw
  have hterm (r : ℕ) :
      LSeries.term (H n) w r = c n * LSeries.term (wRowCoefficients α β ψ (B := B) (χ n) n) w r := by
    by_cases hr : r = 0
    · simp [hr]
    · rw [LSeries.term_of_ne_zero hr, LSeries.term_of_ne_zero hr, hH n r hr, mul_div_assoc]
  simp_rw [hterm, ← mul_assoc]
  rw [tsum_mul_left]
  change ((n : ℂ) ^ (-s) * c n) * LSeries (wRowCoefficients α β ψ (B := B) (χ n) n) w = _
  rw [hEval.2]
  unfold wSectorTerm
  ring

end

end AbcLFunctions.DirichletSide
