import AbcLFunctions.DirichletCharacterFE
import AbcLFunctions.LocalFactors
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! The terms of (2.10) and their (w)-reflection. -/

open Complex
open scoped BigOperators

namespace AbcLFunctions.DirichletSide

noncomputable section

/-- The squarefree part of a positive integer. -/
def squarefreePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p % 2)

/-- The square root of the maximal square divisor. -/
def squarePart (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)

theorem squarefree_squarefreePart (n : ℕ) : Squarefree (squarefreePart n) := by
  apply (Nat.squarefree_prod_primeFactors n).squarefree_of_dvd
  unfold squarefreePart
  apply Finset.prod_dvd_prod_of_dvd
  intro p _
  rcases Nat.mod_two_eq_zero_or_one (n.factorization p) with h | h
  · simp [h]
  · simp [h]

theorem squarePart_ne_zero (n : ℕ) : squarePart n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero

theorem squarefreePart_mul_squarePart (n : ℕ) (hn : n ≠ 0) :
    squarefreePart n * squarePart n ^ 2 = n := by
  unfold squarefreePart squarePart
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p _
      rw [← pow_mul, ← pow_add,
        show n.factorization p % 2 + n.factorization p / 2 * 2 = n.factorization p by omega]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem squarefreePart_dvd (n : ℕ) (hn : n ≠ 0) : squarefreePart n ∣ n :=
  ⟨squarePart n ^ 2, (squarefreePart_mul_squarePart n hn).symm⟩

theorem factorization_squarefreePart {n : ℕ} (hn : n ≠ 0) (p : ℕ) :
    (squarefreePart n).factorization p = n.factorization p % 2 := by
  have he := congrArg (fun r : ℕ => r.factorization p) (squarefreePart_mul_squarePart n hn)
  simp only [Nat.factorization_mul (squarefree_squarefreePart n).ne_zero
      (pow_ne_zero _ (squarePart_ne_zero n)), Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, nsmul_eq_mul] at he
  have hle := (squarefree_squarefreePart n).natFactorization_le_one p
  omega

/-- The exact cancellation of the squarefree and square-part conductor powers from §2.3. -/
theorem squarePart_cpow_combine (n : ℕ) (hn : n ≠ 0) (w : ℂ) :
    (squarefreePart n : ℂ) ^ ((1 / 2 : ℂ) - w) *
      (squarePart n : ℂ) ^ (1 - 2 * w) = (n : ℂ) ^ ((1 / 2 : ℂ) - w) := by
  have hs : (squarePart n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (squarePart_ne_zero n)
  have hSquare : ((squarePart n ^ (2 : ℕ) : ℕ) : ℂ) ^ ((1 / 2 : ℂ) - w) =
      (squarePart n : ℂ) ^ (1 - 2 * w) := by
    rw [pow_two, Nat.cast_mul, natCast_mul_natCast_cpow, ← cpow_add _ _ hs]
    congr 1
    ring
  rw [← hSquare, ← natCast_mul_natCast_cpow, ← Nat.cast_mul, squarefreePart_mul_squarePart n hn]

variable {m : ℕ}

/-- The sign (e_p) in the local factor of (2.10). -/
def sectorSign (ψ : DirichletCharacter ℂ m) (n p : ℕ) : ℂ :=
  ψ (p : ZMod m) * (jacobiSym (p : ℤ) (n / p ^ n.factorization p) : ℂ)

/-- In a row where the exponent of `p` is even, its unit sign is precisely the
value of the character times the Jacobi character of the squarefree part. -/
theorem sectorSign_of_even_factorization (ψ : DirichletCharacter ℂ m)
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpar : Even (n.factorization p)) :
    sectorSign ψ n p = ψ (p : ZMod m) * (jacobiSym (p : ℤ) (squarefreePart n) : ℂ) := by
  let a := squarePart n
  let j := a.factorization p
  let b := a / p ^ j
  have ha : a ≠ 0 := squarePart_ne_zero n
  have hb : b ≠ 0 := (Nat.ordCompl_pos p ha).ne'
  have hfac0 : (squarefreePart n).factorization p = 0 := by
    rw [factorization_squarefreePart hn p, Nat.even_iff.mp hpar]
  have hmul := congrArg (fun r : ℕ => r.factorization p) (squarefreePart_mul_squarePart n hn)
  change (squarefreePart n * a ^ 2).factorization p = n.factorization p at hmul
  simp only [Nat.factorization_mul (squarefree_squarefreePart n).ne_zero (pow_ne_zero 2 ha),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul, hfac0, zero_add] at hmul
  have hfb : n.factorization p = 2 * j := hmul.symm
  have ha' : p ^ j * b = a := Nat.ordProj_mul_ordCompl_eq_self a p
  have hn' : n = p ^ n.factorization p * (squarefreePart n * b ^ 2) := by
    calc
      n = squarefreePart n * a ^ 2 := (squarefreePart_mul_squarePart n hn).symm
      _ = squarefreePart n * (p ^ j * b) ^ 2 := by rw [ha']
      _ = _ := by rw [mul_pow, hfb, mul_comm 2 j, pow_mul (m := j)]; ac_rfl
  have hdiv : n / p ^ n.factorization p = squarefreePart n * b ^ 2 := by
    calc
      _ = p ^ n.factorization p * (squarefreePart n * b ^ 2) / p ^ n.factorization p :=
        congrArg (· / p ^ n.factorization p) hn'
      _ = _ := Nat.mul_div_cancel_left _ (pow_pos hp.pos _)
  have hcop : (p : ℤ).gcd b = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp ha)
  rw [sectorSign, hdiv, jacobiSym.mul_right' (p : ℤ) (squarefree_squarefreePart n).ne_zero
    (pow_ne_zero 2 hb), jacobiSym.pow_right, jacobiSym.sq_one hcop, mul_one]

/-- At odd valuation the squarefree-part character is ramified at the given prime. -/
theorem jacobiSym_squarefreePart_eq_zero_of_odd_factorization {n p : ℕ}
    (hn : n ≠ 0) (hp : p.Prime) (hpar : Odd (n.factorization p)) :
    jacobiSym (p : ℤ) (squarefreePart n) = 0 := by
  apply jacobiSym.eq_zero_iff.mpr
  refine ⟨(squarefree_squarefreePart n).ne_zero, ?_⟩
  rw [Int.gcd_natCast_natCast]
  change ¬p.Coprime (squarefreePart n)
  rw [hp.coprime_iff_not_dvd, not_not]
  rw [hp.dvd_iff_one_le_factorization (squarefree_squarefreePart n).ne_zero,
    factorization_squarefreePart hn p, Nat.odd_iff.mp hpar]

theorem sectorSign_sq (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic)
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpc : p.Coprime m) :
    sectorSign ψ n p ^ (2 : ℕ) = 1 := by
  have hunit : IsUnit (p : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hpc
  have hψ2 : ψ (p : ZMod m) ^ (2 : ℕ) = 1 := by
    rw [← ψ.pow_apply' (by decide : (2 : ℕ) ≠ 0), hψ.sq_eq_one, MulChar.one_apply hunit]
  have hcompl : ¬ p ∣ n / p ^ n.factorization p := Nat.not_dvd_ordCompl hp hn
  have hgcd : (p : ℤ).gcd (n / p ^ n.factorization p : ℕ) = 1 := by
    simpa only [Int.gcd_natCast_natCast] using hp.coprime_iff_not_dvd.mpr hcompl
  have hJ : (jacobiSym (p : ℤ) (n / p ^ n.factorization p) : ℂ) ^ (2 : ℕ) = 1 := by
    exact_mod_cast jacobiSym.sq_one hgcd
  rw [sectorSign, mul_pow, hψ2, hJ, one_mul]

/-- The correction product (U_n(w;psi)) of (2.10). -/
def wCorrection (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (n : ℕ) (w : ℂ) : ℂ :=
  ∏ p ∈ n.primeFactors, LocalFactors.uCoeff (p : ℂ) (α p) (β p)
    (sectorSign ψ n p * (p : ℂ) ^ (-w)) (n.factorization p)

/-- Equation (2.11) with the correction factors of (2.10) and their actual signs. -/
theorem wCorrection_reflect (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic)
    {n : ℕ} (hn : n ≠ 0) (hcop : n.Coprime m) (w : ℂ) :
    wCorrection α β ψ n w = (squarePart n : ℂ) ^ (1 - 2 * w) * wCorrection α β ψ n (1 - w) := by
  exact LocalFactors.uProduct_functionalEquation n.primeFactors α β (sectorSign ψ n)
    n.factorization w (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (fun p hp => sectorSign_sq ψ hψ hn (Nat.prime_of_mem_primeFactors hp)
      (hcop.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)))

variable {q : ℕ} [NeZero q]

/-- The `n`th summand of the (w)-side expansion with its complex coefficient. -/
def wSectorTerm (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (c : ℂ) (n : ℕ) (s w : ℂ) : ℂ :=
  c * incompleteL χ S w * wCorrection α β ψ n w * (n : ℂ) ^ (-s)

/-- Combining the primitive Dirichlet functional equation with (2.11) makes the
summand transform under (b(s,w)=(s+w-	frac12,1-w)). -/
theorem wSectorTerm_reflect (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic)
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℂ) {n Q : ℕ}
    (hn : n ≠ 0) (hcop : n.Coprime m) (hcond : q = Q * squarefreePart n)
    (s : ℂ) {w : ℂ} (hw₀ : 0 < w.re) (hw₁ : w.re < 1) :
    wSectorTerm α β ψ χ S c n s w = reflectionMultiplier χ S Q w *
      wSectorTerm α β ψ χ S c n (s + w - 1 / 2) (1 - w) := by
  unfold wSectorTerm
  rw [incompleteL_reflect χ hχ hquad S hS hcond hw₀ hw₁, wCorrection_reflect α β ψ hψ hn hcop]
  have hpower : (n : ℂ) ^ ((1 / 2 : ℂ) - w) * (n : ℂ) ^ (-s) =
      (n : ℂ) ^ (-(s + w - 1 / 2)) := by
    rw [← cpow_add _ _ (Nat.cast_ne_zero.mpr hn)]
    congr 1
    ring
  linear_combination
    c * reflectionMultiplier χ S Q w * incompleteL χ S (1 - w) *
      wCorrection α β ψ n (1 - w) *
      ((n : ℂ) ^ (-s) * squarePart_cpow_combine n hn w + hpower)

end

end AbcLFunctions.DirichletSide
