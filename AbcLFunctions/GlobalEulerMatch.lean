import AbcLFunctions.BivariateEulerMatch

/-! Evaluation of finite Euler modifications, including polynomials with vanishing constant term. -/

namespace AbcLFunctions

open ArithmeticFunction PowerSeries
open scoped BigOperators

noncomputable section

variable {R : Type*} [CommRing R]

/-- Substituting a scalar multiple of the variable before coercing a polynomial to
a power series gives the rescaled power series. -/
theorem rescale_polynomial (f : Polynomial R) (e : R) :
    rescale e (f : PowerSeries R) =
      ((f.comp (Polynomial.C e * Polynomial.X) : Polynomial R) : PowerSeries R) := by
  ext j
  rw [coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.comp_C_mul_X_coeff,
    mul_comm]

/-- The coefficient in a finite convolution of prime-power factors is zero outside
the declared prime set. Inside the set it is the product of local coefficients.
The local constant terms need not be units. -/
theorem finiteEuler_apply (S : Finset ℕ) (F : ℕ → PowerSeries R)
    (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (∏ p ∈ S, ofPowerSeries p (F p)) n =
      if n.primeFactors ⊆ S then ∏ p ∈ S, coeff (n.factorization p) (F p) else 0 := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    by_cases h : n = 1
    · subst n
      simp
    · have hs : ¬ n.primeFactors ⊆ ∅ := by
        simpa [Finset.subset_empty, Nat.primeFactors_eq_empty, hn] using h
      simp [ArithmeticFunction.one_apply_ne h, hs]
  | insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hSt : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    let k := n.factorization p
    let t := p ^ k
    let b := n / t
    have hb : b ≠ 0 := (Nat.ordCompl_pos p hn).ne'
    have htb : t * b = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hmem : (t, b) ∈ n.divisorsAntidiagonal := Nat.mem_divisorsAntidiagonal.mpr ⟨htb, hn⟩
    rw [Finset.prod_insert hpS, ArithmeticFunction.mul_apply,
      Finset.sum_eq_single_of_mem (t,b) hmem]
    · rw [show ofPowerSeries p (F p) t = coeff k (F p) from
        ofPowerSeries_apply_pow hp.one_lt (F p) k, ih hSt hb]
      have hpf : b.primeFactors = n.primeFactors.erase p := by
        rw [← Nat.support_factorization]
        change (n / p ^ n.factorization p).factorization.support = _
        rw [Nat.factorization_ordCompl, Finsupp.support_erase, Nat.support_factorization]
      have hsub : b.primeFactors ⊆ S ↔ n.primeFactors ⊆ insert p S := by
        rw [hpf]
        constructor
        · intro h q hq
          rcases eq_or_ne q p with rfl | hne
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨hne, hq⟩))
        · intro h q hq
          exact (Finset.mem_insert.mp (h (Finset.mem_of_mem_erase hq))).resolve_left
            (Finset.ne_of_mem_erase hq)
      by_cases hs : n.primeFactors ⊆ insert p S
      · rw [ite_eq_left (hsub.mpr hs), ite_eq_left hs, Finset.prod_insert hpS]
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        change coeff ((n / p ^ n.factorization p).factorization q) (F q) = _
        have hqp : q ≠ p := fun h => hpS (h ▸ hq)
        rw [Nat.factorization_ordCompl, Finsupp.erase_ne hqp]
      · rw [ite_eq_right (fun h => hs (hsub.mp h)), ite_eq_right hs, mul_zero]
    · rintro ⟨a,c⟩ hac hne
      obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hac
      have hc : c ≠ 0 := fun hh => hn (by simpa [hh] using hprod.symm)
      rw [ih hSt hc]
      by_cases hcs : c.primeFactors ⊆ S
      · by_cases ha : ∃ j, p ^ j = a
        · obtain ⟨j,rfl⟩ := ha
          have hpc : ¬ p ∣ c := fun hdvd => hpS (hcs (hp.mem_primeFactors hdvd hc))
          have heq : b = c := by
            change n / p ^ n.factorization p = c
            rw [← hprod]
            exact Nat.ordCompl_pow_mul_of_not_dvd j hp hpc
          have hac' : p ^ j * c = t * c := hprod.trans (by simpa only [heq] using htb.symm)
          exact (hne (Prod.ext (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hc) hac')
            heq.symm)).elim
        · have hzero : ofPowerSeries p (F p) a = 0 := by
            rw [ofPowerSeries_apply hp.one_lt, Function.extend_apply' _ _ _ ha]
            rfl
          simp [hzero]
      · simp [hcs]

/-- A multiplicative arithmetic function acted on by finitely many correction
factors can be evaluated locally on the union of the correction and argument
prime sets. This allows zero constants in the correction polynomials. -/
theorem mul_finiteEuler_apply (A : ArithmeticFunction R) (hA : A.IsMultiplicative)
    (S : Finset ℕ) (F : ℕ → PowerSeries R) (hS : ∀ p ∈ S, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    (A * ∏ p ∈ S, ofPowerSeries p (F p)) n =
      ∏ p ∈ S ∪ n.primeFactors, coeff (n.factorization p)
        (PowerSeries.mk (fun k => A (p ^ k)) * if p ∈ S then F p else 1) := by
  classical
  let T := S ∪ n.primeFactors
  let P (p : ℕ) := PowerSeries.mk (fun k => A (p ^ k))
  let Q (p : ℕ) : PowerSeries R := if p ∈ S then F p else 1
  let C := ∏ p ∈ T, ofPowerSeries p (P p)
  let B := ∏ p ∈ S, ofPowerSeries p (F p)
  have hT : ∀ p ∈ T, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact hS p h
    · exact Nat.prime_of_mem_primeFactors h
  have hreplace (a : ℕ) (ha : a ∣ n) : A a = C a := by
    have ha₀ : a ≠ 0 := by
      rintro rfl
      exact hn (zero_dvd_iff.mp ha)
    have hs : a.primeFactors ⊆ T :=
      (Nat.primeFactors_mono ha hn).trans Finset.subset_union_right
    change A a = (∏ p ∈ T, ofPowerSeries p (P p)) a
    rw [finiteEuler_apply T P hT ha₀, ite_eq_left hs, hA.multiplicative_factorization A ha₀]
    simp only [P, PowerSeries.coeff_mk]
    apply Finset.prod_subset hs
    intro p _ hp
    have hk : a.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hp
      exact hp
    simp [hk, hA.map_one]
  have hfilter : T.filter (· ∈ S) = S := by
    ext p
    simp [T]
  have hB : B = ∏ p ∈ T, ofPowerSeries p (Q p) := by
    change (∏ p ∈ S, ofPowerSeries p (F p)) = _
    rw [← hfilter, Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro p _
    by_cases hp : p ∈ S <;> simp [Q, hp]
  change (A * B) n = _
  calc
    _ = (C * B) n := by
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      rintro ⟨a,b⟩ hab
      rw [hreplace a ⟨b, (Nat.mem_divisorsAntidiagonal.mp hab).1.symm⟩]
    _ = (∏ p ∈ T, ofPowerSeries p (P p * Q p)) n := by
      rw [hB]
      simp only [map_mul, Finset.prod_mul_distrib, C]
    _ = _ := by
      rw [finiteEuler_apply T (fun p => P p * Q p) hT hn,
        ite_eq_left (show n.primeFactors ⊆ T from Finset.subset_union_right)]

private theorem ordCompl_eq_prod_erase (n p : ℕ) (S : Finset ℕ)
    (hn : n ≠ 0) (hS : n.primeFactors ⊆ S) :
    n / p ^ n.factorization p = ∏ q ∈ S.erase p, q ^ n.factorization q := by
  classical
  have hs : (n / p ^ n.factorization p).primeFactors = n.primeFactors.erase p := by
    rw [← Nat.support_factorization, Nat.factorization_ordCompl, Finsupp.support_erase,
      Nat.support_factorization]
  calc
    _ = ∏ q ∈ n.primeFactors.erase p, q ^ (n / p ^ n.factorization p).factorization q := by
      rw [← hs]
      exact Nat.prod_primeFactors_pow_factorization (Nat.ordCompl_pos p hn).ne'
    _ = ∏ q ∈ n.primeFactors.erase p, q ^ n.factorization q := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Finset.ne_of_mem_erase hq)]
    _ = _ := by
      apply Finset.prod_subset (Finset.erase_subset_erase _ hS)
      intro q hq hq'
      have hqn : q ∉ n.primeFactors :=
        fun hmem => hq' (Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hq, hmem⟩)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hqn
      rw [hqn, pow_zero]

private theorem jacobiSym_prod_num (S : Finset ℕ) (f : ℕ → ℤ) (p : ℕ) :
    jacobiSym (∏ q ∈ S, f q) p = ∏ q ∈ S, jacobiSym (f q) p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert q S hq ih =>
    rw [Finset.prod_insert hq, Finset.prod_insert hq, jacobiSym.mul_left, ih]

private theorem jacobiSym_prod_den (S : Finset ℕ) (f : ℕ → ℕ) (q : ℤ)
    (hn : ∀ p ∈ S, f p ≠ 0) :
    jacobiSym q (∏ p ∈ S, f p) = ∏ p ∈ S, jacobiSym q (f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hp' : f p ≠ 0 := hn p (Finset.mem_insert_self p S)
    have hS : ∀ a ∈ S, f a ≠ 0 := fun a ha => hn a (Finset.mem_insert_of_mem ha)
    rw [Finset.prod_insert hp, Finset.prod_insert hp,
      jacobiSym.mul_right' q hp' (Finset.prod_ne_zero_iff.mpr hS), ih hS]

/-- The two rearrangements of the Jacobi cross factors use the same ordered
distinct pairs of primes. The argument allows primes occurring in both numbers. -/
theorem jacobi_cross_products (n r : ℕ) (S : Finset ℕ) (hn : n ≠ 0) (hr : r ≠ 0)
    (hSn : n.primeFactors ⊆ S) (hSr : r.primeFactors ⊆ S)
    (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p ^ n.factorization p) =
      ∏ q ∈ S, jacobiSym (q : ℤ) (n / q ^ n.factorization q) ^ r.factorization q := by
  classical
  let d (p q : ℕ) : ℤ :=
    if p = q then 1 else jacobiSym (q : ℤ) p ^ (n.factorization p * r.factorization q)
  calc
    _ = ∏ p ∈ S, ∏ q ∈ S, d p q := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [ordCompl_eq_prod_erase r p S hr hSr, Nat.cast_prod, jacobiSym_prod_num,
        ← Finset.prod_pow]
      calc
        _ = ∏ q ∈ S.erase p, d p q := by
          apply Finset.prod_congr rfl
          intro q hq
          simp [d, (Finset.ne_of_mem_erase hq).symm, Nat.cast_pow, jacobiSym.pow_left,
            ← pow_mul, Nat.mul_comm]
        _ = _ := by
          simpa only [d, ite_eq_left rfl, mul_one] using
            Finset.prod_erase_mul S (d p) hp
    _ = ∏ q ∈ S, ∏ p ∈ S, d p q := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro q hq
      rw [ordCompl_eq_prod_erase n q S hn hSn,
        jacobiSym_prod_den (S.erase q) _ _ (fun p hp =>
          pow_ne_zero _ (hS p (Finset.mem_of_mem_erase hp)).ne_zero), ← Finset.prod_pow]
      calc
        _ = ∏ p ∈ S.erase q, d p q := by
          symm
          simpa only [d, ite_eq_left rfl, mul_one] using
            Finset.prod_erase_mul S (fun p => d p q) hq
        _ = _ := by
          apply Finset.prod_congr rfl
          intro p hp
          simp [d, Finset.ne_of_mem_erase hp, jacobiSym.pow_right, ← pow_mul]

namespace DirichletSide

private theorem jacobiSym_zmod_val (a d : ℕ) :
    jacobiSym ((a : ZMod d).val : ℤ) d = jacobiSym (a : ℤ) d := by
  rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

/-- The Dirichlet character associated to the Jacobi symbol with fixed denominator. -/
noncomputable def jacobiDirichletCharacter (d : ℕ) [NeZero d] : DirichletCharacter ℂ d where
  toFun a := (jacobiSym (a.val : ℤ) d : ℂ)
  map_one' := by
    rw [← Nat.cast_one (R := ZMod d), jacobiSym_zmod_val, Nat.cast_one,
      jacobiSym.one_left, Int.cast_one]
  map_mul' a b := by
    rw [ZMod.val_mul, Int.natCast_mod, ← jacobiSym.mod_left, Nat.cast_mul,
      jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' a ha := by
    have hcop : ¬a.val.Coprime d := fun h => ha (by
      simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime a.val d).mpr h)
    have hj : jacobiSym (a.val : ℤ) d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
      simpa only [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using hcop)
    rw [hj, Int.cast_zero]

@[simp]
theorem jacobiDirichletCharacter_apply_natCast (d a : ℕ) [NeZero d] :
    jacobiDirichletCharacter d (a : ZMod d) = (jacobiSym (a : ℤ) d : ℂ) := by
  change (jacobiSym ((a : ZMod d).val : ℤ) d : ℂ) = _
  rw [jacobiSym_zmod_val]

noncomputable def rowJacobiCharacter {m : ℕ} (ψ : DirichletCharacter ℂ m) (n : ℕ) :
    DirichletCharacter ℂ (m * squarefreePart n) :=
  letI : NeZero (squarefreePart n) := ⟨(squarefree_squarefreePart n).ne_zero⟩
  DirichletCharacter.changeLevel (dvd_mul_right m (squarefreePart n)) ψ *
    DirichletCharacter.changeLevel (dvd_mul_left (squarefreePart n) m)
      (jacobiDirichletCharacter (squarefreePart n))

theorem rowJacobiCharacter_changeLevel_apply {m B : ℕ} (ψ : DirichletCharacter ℂ m)
    (n p : ℕ) (hpB : p.Coprime B) :
    (DirichletCharacter.changeLevel (dvd_mul_right (m * squarefreePart n) B)
      (rowJacobiCharacter ψ n)) (p : ZMod ((m * squarefreePart n) * B)) =
      ψ (p : ZMod m) * (jacobiSym (p : ℤ) (squarefreePart n) : ℂ) := by
  let d := squarefreePart n
  let _ : NeZero d := ⟨(squarefree_squarefreePart n).ne_zero⟩
  change (DirichletCharacter.changeLevel (dvd_mul_right (m * d) B)
      (rowJacobiCharacter ψ n)) (p : ZMod ((m * d) * B)) =
      ψ (p : ZMod m) * (jacobiSym (p : ℤ) d : ℂ)
  have hchange {a b : ℕ} (φ : DirichletCharacter ℂ a) (hab : a ∣ b) (hpb : p.Coprime b) :
      (DirichletCharacter.changeLevel hab φ) (p : ZMod b) = φ (p : ZMod a) := by
    simpa only [Int.cast_natCast] using
      DirichletCharacter.changeLevel_eq_cast_of_dvd' φ hab (Nat.isCoprime_iff_coprime.mpr hpb)
  by_cases hp : p.Coprime (m * d)
  · rw [hchange _ _ (Nat.Coprime.mul_right hp hpB)]
    change ((DirichletCharacter.changeLevel (dvd_mul_right m d) ψ) *
      (DirichletCharacter.changeLevel (dvd_mul_left d m) (jacobiDirichletCharacter d)))
        (p : ZMod (m * d)) = _
    rw [MulChar.mul_apply, hchange _ _ hp, hchange _ _ hp, jacobiDirichletCharacter_apply_natCast]
  · have hpm : ¬p.Coprime ((m * d) * B) :=
      fun h => hp (Nat.coprime_mul_iff_right.mp h).1
    rw [MulChar.map_nonunit _ (fun h => hpm ((ZMod.isUnit_iff_coprime _ _).mp h))]
    by_cases hp' : p.Coprime m
    · have hpd : ¬p.Coprime d := fun h => hp (Nat.Coprime.mul_right hp' h)
      have hj : jacobiSym (p : ℤ) d = 0 := jacobiSym.eq_zero_iff_not_coprime.mpr (by
        simpa only [Int.gcd_natCast_natCast, Nat.coprime_iff_gcd_eq_one] using hpd)
      rw [hj, Int.cast_zero, mul_zero]
    · rw [MulChar.map_nonunit _ (fun h => hp' ((ZMod.isUnit_iff_coprime _ _).mp h)), zero_mul]

/-- Removing the same-prime part from the numerator of the Jacobi factor gives
the value determined by the squarefree part at even valuation. -/
theorem jacobiSym_ordCompl_eq_squarefreePart_of_even {r p : ℕ}
    (hr : r ≠ 0) (hp : p.Prime) (he : Even (r.factorization p)) :
    jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p =
      jacobiSym (squarefreePart r : ℤ) p := by
  let a := squarePart r
  let b := a / p ^ a.factorization p
  have hz : (squarefreePart r).factorization p = 0 := by
    rw [factorization_squarefreePart hr p, Nat.even_iff.mp he]
  have hdiv : r / p ^ r.factorization p = squarefreePart r * b ^ 2 := by
    calc
      _ = (squarefreePart r * a ^ 2) / p ^ (squarefreePart r * a ^ 2).factorization p :=
        congrArg (fun n : ℕ => n / p ^ n.factorization p) (squarefreePart_mul_squarePart r hr).symm
      _ = _ := by
        rw [pow_two a, Nat.ordCompl_mul, Nat.ordCompl_mul]
        change squarefreePart r / p ^ (squarefreePart r).factorization p * (b * b) = _
        rw [hz, pow_zero, Nat.div_one, pow_two]
  have hgcd : (b : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (squarePart_ne_zero r))).symm
  rw [hdiv, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left, jacobiSym.pow_left,
    jacobiSym.sq_one hgcd, mul_one]

/-- At odd valuation the elliptic twist's local Jacobi value is zero. -/
theorem jacobiSym_squarefreePart_num_eq_zero_of_odd {r p : ℕ}
    (hr : r ≠ 0) (hp : p.Prime) (ho : Odd (r.factorization p)) :
    jacobiSym (squarefreePart r : ℤ) p = 0 := by
  have hdvd : p ∣ squarefreePart r := by
    rw [hp.dvd_iff_one_le_factorization (squarefree_squarefreePart r).ne_zero,
      factorization_squarefreePart hr p, Nat.odd_iff.mp ho]
  refine jacobiSym.eq_zero_iff.mpr ⟨hp.ne_zero, ?_⟩
  rw [Int.gcd_natCast_natCast]
  exact fun h => hp.coprime_iff_not_dvd.mp (Nat.Coprime.symm h) hdvd

/-- On a good prime the sign used to rescale a column is quadratic, including
the case where the exponent of that prime in the column index is odd. -/
theorem columnSign_sq {t : ℕ} (ξ : DirichletCharacter ℂ t) (hξ : ξ.IsQuadratic)
    {r p : ℕ} (hr : r ≠ 0) (hp : p.Prime) (hpt : p.Coprime t) :
    (ξ (p : ZMod t) * (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ)) ^ 2 = 1 := by
  have hunit : IsUnit (p : ZMod t) := (ZMod.isUnit_iff_coprime _ _).mpr hpt
  have hξ2 : ξ (p : ZMod t) ^ (2 : ℕ) = 1 := by
    rw [← ξ.pow_apply' (by decide : (2 : ℕ) ≠ 0), hξ.sq_eq_one, MulChar.one_apply hunit]
  have hgcd : ((r / p ^ r.factorization p : ℕ) : ℤ).gcd p = 1 := by
    rw [Int.gcd_natCast_natCast]
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp hr)).symm
  have hj : (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ) ^ (2 : ℕ) = 1 := by
    exact_mod_cast jacobiSym.sq_one hgcd
  rw [mul_pow, hξ2, hj, one_mul]

/-- Regrouping the Jacobi factors converts the product of signed local columns
into the product of signed local rows. -/
theorem signed_euler_products_eq {m t : ℕ} (ψ : DirichletCharacter ℂ m)
    (ξ : DirichletCharacter ℂ t) (b : ℕ → ℕ → ℕ → ℂ)
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) :
    let S := n.primeFactors ∪ r.primeFactors
    (∏ p ∈ S, b p (n.factorization p) (r.factorization p) *
      (ξ (p : ZMod t) * (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ))
        ^ n.factorization p * ψ (p : ZMod m) ^ r.factorization p) =
      ξ (n : ZMod t) * (∏ p ∈ S, b p (n.factorization p) (r.factorization p) *
        sectorSign ψ n p ^ r.factorization p) := by
  let S := n.primeFactors ∪ r.primeFactors
  have hS : ∀ p ∈ S, p.Prime := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have hJ := congrArg (fun z : ℤ => (z : ℂ))
    (jacobi_cross_products n r S hn hr Finset.subset_union_left Finset.subset_union_right hS)
  simp only [Int.cast_prod, Int.cast_pow] at hJ
  have hξ : ξ (n : ZMod t) = ∏ p ∈ S, ξ (p : ZMod t) ^ n.factorization p := by
    calc
      _ = ∏ p ∈ n.primeFactors, ξ (p : ZMod t) ^ n.factorization p := by
        conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
        simp only [Nat.cast_prod, Nat.cast_pow, map_prod, map_pow]
      _ = _ := by
        apply Finset.prod_subset Finset.subset_union_left
        intro p _ hp
        have hz : n.factorization p = 0 := by
          exact Finsupp.notMem_support_iff.mp hp
        rw [hz, pow_zero]
  dsimp only
  change (∏ p ∈ S, b p (n.factorization p) (r.factorization p) *
      (ξ (p : ZMod t) * (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ))
        ^ n.factorization p * ψ (p : ZMod m) ^ r.factorization p) =
      ξ (n : ZMod t) * (∏ p ∈ S, b p (n.factorization p) (r.factorization p) *
        sectorSign ψ n p ^ r.factorization p)
  rw [hξ]
  simp only [sectorSign, mul_pow, Finset.prod_mul_distrib]
  rw [hJ]
  ring

/-- The actual row coefficients of (2.10) factor over the primes of the two
arguments. The formula also applies when some local constant terms vanish. -/
theorem wRowCoefficients_apply_product {m q B : ℕ}
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q)
    (n : ℕ) {r : ℕ} (hr : r ≠ 0) :
    let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
    let F (p : ℕ) := (uPolynomial p (α p) (β p) (n.factorization p)).comp
      (Polynomial.C (sectorSign ψ n p) * Polynomial.X)
    wRowCoefficients α β ψ (B := B) χ n r =
      ∏ p ∈ n.primeFactors ∪ r.primeFactors, coeff (r.factorization p)
        (PowerSeries.mk (fun j => η (p : ZMod (q * B)) ^ j) *
          if p ∈ n.primeFactors then (F p : PowerSeries ℂ) else 1) := by
  let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
  let F (p : ℕ) := (uPolynomial p (α p) (β p) (n.factorization p)).comp
    (Polynomial.C (sectorSign ψ n p) * Polynomial.X)
  let A := toArithmeticFunction (fun r : ℕ => η r)
  change (A * ∏ p ∈ n.primeFactors, ofPowerSeries p (F p : PowerSeries ℂ)) r = _
  rw [mul_finiteEuler_apply A η.isMultiplicative_toArithmeticFunction n.primeFactors
    (fun p => (F p : PowerSeries ℂ)) (fun _ => Nat.prime_of_mem_primeFactors) hr]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have hA : PowerSeries.mk (fun j => A (p ^ j)) =
      PowerSeries.mk (fun j => η (p : ZMod (q * B)) ^ j) := by
    ext j
    simp only [PowerSeries.coeff_mk, A,
      ← η.apply_eq_toArithmeticFunction_apply (pow_ne_zero _ hp'.ne_zero), Nat.cast_pow, map_pow]
  rw [hA]

/-- Passing from the incomplete character to its explicit prime values identifies
the actual row coefficient with the signed local coefficients of the common series. -/
theorem wRowCoefficients_eq_signed_rows {m q B : ℕ}
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q)
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (hχ : ∀ p ∈ n.primeFactors ∪ r.primeFactors,
      (DirichletCharacter.changeLevel (dvd_mul_right q B) χ) (p : ZMod (q * B)) =
        ψ (p : ZMod m) * (jacobiSym (p : ℤ) (squarefreePart n) : ℂ)) :
    wRowCoefficients α β ψ (B := B) χ n r =
      ∏ p ∈ n.primeFactors ∪ r.primeFactors,
        coeff (r.factorization p) (BivariateEulerMatch.rowCoefficients p (α p) (β p)
          (n.factorization p)) * sectorSign ψ n p ^ r.factorization p := by
  rw [wRowCoefficients_apply_product α β ψ χ n hr]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h
  let k := n.factorization p
  let l := r.factorization p
  let e := sectorSign ψ n p
  let P := uPolynomial p (α p) (β p) k
  let η := DirichletCharacter.changeLevel (dvd_mul_right q B) χ
  change coeff l (PowerSeries.mk (fun j => η (p : ZMod (q * B)) ^ j) *
      if p ∈ n.primeFactors then (↑(P.comp (Polynomial.C e * Polynomial.X)) : PowerSeries ℂ)
      else 1) =
    coeff l (BivariateEulerMatch.rowCoefficients p (α p) (β p) k) * e ^ l
  have hP :
      (if p ∈ n.primeFactors then (↑(P.comp (Polynomial.C e * Polynomial.X)) : PowerSeries ℂ)
        else 1) = rescale e (P : PowerSeries ℂ) := by
    rw [rescale_polynomial]
    by_cases hpₙ : p ∈ n.primeFactors
    · rw [ite_eq_left hpₙ]
    · have hk : k = 0 := Finsupp.notMem_support_iff.mp hpₙ
      simp [hpₙ, P, hk]
  rw [hP]
  by_cases he : Even k
  · have hη : η (p : ZMod (q * B)) = e :=
      (hχ p hp).trans (sectorSign_of_even_factorization ψ hn hp' he).symm
    rw [hη, BivariateEulerMatch.rowCoefficients, ite_eq_left he]
    change coeff l (PowerSeries.mk (fun j => e ^ j) * rescale e (P : PowerSeries ℂ)) =
      coeff l ((P : PowerSeries ℂ) * PowerSeries.mk (fun j : ℕ => (1 : ℂ) ^ j)) * e ^ l
    have hG : rescale e (PowerSeries.mk (fun j : ℕ => (1 : ℂ) ^ j)) =
        PowerSeries.mk (fun j : ℕ => e ^ j) := by
      ext j
      simp
    rw [← hG, ← map_mul, coeff_rescale, mul_comm (PowerSeries.mk _), mul_comm (e ^ l)]
  · have ho : Odd k := Nat.not_even_iff_odd.mp he
    have hη : η (p : ZMod (q * B)) = 0 := by
      rw [hχ p hp, jacobiSym_squarefreePart_eq_zero_of_odd_factorization hn hp' ho]
      simp
    have hG : PowerSeries.mk (fun j : ℕ => (0 : ℂ) ^ j) = (1 : PowerSeries ℂ) := by
      ext j
      cases j <;> simp [PowerSeries.coeff_one]
    rw [hη, hG, one_mul, coeff_rescale, BivariateEulerMatch.rowCoefficients, ite_eq_right he]
    exact mul_comm _ _

/-- The signed local column product of (2.9) produces the coefficients of (2.10).
The value condition specifies the incomplete character at the primes used in the coefficient. -/
theorem wRowCoefficients_eq_signed_columns {m q B t : ℕ}
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ t)
    (χ : DirichletCharacter ℂ q) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (hSatake : ∀ p ∈ n.primeFactors ∪ r.primeFactors, α p * β p = 1)
    (hχ : ∀ p ∈ n.primeFactors ∪ r.primeFactors,
      (DirichletCharacter.changeLevel (dvd_mul_right q B) χ) (p : ZMod (q * B)) =
        ψ (p : ZMod m) * (jacobiSym (p : ℤ) (squarefreePart n) : ℂ)) :
    (∏ p ∈ n.primeFactors ∪ r.primeFactors,
      coeff (n.factorization p) (BivariateEulerMatch.columnCoefficients p (α p) (β p)
        (r.factorization p)) *
      (ξ (p : ZMod t) * (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ))
        ^ n.factorization p * ψ (p : ZMod m) ^ r.factorization p) =
      ξ (n : ZMod t) * wRowCoefficients α β ψ (B := B) χ n r := by
  rw [signed_euler_products_eq ψ ξ (fun p k l =>
    coeff k (BivariateEulerMatch.columnCoefficients p (α p) (β p) l)) hn hr,
    wRowCoefficients_eq_signed_rows α β ψ χ hn hr hχ]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  rw [BivariateEulerMatch.local_bivariate_coefficients _ _ _ (hSatake p hp)]

/-- The full coefficient identity on the coprime support of the two Dirichlet
series, with the actual row character built from the squarefree part of `n`. -/
theorem wRowCoefficients_eq_signed_columns_of_coprime {m B t : ℕ}
    (α β : ℕ → ℂ) (ψ : DirichletCharacter ℂ m) (ξ : DirichletCharacter ℂ t)
    {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0) (hnB : n.Coprime B) (hrB : r.Coprime B)
    (hSatake : ∀ p ∈ n.primeFactors ∪ r.primeFactors, α p * β p = 1) :
    (∏ p ∈ n.primeFactors ∪ r.primeFactors,
      coeff (n.factorization p) (BivariateEulerMatch.columnCoefficients p (α p) (β p)
        (r.factorization p)) *
      (ξ (p : ZMod t) * (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ))
        ^ n.factorization p * ψ (p : ZMod m) ^ r.factorization p) =
      ξ (n : ZMod t) * wRowCoefficients α β ψ (B := B) (rowJacobiCharacter ψ n) n r := by
  apply wRowCoefficients_eq_signed_columns α β ψ ξ (rowJacobiCharacter ψ n) hn hr hSatake
  intro p hp
  apply rowJacobiCharacter_changeLevel_apply
  rcases Finset.mem_union.mp hp with h | h
  · exact hnB.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h)
  · exact hrB.coprime_dvd_left (Nat.dvd_of_mem_primeFactors h)

/-- For a fixed sign component, the correction parameter is the column sign at
even valuation and zero at odd valuation. -/
theorem jacobiSym_twistColumn {t : ℕ} (ξ : DirichletCharacter ℂ t) (σ : ℤ)
    {r p : ℕ} (hr : r ≠ 0) (hp : p.Prime)
    (hξ : ξ (p : ZMod t) = (jacobiSym σ p : ℂ)) :
    (jacobiSym (σ * (squarefreePart r : ℤ)) p : ℂ) =
      if Even (r.factorization p) then
        ξ (p : ZMod t) * (jacobiSym ((r / p ^ r.factorization p : ℕ) : ℤ) p : ℂ)
      else 0 := by
  rw [jacobiSym.mul_left, Int.cast_mul, hξ]
  by_cases he : Even (r.factorization p)
  · rw [ite_eq_left he, jacobiSym_ordCompl_eq_squarefreePart_of_even hr hp he]
  · rw [ite_eq_right he,
      jacobiSym_squarefreePart_num_eq_zero_of_odd hr hp (Nat.not_even_iff_odd.mp he),
      Int.cast_zero, mul_zero]

private theorem factorization_squarePart {r : ℕ} (hr : r ≠ 0) (p : ℕ) :
    (squarePart r).factorization p = r.factorization p / 2 := by
  have h := congrArg (fun n : ℕ => n.factorization p) (squarefreePart_mul_squarePart r hr)
  change (squarefreePart r * squarePart r ^ 2).factorization p = r.factorization p at h
  simp only [Nat.factorization_mul (squarefree_squarefreePart r).ne_zero
      (pow_ne_zero 2 (squarePart_ne_zero r)),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul,
    factorization_squarefreePart hr p] at h
  omega

/-- Multiplying the incomplete twist by the finite correction on the column side
gives the signed coefficients of the local bivariate series. The prime-power
input states the Euler-factor formula for the particular twist. -/
theorem mul_columnCorrection_eq_signed_columns (A : ArithmeticFunction ℂ)
    (hA : A.IsMultiplicative) (α β γ e : ℕ → ℂ) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (he : ∀ p ∈ n.primeFactors ∪ r.primeFactors, e p ^ 2 = 1)
    (hγ : ∀ p ∈ n.primeFactors ∪ r.primeFactors,
      γ p = if Even (r.factorization p) then e p else 0)
    (hLocal : ∀ p ∈ n.primeFactors ∪ r.primeFactors, PowerSeries.mk (fun j => A (p ^ j)) =
      if Even (r.factorization p) then BivariateEulerMatch.columnXFactor (e p * α p) (e p * β p)
      else 1) :
    (A * ∏ p ∈ (squarePart r).primeFactors,
      ofPowerSeries p (BivariateEulerMatch.correctionPolynomial p (α p) (β p) (γ p)
        ((squarePart r).factorization p) : PowerSeries ℂ)) n =
      ∏ p ∈ n.primeFactors ∪ r.primeFactors,
        coeff (n.factorization p) (BivariateEulerMatch.columnCoefficients p (α p) (β p)
          (r.factorization p)) * e p ^ n.factorization p := by
  let S := (squarePart r).primeFactors
  let T := n.primeFactors ∪ r.primeFactors
  let F (p : ℕ) : PowerSeries ℂ :=
    BivariateEulerMatch.correctionPolynomial p (α p) (β p) (γ p) ((squarePart r).factorization p)
  let G (p : ℕ) : PowerSeries ℂ :=
    PowerSeries.mk (fun j => A (p ^ j)) * (if p ∈ S then F p else 1)
  have hdiv : squarePart r ∣ r :=
    (dvd_pow_self (squarePart r) (by decide : (2 : ℕ) ≠ 0)).trans
      ⟨squarefreePart r, by rw [mul_comm, squarefreePart_mul_squarePart r hr]⟩
  have hS : S ⊆ r.primeFactors := Nat.primeFactors_mono hdiv hr
  have hT : S ∪ n.primeFactors ⊆ T :=
    Finset.union_subset (hS.trans Finset.subset_union_right) Finset.subset_union_left
  change (A * ∏ p ∈ S, ofPowerSeries p (F p)) n = _
  rw [mul_finiteEuler_apply A hA S F (fun _ => Nat.prime_of_mem_primeFactors) hn]
  calc
    _ = ∏ p ∈ T, coeff (n.factorization p) (G p) := by
      apply Finset.prod_subset hT
      intro p _ hp
      have hpn : p ∉ n.primeFactors := fun h => hp (Finset.mem_union_right _ h)
      have hk : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hpn
      have hps : p ∉ S := fun h => hp (Finset.mem_union_left _ h)
      simp [hk, hps, hA.map_one]
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      have hF : (if p ∈ S then F p else 1) = F p := by
        by_cases hps : p ∈ S
        · rw [ite_eq_left hps]
        · have hz : (squarePart r).factorization p = 0 := Finsupp.notMem_support_iff.mp hps
          simp [hps, F, hz, BivariateEulerMatch.correctionPolynomial_zero]
      rw [← mul_comm (e p ^ n.factorization p), ← coeff_rescale,
        BivariateEulerMatch.rescale_columnCoefficients _ _ _ _ (he p hp)]
      change coeff (n.factorization p)
        (PowerSeries.mk (fun j => A (p ^ j)) * if p ∈ S then F p else 1) = _
      rw [hF]
      simp only [F, hLocal p hp, hγ p hp, factorization_squarePart hr p]
      by_cases hl : Even (r.factorization p) <;> simp [hl, mul_comm]

end DirichletSide

end

end AbcLFunctions
