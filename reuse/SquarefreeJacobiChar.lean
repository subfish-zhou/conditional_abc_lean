import CoprimeDirichletProduct

/-! The primitive odd-squarefree Jacobi character in the (w)-side series. -/

open scoped BigOperators

namespace AbcLFunctions.DirichletSide

open DirichletCharacter

noncomputable section

/-- The complex Legendre character at a prime modulus. -/
def legendreChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)

theorem legendreChar_isQuadratic (p : ℕ) [Fact p.Prime] :
    (legendreChar p).IsQuadratic := by
  intro x
  rcases quadraticChar_isQuadratic (ZMod p) x with h | h | h <;> simp [legendreChar, h]

theorem legendreChar_isPrimitive (p : ℕ) [hp : Fact p.Prime] (hp₂ : p ≠ 2) :
    (legendreChar p).IsPrimitive := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  have hne : legendreChar p ≠ 1 := by
    obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' (F := ZMod p) (by
      rwa [ZMod.ringChar_zmod_n])
    intro h
    have h' := congrArg (fun χ : DirichletCharacter ℂ p => χ (u : ZMod p)) h
    simp [legendreChar, hu, MulChar.one_apply u.isUnit] at h'
    norm_num at h'
  rcases (Nat.dvd_prime hp.out).mp (conductor_dvd_level (legendreChar p)) with h | h
  · exact (hne ((eq_one_iff_conductor_eq_one (χ := legendreChar p)).mpr h)).elim
  · exact h

theorem legendreChar_intCast (p : ℕ) [Fact p.Prime] (a : ℤ) :
    legendreChar p (a : ZMod p) = (legendreSym p a : ℂ) := rfl

/-- The prime Legendre character inflated to the full level (n). -/
def primeJacobiFactor (n : ℕ) (p : {p // p ∈ n.primeFactors}) :
    DirichletCharacter ℂ n := by
  letI : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  exact changeLevel (Nat.dvd_of_mem_primeFactors p.property) (legendreChar p.val)

/-- The product of the prime Legendre characters at the full level. For odd
squarefree level it is primitive, as proved below. -/
def squarefreeJacobiChar (n : ℕ) : DirichletCharacter ℂ n :=
  ∏ p : {p // p ∈ n.primeFactors}, primeJacobiFactor n p

theorem primeJacobiFactor_conductor {n : ℕ} [NeZero n] (hn : Odd n)
    (p : {p // p ∈ n.primeFactors}) : (primeJacobiFactor n p).conductor = p.val := by
  let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  have hp₂ : p.val ≠ 2 := by
    intro h
    exact (Nat.not_even_iff_odd.mpr hn)
      (even_iff_two_dvd.mpr (h ▸ Nat.dvd_of_mem_primeFactors p.property))
  unfold primeJacobiFactor
  rw [conductor_changeLevel]
  exact legendreChar_isPrimitive p.val hp₂

private theorem prime_product_of_squarefree {n : ℕ} (hn : Squarefree n) :
    (∏ p ∈ n.primeFactors, p) = n := by
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hl := (Nat.squarefree_iff_factorization_le_one hn.ne_zero).mp hn p
      have hp' : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
      rw [show n.factorization p = 1 by omega, pow_one]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn.ne_zero).symm

theorem squarefreeJacobiChar_isPrimitive {n : ℕ} [NeZero n]
    (hn : Squarefree n) (ho : Odd n) : (squarefreeJacobiChar n).IsPrimitive := by
  rw [isPrimitive_def, squarefreeJacobiChar,
    TauCeti.conductor_prod_eq_prod_of_pairwise_coprime _ (Or.inr (NeZero.ne n))]
  · simp_rw [primeJacobiFactor_conductor ho]
    exact (Finset.prod_coe_sort n.primeFactors (fun p : ℕ => p)).trans
      (prime_product_of_squarefree hn)
  · intro p _ q _ hpq
    rw [primeJacobiFactor_conductor ho, primeJacobiFactor_conductor ho]
    exact (Nat.prime_of_mem_primeFactors p.property).coprime_iff_not_dvd.mpr
      (fun h => hpq (Subtype.ext
        ((Nat.dvd_prime (Nat.prime_of_mem_primeFactors q.property)).mp h |>.resolve_left
          (Nat.prime_of_mem_primeFactors p.property).ne_one)))

private theorem jacobiSym_prod (a : ℤ) {S : Finset ℕ} (hS : ∀ p ∈ S, p ≠ 0) :
    jacobiSym a (∏ p ∈ S, p) = ∏ p ∈ S, jacobiSym a p := by
  induction S using Finset.induction_on with
  | empty => simp [jacobiSym.one_right]
  | @insert p S hnot ih =>
    have hs : ∀ q ∈ S, q ≠ 0 := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hprod := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_insert hnot, Finset.prod_insert hnot,
      jacobiSym.mul_right' a (hS p (Finset.mem_insert_self _ _)) hprod, ih hs]

theorem squarefreeJacobiChar_intCast {n : ℕ} (hn : Squarefree n) (a : ℤ) :
    squarefreeJacobiChar n (a : ZMod n) = (jacobiSym a n : ℂ) := by
  by_cases ha : IsCoprime a (n : ℤ)
  · unfold squarefreeJacobiChar
    let evaluation : DirichletCharacter ℂ n →* ℂ :=
      { toFun := fun χ => χ (a : ZMod n)
        map_one' := MulChar.one_apply ((ZMod.isUnit_intCast_iff_isCoprime a n).mpr ha.symm)
        map_mul' := fun χ ψ => MulChar.mul_apply χ ψ (a : ZMod n) }
    change evaluation _ = _
    rw [map_prod]
    change (∏ p : {p // p ∈ n.primeFactors}, primeJacobiFactor n p (a : ZMod n)) = _
    calc
      _ = ∏ p : {p // p ∈ n.primeFactors}, (jacobiSym a p.val : ℂ) := by
        apply Finset.prod_congr rfl
        intro p _
        let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
        unfold primeJacobiFactor
        rw [changeLevel_eq_cast_of_dvd' _ _ ha, legendreChar_intCast,
          jacobiSym.legendreSym.to_jacobiSym]
      _ = _ := by
        rw [Finset.prod_coe_sort n.primeFactors (fun p : ℕ => (jacobiSym a p : ℂ)),
          ← Int.cast_prod, ← jacobiSym_prod a
            (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
          prime_product_of_squarefree hn]
  · have ha' : ¬ IsUnit (a : ZMod n) :=
      (ZMod.isUnit_intCast_iff_isCoprime a n).not.mpr (fun h => ha h.symm)
    have hz : jacobiSym a n = 0 := (jacobiSym.eq_zero_iff.mpr
      ⟨hn.ne_zero, fun h => ha (Int.isCoprime_iff_gcd_eq_one.mpr h)⟩)
    rw [MulChar.map_nonunit _ ha', hz, Int.cast_zero]

theorem squarefreeJacobiChar_quadratic (n : ℕ) : (squarefreeJacobiChar n).IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one, squarefreeJacobiChar, ← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro p _
  let _ : Fact p.val.Prime := ⟨Nat.prime_of_mem_primeFactors p.property⟩
  unfold primeJacobiFactor
  rw [← map_pow, (legendreChar_isQuadratic p.val).sq_eq_one, map_one]

end

end AbcLFunctions.DirichletSide

#print axioms AbcLFunctions.DirichletSide.squarefreeJacobiChar_isPrimitive
#print axioms AbcLFunctions.DirichletSide.squarefreeJacobiChar_intCast
