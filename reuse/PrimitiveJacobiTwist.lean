import SquarefreeJacobiChar
import DirichletGaussBridge
import JacobiSquareClasses

/-! The canonical primitive character of the (w)-side summand. -/

namespace AbcLFunctions.DirichletSide

open DirichletCharacter

noncomputable section

variable {m n : ℕ} [NeZero m]

local instance primitiveJacobiTwist_level_neZero (ψ : DirichletCharacter ℂ m) (n : ℕ) :
    NeZero (ψ.conductor * squarefreePart n) :=
  ⟨Nat.mul_ne_zero ψ.conductor_ne_zero (squarefree_squarefreePart n).ne_zero⟩

theorem primitiveCharacter_quadratic (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic) :
    ψ.primitiveCharacter.IsQuadratic := by
  rw [MulChar.isQuadratic_iff_sq_eq_one]
  apply changeLevel_injective ψ.conductor_dvd_level
  rw [map_pow, changeLevel_primitiveCharacter, hψ.sq_eq_one, map_one]

/-- The genuine primitive character induced by the product of the small-level
character and the Jacobi character attached to the squarefree part of n. -/
def primitiveJacobiTwist (ψ : DirichletCharacter ℂ m) (n : ℕ) :
    DirichletCharacter ℂ (ψ.conductor * squarefreePart n) :=
  crtProduct ψ.primitiveCharacter (squarefreeJacobiChar (squarefreePart n))

theorem primitiveJacobiTwist_quadratic (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic)
    (n : ℕ) : (primitiveJacobiTwist ψ n).IsQuadratic :=
  crtProduct_quadratic _ _ (primitiveCharacter_quadratic ψ hψ) (squarefreeJacobiChar_quadratic _)

theorem primitiveJacobiTwist_isPrimitive (ψ : DirichletCharacter ℂ m)
    (hm : Even m) (hn : n ≠ 0) (hcop : n.Coprime m) :
    (primitiveJacobiTwist ψ n).IsPrimitive := by
  let _ : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  let _ : NeZero (squarefreePart n) := ⟨(squarefree_squarefreePart n).ne_zero⟩
  have hQn := (hcop.coprime_dvd_left (squarefreePart_dvd n hn)).symm.coprime_dvd_left
    ψ.conductor_dvd_level
  have ho : Odd (squarefreePart n) := by
    apply Nat.not_even_iff_odd.mp
    intro he
    have hd₁ := (even_iff_two_dvd.mp he).trans (squarefreePart_dvd n hn)
    have hd₂ := even_iff_two_dvd.mp hm
    have hd := Nat.dvd_gcd hd₁ hd₂
    rw [hcop.gcd_eq_one] at hd
    omega
  exact crtProduct_isPrimitive _ _ ψ.primitiveCharacter_isPrimitive
    (squarefreeJacobiChar_isPrimitive (squarefree_squarefreePart n) ho) hQn

theorem crtProduct_intCast_all {Q r : ℕ} (φ : DirichletCharacter ℂ Q)
    (η : DirichletCharacter ℂ r) (a : ℤ) :
    crtProduct φ η (a : ZMod (Q * r)) = φ (a : ZMod Q) * η (a : ZMod r) := by
  by_cases h : IsCoprime a ((Q * r : ℕ) : ℤ)
  · exact crtProduct_intCast φ η a h
  · have hunit : ¬ IsUnit (a : ZMod (Q * r)) :=
      (ZMod.isUnit_intCast_iff_isCoprime a (Q * r)).not.mpr (fun hh => h hh.symm)
    rw [MulChar.map_nonunit _ hunit]
    by_cases hQ : IsCoprime a (Q : ℤ)
    · have hr : ¬ IsCoprime a (r : ℤ) := fun hr => h (by simpa using hQ.mul_right hr)
      rw [MulChar.map_nonunit η
        ((ZMod.isUnit_intCast_iff_isCoprime a r).not.mpr (fun hh => hr hh.symm)), mul_zero]
    · rw [MulChar.map_nonunit φ
        ((ZMod.isUnit_intCast_iff_isCoprime a Q).not.mpr (fun hh => hQ hh.symm)), zero_mul]

omit [NeZero m] in
/-- The primitive twist is evaluated using the ordinary Jacobi symbol, also at
the omitted primes dividing the conductor. -/
theorem primitiveJacobiTwist_intCast (ψ : DirichletCharacter ℂ m) (n : ℕ) (a : ℤ) :
    primitiveJacobiTwist ψ n (a : ZMod (ψ.conductor * squarefreePart n)) =
      ψ.primitiveCharacter (a : ZMod ψ.conductor) * (jacobiSym a (squarefreePart n) : ℂ) := by
  rw [primitiveJacobiTwist, crtProduct_intCast_all,
    squarefreeJacobiChar_intCast (squarefree_squarefreePart n) a]

omit [NeZero m] in
/-- At an integer prime to the auxiliary modulus, replacing `ψ` by its primitive
character leaves its value unchanged. The Jacobi symbol has the integer in its numerator. -/
theorem primitiveJacobiTwist_natCast_of_coprime (ψ : DirichletCharacter ℂ m) (n : ℕ)
    {r : ℕ} (hr : r.Coprime m) :
    primitiveJacobiTwist ψ n (r : ZMod (ψ.conductor * squarefreePart n)) =
      ψ (r : ZMod m) * (jacobiSym (r : ℤ) (squarefreePart n) : ℂ) := by
  have hcop : IsCoprime (r : ℤ) (m : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact hr
  have hchange := changeLevel_eq_cast_of_dvd' ψ.primitiveCharacter ψ.conductor_dvd_level hcop
  rw [changeLevel_primitiveCharacter] at hchange
  push_cast at hchange
  have he := primitiveJacobiTwist_intCast ψ n (r : ℤ)
  push_cast at he
  rw [he, ← hchange]

omit [NeZero m] in
/-- At even valuation the primitive character supplies the same local sign as the
polynomial in the second expansion. -/
theorem primitiveJacobiTwist_eq_sectorSign (ψ : DirichletCharacter ℂ m)
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpc : p.Coprime m)
    (hpar : Even (n.factorization p)) :
    primitiveJacobiTwist ψ n (p : ZMod (ψ.conductor * squarefreePart n)) = sectorSign ψ n p := by
  rw [primitiveJacobiTwist_natCast_of_coprime ψ n hpc, sectorSign_of_even_factorization ψ hn hp hpar]

omit [NeZero m] in
/-- At odd valuation the local geometric factor is trivial because the primitive
character is zero there. -/
theorem primitiveJacobiTwist_eq_zero_of_odd_factorization (ψ : DirichletCharacter ℂ m)
    {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpc : p.Coprime m)
    (hpar : Odd (n.factorization p)) :
    primitiveJacobiTwist ψ n (p : ZMod (ψ.conductor * squarefreePart n)) = 0 := by
  rw [primitiveJacobiTwist_natCast_of_coprime ψ n hpc,
    jacobiSym_squarefreePart_eq_zero_of_odd_factorization hn hp hpar, Int.cast_zero, mul_zero]

theorem primitiveJacobiTwist_rootNumber (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic)
    (hm : Even m) (hn : n ≠ 0) (hcop : n.Coprime m) :
    DirichletCharacter.rootNumber (primitiveJacobiTwist ψ n) = 1 := by
  exact rootNumber_eq_one_of_quadratic_primitive (primitiveJacobiTwist ψ n)
    (primitiveJacobiTwist_isPrimitive ψ hm hn hcop) (primitiveJacobiTwist_quadratic ψ hψ n)

/-- The multiplier is constant on a class with fixed Jacobi values at `-1`
and the omitted primes. -/
theorem primitiveJacobiTwist_reflectionMultiplier
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic) (hm : Even m)
    {n n' : ℕ} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (hcop : n.Coprime m) (hcop' : n'.Coprime m) (S : Finset ℕ)
    (hparity : jacobiSym (-1) (squarefreePart n) = jacobiSym (-1) (squarefreePart n'))
    (hlocal : ∀ p ∈ S, jacobiSym p (squarefreePart n) = jacobiSym p (squarefreePart n'))
    (w : ℂ) :
    reflectionMultiplier (primitiveJacobiTwist ψ n) S ψ.conductor w =
      reflectionMultiplier (primitiveJacobiTwist ψ n') S ψ.conductor w := by
  apply reflectionMultiplier_eq_of_same_data
  · simp only [DirichletCharacter.Even]
    have ha := primitiveJacobiTwist_intCast ψ n (-1)
    have hb := primitiveJacobiTwist_intCast ψ n' (-1)
    push_cast at ha hb
    rw [ha, hb, hparity]
  · rw [primitiveJacobiTwist_rootNumber ψ hψ hm hn hcop,
      primitiveJacobiTwist_rootNumber ψ hψ hm hn' hcop']
  · intro p hp
    have ha := primitiveJacobiTwist_intCast ψ n (p : ℤ)
    have hb := primitiveJacobiTwist_intCast ψ n' (p : ℤ)
    push_cast at ha hb
    rw [ha, hb, hlocal p hp]

/-- The termwise (w)-direction reflection of the standard Jacobi twist. -/
theorem primitiveJacobiTwist_wSectorTerm_reflect
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic) (hm : Even m)
    (hn : n ≠ 0) (hcop : n.Coprime m)
    (α β : ℕ → ℂ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c s : ℂ) {w : ℂ} (hw₀ : 0 < w.re) (hw₁ : w.re < 1) :
    wSectorTerm α β ψ (primitiveJacobiTwist ψ n) S c n s w =
      reflectionMultiplier (primitiveJacobiTwist ψ n) S ψ.conductor w *
        wSectorTerm α β ψ (primitiveJacobiTwist ψ n) S c n (s + w - 1 / 2) (1 - w) := by
  exact wSectorTerm_reflect α β ψ hψ _ (primitiveJacobiTwist_isPrimitive ψ hm hn hcop)
    (primitiveJacobiTwist_quadratic ψ hψ n) S hS c hn hcop rfl s hw₀ hw₁

omit [NeZero m] in
private theorem odd_of_coprime_even {r : ℕ} (hm : Even m) (hcop : r.Coprime m) :
    Odd r := by
  apply Nat.not_even_iff_odd.mp
  intro hr
  have h := Nat.dvd_gcd (even_iff_two_dvd.mp hr) (even_iff_two_dvd.mp hm)
  rw [hcop.gcd_eq_one] at h
  omega

/-- A representative of a unit square class modulo `m` gives the same
(w)-reflection multiplier for every member of the class. -/
theorem primitiveJacobiTwist_reflectionMultiplier_of_modEq_mul_sq
    (ψ : DirichletCharacter ℂ m) (hψ : ψ.IsQuadratic) (hm : Even m)
    (h4m : 4 ∣ m) {n n' t : ℕ} (hcop : n.Coprime m) (hcop' : n'.Coprime m)
    (hcop_t : t.Coprime m) (hmod : n' ≡ n * t ^ 2 [MOD m])
    (S : Finset ℕ) (hS : ∀ p ∈ S, 4 * p ∣ m) (w : ℂ) :
    reflectionMultiplier (primitiveJacobiTwist ψ n) S ψ.conductor w =
      reflectionMultiplier (primitiveJacobiTwist ψ n') S ψ.conductor w := by
  have hn := odd_of_coprime_even hm hcop
  have hn' := odd_of_coprime_even hm hcop'
  have ht := odd_of_coprime_even hm hcop_t
  have hOne (r : ℕ) : IsCoprime (-1 : ℤ) (r : ℤ) := ⟨-1, 0, by ring⟩
  refine primitiveJacobiTwist_reflectionMultiplier ψ hψ hm hn.pos.ne' hn'.pos.ne'
    hcop hcop' S ?_ ?_ w
  · exact jacobiSym_squarefreePart_of_modEq_mul_sq (-1 : ℤ)
      (by simpa using h4m) hn hn' ht (hOne n) (hOne n') (hOne t) hmod
  · intro p hp
    have hpm : p ∣ m := (dvd_mul_left p 4).trans (hS p hp)
    have hh (r : ℕ) (h : r.Coprime m) : IsCoprime (p : ℤ) (r : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (h.coprime_dvd_right hpm).symm
    exact jacobiSym_squarefreePart_of_modEq_mul_sq (p : ℤ)
      (by simpa using hS p hp) hn hn' ht (hh n hcop) (hh n' hcop') (hh t hcop_t) hmod

end

end AbcLFunctions.DirichletSide

#print axioms AbcLFunctions.DirichletSide.primitiveJacobiTwist_intCast
#print axioms AbcLFunctions.DirichletSide.primitiveJacobiTwist_eq_sectorSign
#print axioms AbcLFunctions.DirichletSide.primitiveJacobiTwist_eq_zero_of_odd_factorization
#print axioms AbcLFunctions.DirichletSide.primitiveJacobiTwist_rootNumber
#print axioms AbcLFunctions.DirichletSide.primitiveJacobiTwist_reflectionMultiplier
#print axioms AbcLFunctions.DirichletSide.primitiveJacobiTwist_wSectorTerm_reflect
#print axioms AbcLFunctions.DirichletSide.primitiveJacobiTwist_reflectionMultiplier_of_modEq_mul_sq
