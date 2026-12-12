import AbcLFunctions.DirichletSector

/-! The primitive Jacobi data is constant on the unit square classes used to
decompose the (w)-reflection. -/

namespace AbcLFunctions.DirichletSide

private theorem squarePart_dvd {n : ℕ} (hn : n ≠ 0) : squarePart n ∣ n := by
  refine ⟨squarefreePart n * squarePart n, ?_⟩
  calc
    n = squarefreePart n * squarePart n ^ 2 := (squarefreePart_mul_squarePart n hn).symm
    _ = squarePart n * (squarefreePart n * squarePart n) := by rw [pow_two]; ac_rfl

private theorem jacobiSym_mul_square (a : ℤ) {b t : ℕ}
    (hb : b ≠ 0) (ht : t ≠ 0) (hat : IsCoprime a (t : ℤ)) :
    jacobiSym a (b * t ^ 2) = jacobiSym a b := by
  rw [jacobiSym.mul_right' a hb (pow_ne_zero _ ht), jacobiSym.pow_right,
    jacobiSym.sq_one (Int.isCoprime_iff_gcd_eq_one.mp hat), mul_one]

/-- Pulling out the square factor preserves the Jacobi symbol on units. -/
theorem jacobiSym_squarefreePart (a : ℤ) {n : ℕ} (hn : n ≠ 0)
    (h : IsCoprime a (n : ℤ)) : jacobiSym a (squarefreePart n) = jacobiSym a n := by
  have htd : squarePart n ∣ n := squarePart_dvd hn
  have ht : squarePart n ≠ 0 := fun he => hn (Nat.eq_zero_of_zero_dvd (he ▸ htd))
  have hat : IsCoprime a (squarePart n : ℤ) :=
    h.of_isCoprime_of_dvd_right (by exact_mod_cast htd)
  conv_rhs => rw [← squarefreePart_mul_squarePart n hn]
  exact (jacobiSym_mul_square a (squarefree_squarefreePart n).ne_zero ht hat).symm

/-- On odd arguments coprime to `a`, the Jacobi symbol of the squarefree
part depends only on the unit square class modulo any multiple of `4 * |a|`. -/
theorem jacobiSym_squarefreePart_of_modEq_mul_sq
    {M n n' t : ℕ} (a : ℤ) (hM : 4 * a.natAbs ∣ M)
    (hn : Odd n) (hn' : Odd n') (ht : Odd t)
    (ha : IsCoprime a (n : ℤ)) (ha' : IsCoprime a (n' : ℤ))
    (hat : IsCoprime a (t : ℤ)) (h : n' ≡ n * t ^ 2 [MOD M]) :
    jacobiSym a (squarefreePart n) = jacobiSym a (squarefreePart n') := by
  have hmod : n' % (4 * a.natAbs) = (n * t ^ 2) % (4 * a.natAbs) :=
    h.of_dvd hM
  have hOdd : Odd (n * t ^ 2) := hn.mul (ht.pow)
  rw [jacobiSym_squarefreePart a hn.pos.ne' ha, jacobiSym_squarefreePart a hn'.pos.ne' ha']
  calc
    jacobiSym a n = jacobiSym a (n * t ^ 2) :=
      (jacobiSym_mul_square a hn.pos.ne' ht.pos.ne' hat).symm
    _ = jacobiSym a n' := by
      rw [jacobiSym.mod_right a hOdd, jacobiSym.mod_right a hn', hmod]

end AbcLFunctions.DirichletSide

#print axioms AbcLFunctions.DirichletSide.jacobiSym_squarefreePart_of_modEq_mul_sq
