import AbcLFunctions.EllipticSectorProjection
import AbcLFunctions.PrimitiveResidueOverlap
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! Actual squarefree representatives and integer levels for the elliptic twist classes. -/

namespace AbcLFunctions
noncomputable section

/-- Every sign and unit square class contains twists by arbitrarily large signed primes. -/
theorem exists_prime_seriesIndex_in_sector {I : CurveInvariants} (E : RationalCurve)
    (C : CurveResidueSector I E) (B : ℕ) :
    ∃ i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j},
      ellipticColumnSector E i = C ∧ B < i.val.1.natAbs ∧ i.val.1.natAbs.Prime := by
  let m := residueClassModulus I E
  obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective (modUnitSquares m) C.2
  obtain ⟨p,hpB,hp,hpu⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit B
  have hcop : p.Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (hpu.symm ▸ u.isUnit)
  have hcop' := (DirichletSide.coprime_residueClassModulus_iff E p).mp hcop
  have hunit : ZMod.unitOfCoprime p hcop = u := Units.ext (by simpa using hpu)
  have hcls : modUnitClass m (ZMod.unitOfCoprime p hcop) = C.2 := hunit ▸ hu
  let d : ℤ := if C.1 then p else -(p : ℤ)
  have habs : d.natAbs = p := by dsimp [d]; split <;> simp
  have hne : d ≠ 0 := Int.natAbs_ne_zero.mp (habs ▸ hp.ne_zero)
  have hi : SeriesIndex (I.conductor E) (d,1) := ⟨⟨hne, habs ▸ hp.squarefree, habs ▸ hcop'⟩, Nat.zero_lt_one, by simp⟩
  refine ⟨⟨(d,1), hi⟩, Prod.ext ?_ ?_, habs ▸ hpB, habs ▸ hp⟩
  · change decide (0 < d) = _
    cases he : C.1 <;> simp [d, he, hp.pos]
  · change modUnitClass m (ZMod.unitOfCoprime d.natAbs _) = _
    simpa only [habs] using hcls

/-- Choose one admissible signed prime in the class. -/
def sectorRepresentative {I : CurveInvariants} (E : RationalCurve) (C : CurveResidueSector I E) :
    {j : ℤ × ℕ // SeriesIndex (I.conductor E) j} :=
  (exists_prime_seriesIndex_in_sector E C 0).choose

theorem sectorRepresentative_sector {I : CurveInvariants} (E : RationalCurve) (C : CurveResidueSector I E) :
    ellipticColumnSector E (sectorRepresentative E C) = C :=
  (exists_prime_seriesIndex_in_sector E C 0).choose_spec.1

/-- Pairwise conductor comparisons yield a single *integer* level. To prove divisibility,
use a second signed prime representative with a different absolute value. -/
theorem exists_sector_conductor_level {I : CurveInvariants} (E : RationalCurve) (C : CurveResidueSector I E)
    (ratio : ∀ i j : {a : ℤ × ℕ // SeriesIndex (I.conductor E) a},
      ellipticColumnSector E i = C → ellipticColumnSector E j = C →
        I.conductor (twistAt E i.val.1) * j.val.1.natAbs^2 =
          I.conductor (twistAt E j.val.1) * i.val.1.natAbs^2) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ i : {a : ℤ × ℕ // SeriesIndex (I.conductor E) a},
      ellipticColumnSector E i = C → I.conductor (twistAt E i.val.1) = Q * i.val.1.natAbs^2 := by
  let i := sectorRepresentative E C
  have hi := sectorRepresentative_sector E C
  have hp : i.val.1.natAbs.Prime := (exists_prime_seriesIndex_in_sector E C 0).choose_spec.2.2
  obtain ⟨j,hj,hlt,hq⟩ := exists_prime_seriesIndex_in_sector E C i.val.1.natAbs
  have hcop := ((Nat.coprime_primes hp hq).mpr hlt.ne).pow_left 2 |>.pow_right 2
  have hdiv : i.val.1.natAbs^2 ∣ I.conductor (twistAt E i.val.1) := hcop.dvd_of_dvd_mul_right
    (ratio i j hi hj ▸ dvd_mul_left _ _)
  obtain ⟨Q,hQ⟩ := hdiv
  have hpos := I.conductor_pos (twistAt E i.val.1)
  refine ⟨Q, Nat.pos_of_ne_zero (by rintro rfl; simp [hQ] at hpos), fun k hk => ?_⟩
  have h := ratio k i hk hi
  rw [hQ] at h
  apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 2)
  exact h.trans (by ring)

end
end AbcLFunctions
