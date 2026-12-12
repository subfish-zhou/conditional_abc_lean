import Mathlib.NumberTheory.RamificationInertia.HilbertTheory

namespace AbcLFunctions

/-- In a finite Galois tower of Dedekind rings the ramification index below
the inertia ring is one. The residue fields are assumed separable. -/
theorem ramificationIdx_inertiaRing_eq_one
    {A R B : Type*} [CommRing A] [CommRing R] [CommRing B]
    [IsDedekindDomain A] [IsDedekindDomain R] [IsDedekindDomain B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    [Module.Finite A B] [Module.Flat A B] [Module.Flat R B]
    (G : Type*) [Group G] [Finite G] [MulSemiringAction G B] [IsGaloisGroup G A B]
    (p : Ideal A) (q : Ideal R) (P : Ideal B) [p.IsPrime] [q.IsPrime] [P.IsPrime]
    [P.LiesOver p] [P.LiesOver q] [P.IsInertiaRing G R]
    [Algebra.HasSeparableResidueFieldsAt A B p] [Algebra.HasSeparableResidueFieldsAt R B q] :
    q.ramificationIdx A = 1 := by
  let I := P.inertia G
  have : Module.Finite R B := Module.Finite.right A R B
  have hcard : Nat.card I = P.ramificationIdx A := (Ideal.card_inertia_eq_ramificationIdxIn (G := G) p P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx p P G)
  have htop : P.inertia I = ⊤ := top_unique (fun g _ => g.property)
  have hrel := (Ideal.card_inertia_eq_ramificationIdxIn (G := I) q P).trans
    (Ideal.ramificationIdxIn_eq_ramificationIdx q P I)
  rw [htop,Subgroup.card_top] at hrel
  have he := Ideal.ramificationIdx_tower (R := A) q P
  rw [← hrel,← hcard] at he
  have hpos : 0 < Nat.card I := Nat.card_pos
  exact (mul_left_inj' hpos.ne').mp (he.symm.trans (one_mul _).symm)

end AbcLFunctions

