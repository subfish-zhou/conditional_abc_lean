import AbcLFunctions.RankinOuterEuler
import AbcLFunctions.RankinReflectionBounds
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.GCD.BigOperators

namespace AbcLFunctions
open Finset
noncomputable section

private abbrev SquareRootsOne (m : ℕ) := {x : ZMod m // x^2 = 1}

private theorem squareRootsOne_card_mul {m n : ℕ} (hc : m.Coprime n) :
    Nat.card (SquareRootsOne (m*n)) = Nat.card (SquareRootsOne m)*Nat.card (SquareRootsOne n) := by
  let e := ZMod.chineseRemainder hc
  let f (x : SquareRootsOne (m*n)) : SquareRootsOne m × SquareRootsOne n :=
    (⟨(e x.val).1, congrArg Prod.fst (show e x.val ^ 2 = 1 by rw [← map_pow,x.property,map_one])⟩,
     ⟨(e x.val).2, congrArg Prod.snd (show e x.val ^ 2 = 1 by rw [← map_pow,x.property,map_one])⟩)
  rw [← Nat.card_prod]
  apply Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)
  · exact fun x y h => Subtype.ext (e.injective
      (Prod.ext (congrArg (fun z => z.1.val) h) (congrArg (fun z => z.2.val) h)))
  · rintro ⟨x,y⟩
    have hxy : (x.val,y.val)^2 = 1 := Prod.ext x.property y.property
    refine ⟨⟨e.symm (x.val,y.val), by rw [← map_pow,hxy,map_one]⟩,?_⟩
    apply Prod.ext <;> apply Subtype.ext <;> simp [f]

private theorem squareRootsOne_card_odd_prime {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    Nat.card (SquareRootsOne p) = 2 := by
  let := Fact.mk hp
  have hsign : (1 : ZMod p) ≠ -1 := by
    intro h
    have htwo : ((2:ℕ):ZMod p) = 0 := by linear_combination h
    exact ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff ..).mp htwo))
  let f : Bool → SquareRootsOne p := fun b => if b then ⟨1,by simp⟩ else ⟨-1,by norm_num⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b h
      have h' := congrArg Subtype.val h
      cases a <;> cases b <;> simp_all [f, Ne.symm hsign]
    · intro x
      rcases sq_eq_one_iff.mp x.property with h | h
      · exact ⟨true, Subtype.ext h.symm⟩
      · exact ⟨false, Subtype.ext h.symm⟩
  simpa using (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private theorem squareRootsOne_card_level (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2) :
    Nat.card (SquareRootsOne (8*∏ p ∈ s, p)) = 4*2^s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty,mul_one,card_empty,pow_zero]
    change Nat.card {x : ZMod 8 // x^2 = 1} = 4*1
    rw [Nat.card_eq_fintype_card]
    decide
  | @insert p s hp ih =>
    have hpp := hs p (mem_insert_self ..)
    have ht q hq := hs q (mem_insert_of_mem hq)
    have hc₂ : p.Coprime 2 := (Nat.coprime_primes hpp.1 Nat.prime_two).mpr hpp.2
    have hc : p.Coprime (8*∏ q ∈ s,q) := Nat.Coprime.mul_right
      (show p.Coprime 8 from hc₂.pow_right 3) (Nat.coprime_prod_right_iff.mpr (fun q hq =>
        (Nat.coprime_primes hpp.1 (ht q hq).1).mpr (fun h => hp (h ▸ hq))))
    let : NeZero p := ⟨hpp.1.ne_zero⟩
    let : NeZero (8*∏ q ∈ s,q) := ⟨mul_ne_zero (by decide) (Finset.prod_ne_zero_iff.mpr
      fun q hq => (ht q hq).1.ne_zero)⟩
    rw [prod_insert hp,card_insert_of_notMem hp,mul_left_comm 8 p]
    rw [squareRootsOne_card_mul hc, squareRootsOne_card_odd_prime hpp.1 hpp.2, ih ht]
    ring

/-- The exact cardinality of the square-class group in Proposition 3.5,
with the omitted primes S equal to the prime divisors of 2N. -/
theorem curveResidueClasses_card_eq (I : CurveInvariants) (E : RationalCurve) :
    Fintype.card (CurveResidueClasses I E) = 2^((2*I.conductor E).primeFactors.card+1) := by
  let m := residueClassModulus I E
  let f := powMonoidHom (α := (ZMod m)ˣ) 2
  have hc : Nat.card ((ZMod m)ˣ ⧸ f.range) = Nat.card f.ker := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
    rw [Subgroup.card_ker_mul_card_range f,← Subgroup.card_eq_card_quotient_mul_card_subgroup f.range]
  let emb (u : f.ker) : SquareRootsOne m := ⟨(u.val : ZMod m), congrArg Units.val u.property⟩
  have he : Function.Bijective emb := by
    constructor
    · exact fun u v h => Subtype.ext (Units.ext (congrArg Subtype.val h))
    · intro x
      let u := Units.mkOfMulEqOne x.val x.val (by simpa [pow_two] using x.property)
      have hu : u ∈ f.ker := Units.ext x.property
      exact ⟨⟨u,hu⟩,Subtype.ext rfl⟩
  rw [← Nat.card_eq_fintype_card]
  change Nat.card ((ZMod m)ˣ ⧸ f.range) = _
  rw [hc,Nat.card_congr (Equiv.ofBijective emb he)]
  let s := (I.conductor E).primeFactors.erase 2
  have hs : ∀ p ∈ s, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2,(mem_erase.mp hp).1⟩
  have hS : (2*I.conductor E).primeFactors = insert 2 s := by
    rw [Nat.primeFactors_mul (by decide) (I.conductor_pos E).ne',Nat.prime_two.primeFactors]
    ext p
    by_cases h : p = 2 <;> simp [s,h]
  change Nat.card (SquareRootsOne (8*∏ p ∈ s,p)) = _
  rw [squareRootsOne_card_level s hs,hS,card_insert_of_notMem (show 2 ∉ s from notMem_erase 2 _),pow_succ,pow_succ]
  ring

/-- A uniform bound for the number of classes in the actual reflection matrix. -/
theorem curveResidueClasses_card_bound (I : CurveInvariants) (E : RationalCurve) :
    Fintype.card (CurveResidueClasses I E) ≤ 8*2^((I.conductor E).primeFactors.erase 2).card := by
  rw [curveResidueClasses_card_eq, Nat.primeFactors_mul (by decide) (I.conductor_pos E).ne',
    Nat.prime_two.primeFactors, singleton_union]
  by_cases h : 2 ∈ (I.conductor E).primeFactors
  · have he := card_insert_of_notMem (notMem_erase 2 (I.conductor E).primeFactors)
    rw [insert_erase h] at he
    rw [insert_eq_of_mem h,he,pow_succ,pow_succ]
    omega
  · rw [erase_eq_of_notMem h,card_insert_of_notMem h,pow_succ,pow_succ]
    omega

/-- The loss from summing over all square classes is arbitrarily small in
the conductor, with the constant independent of the curve. -/
theorem curveResidueClasses_card_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (I : CurveInvariants) (E : RationalCurve),
      (Fintype.card (CurveResidueClasses I E):ℝ) ≤ K*(I.conductor E:ℝ)^δ := by
  obtain ⟨c,hc,h⟩ := primeFactorProduct_lower (b := 2) hδ (by norm_num)
  refine ⟨8*c⁻¹,by positivity,fun I E => ?_⟩
  let N := I.conductor E
  let s := N.primeFactors.erase 2
  have hn : 0 < (N:ℝ) := Nat.cast_pos.mpr (I.conductor_pos E)
  have hb := h N (I.conductor_pos E) s (fun _ hp => mem_of_mem_erase hp) (fun _ => (2:ℝ)⁻¹) (by simp)
  rw [prod_const] at hb
  have hi := inv_anti₀ (mul_pos hc (Real.rpow_pos_of_pos hn _)) hb
  rw [inv_pow,inv_inv,mul_inv_rev,Real.rpow_neg hn.le,inv_inv,mul_comm] at hi
  calc
    _ ≤ 8*(2:ℝ)^s.card := by exact_mod_cast curveResidueClasses_card_bound I E
    _ ≤ 8*(c⁻¹*(N:ℝ)^δ) := by gcongr
    _ = _ := by ring

end
end AbcLFunctions

