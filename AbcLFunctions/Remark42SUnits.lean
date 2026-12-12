import AbcLFunctions.Remark42Height
import AbcLFunctions.FreyResidueLower
import AbcLFunctions.SUnitRidout

/-! The rational S-unit theorem supplies the bounded-conductor case of Remark 4.2. -/
namespace AbcLFunctions
noncomputable section

def SupportedRationalUnit (S : Finset ℕ) (q : ℚ) : Prop :=
  q ≠ 0 ∧ q.num.natAbs.primeFactors ⊆ S ∧ q.den.primeFactors ⊆ S

def RationalSUnitFiniteness : Prop :=
  ∀ S : Finset ℕ, {x : ℚ × ℚ | SupportedRationalUnit S x.1 ∧
    SupportedRationalUnit S x.2 ∧ x.1 + x.2 = 1}.Finite

private def scaledTriple (t : AbcTriple) : ℚ × ℚ :=
  (⟨t.a, t.c, t.c_pos.ne', by simpa using t.coprime_ac⟩,
   ⟨t.b, t.c, t.c_pos.ne', by simpa using t.coprime_bc⟩)

private theorem scaledTriple_injective : Function.Injective scaledTriple := by
  intro x y h
  have ha : (x.a : ℤ) = y.a := congrArg (fun z : ℚ × ℚ => z.1.num) h
  have hb : (x.b : ℤ) = y.b := congrArg (fun z : ℚ × ℚ => z.2.num) h
  have hc : x.c = y.c := congrArg (fun z : ℚ × ℚ => z.1.den) h
  cases x
  cases y
  simp_all

theorem remark42_bounded_conductor_of_sUnits (F : TateLevelFrickeForms)
    (units : RationalSUnitFiniteness) : Remark42BoundedConductor F.bsdInvariants := by
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let S := Finset.Icc 2 (2*M)
  apply Set.Finite.of_injOn (f := scaledTriple) (t := {x : ℚ × ℚ | SupportedRationalUnit S x.1 ∧
    SupportedRationalUnit S x.2 ∧ x.1 + x.2 = 1}) _ scaledTriple_injective.injOn (units S)
  intro t ht
  have hN : curveAlgorithmicConductor (freyCurve t) ≤ M := by
    exact_mod_cast (show (curveAlgorithmicConductor (freyCurve t) : ℝ) < B from ht).trans hM |>.le
  have hprod := mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
  have hsub (n : ℕ) (hn : n ∣ t.a*t.b*t.c) : n.primeFactors ⊆ S := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hrad : p ∣ t.rad := (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hpp hprod).mpr
      ((Nat.dvd_of_mem_primeFactors hp).trans hn)
    have hn' := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.pos_of_ne_zero
      (curveAlgorithmicConductor_ne_zero (freyCurve t)))) (hrad.trans (abcRad_dvd_twice_algorithmicConductor t))
    exact Finset.mem_Icc.mpr ⟨hpp.two_le, hn'.trans (Nat.mul_le_mul_left 2 hN)⟩
  let x := (scaledTriple t).1
  let y := (scaledTriple t).2
  have hx : x = (t.a : ℚ) / t.c := by simpa [x, scaledTriple] using x.num_div_den.symm
  have hy : y = (t.b : ℚ) / t.c := by simpa [y, scaledTriple] using y.num_div_den.symm
  have a := t.a_pos
  have b := t.b_pos
  have c := t.c_pos
  have hc := hsub t.c (dvd_mul_left ..)
  change SupportedRationalUnit S x ∧ SupportedRationalUnit S y ∧ x+y=1
  refine ⟨⟨by rw [hx]; positivity, ?_, hc⟩, ⟨by rw [hy]; positivity, ?_, hc⟩, ?_⟩
  · exact hsub t.a ((dvd_mul_right ..).trans (dvd_mul_right ..))
  · exact hsub t.b ((dvd_mul_left ..).trans (dvd_mul_right ..))
  · rw [hx, hy, ← add_div, ← Nat.cast_add, t.add_eq, div_self (by positivity)]

/-- Roth–Ridout at the three marked finite-place targets implies the exact
bounded-conductor finiteness needed in Remark 4.2. -/
theorem remark42_bounded_conductor_of_ridout (F : TateLevelFrickeForms)
    (hr : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∀ α ∈ ({0,1/2} : Finset ℚ),
      ∀ τ : S → Fin 3, (AbcTriple.ridoutSolutions S α τ).Finite) :
    Remark42BoundedConductor F.bsdInvariants := by
  intro B
  obtain ⟨M, hM⟩ := exists_nat_gt B
  let S := (Finset.Icc 2 (2*M)).filter Nat.Prime
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime := (Finset.mem_filter.mp hp).2
  apply (AbcTriple.finite_triples_of_ridout S hS (hr S hS)).subset
  intro t ht p hp
  have hN : curveAlgorithmicConductor (freyCurve t) ≤ M := by
    exact_mod_cast (show (curveAlgorithmicConductor (freyCurve t) : ℝ) < B from ht).trans hM |>.le
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hprod := mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
  have hd : p ∣ t.rad := (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hprime hprod).mpr
    (Nat.dvd_of_mem_primeFactors hp)
  have hpN := hd.trans (abcRad_dvd_twice_algorithmicConductor t)
  have hpos := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero (freyCurve t))
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hprime.two_le,
    (Nat.le_of_dvd (Nat.mul_pos (by decide) hpos) hpN).trans (Nat.mul_le_mul_left 2 hN)⟩, hprime⟩

/-- Remark 4.2 with the actual conductor, twists, Sha and double series. -/
theorem remark42_of_sUnits_and_average_sha (F : TateLevelFrickeForms)
    (hLin : Hypothesis12 F.paperDoubleDirichlet) (bsd : Remark42BSD F.bsdInvariants)
    (hrank : ∀ E, F.bsdInvariants.centralValue E ≠ 0 → Finite E.val.toAffine.Point)
    {u : ℝ} (hu : 0 < u) (avg : Remark42AverageSha F.bsdInvariants u)
    (units : RationalSUnitFiniteness)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ b : ℝ, 0 < b ∧ ∀ t,
      b * (curveAlgorithmicConductor (freyCurve t) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (freyCurve t)) :
    AbcConjecture := by
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  exact remark42_abc_of_average_sha _ M hLin (F.freyEstimates _ _ _) bsd hrank hu avg
    (remark42_bounded_conductor_of_sUnits F units) lower

end
end AbcLFunctions
