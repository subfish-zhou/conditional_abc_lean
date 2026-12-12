import AbcLFunctions.EllipticColumnGrowth
import AbcLFunctions.SeriesOverlap
import AbcLFunctions.Projection

/-! The actual sign and unit square class of the elliptic column index. -/

namespace AbcLFunctions

open scoped BigOperators

noncomputable section

/-- The two labels on an actual column index in §§2.2 and 3.2. -/
def ellipticColumnSector {I : CurveInvariants} (E : RationalCurve)
    (i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j}) : CurveResidueSector I E :=
  (decide (0 < i.val.1), modUnitClass _ (ZMod.unitOfCoprime i.val.1.natAbs
    (DirichletSide.coprime_residueClassModulus E i.property.1.2.2)))

/-- Select one of the two signs and one actual local unit square class. -/
def ellipticColumnSectorWeight {I : CurveInvariants} (E : RationalCurve)
    (sector : CurveResidueSector I E) (i : ℤ × ℕ) : ℂ :=
  open Classical in
  if hi : SeriesIndex (I.conductor E) i then
    if ellipticColumnSector E ⟨i, hi⟩ = sector then 1 else 0
  else 0

theorem ellipticColumnSectorWeight_norm_le_one {I : CurveInvariants} (E : RationalCurve)
    (sector : CurveResidueSector I E) (i : ℤ × ℕ) : ‖ellipticColumnSectorWeight E sector i‖ ≤ 1 := by
  unfold ellipticColumnSectorWeight
  split_ifs <;> simp

theorem ellipticColumnSectorWeight_ne_zero_iff {I : CurveInvariants} (E : RationalCurve)
    (sector : CurveResidueSector I E) (i : {j : ℤ × ℕ // SeriesIndex (I.conductor E) j}) :
    ellipticColumnSectorWeight E sector i.val ≠ 0 ↔ ellipticColumnSector E i = sector := by
  classical
  simp only [ellipticColumnSectorWeight, dite_eq_left i.property]
  split_ifs <;> simp_all

/-- The actual sector projection in the signed squarefree-index coordinates
agrees with the projection in the original integer-index coordinates. -/
theorem ellipticColumn_sectorSum_eq_squarefreeSum {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (sector : CurveResidueSector I E) (s w : ℂ) :
    ellipticColumnSum P E (ellipticColumnSectorWeight E sector) (s, w) =
      ∑' i : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime (2 * I.conductor E)},
        (if modUnitClass _ (ZMod.unitOfCoprime i.val.1 (DirichletSide.coprime_residueClassModulus E
              (Nat.coprime_mul_iff_left.mp i.property.2.2).1)) = sector.2 then 1 else 0) *
          P.term E s w ((if sector.1 then (i.val.1 : ℤ) else -(i.val.1 : ℤ)), i.val.2) := by
  classical
  let W : ℕ → ℂ := fun n => if hn : n.Coprime (residueClassModulus I E) then
    if modUnitClass _ (ZMod.unitOfCoprime n hn) = sector.2 then 1 else 0 else 0
  unfold ellipticColumnSum
  refine Eq.trans ?_ ((DirichletSide.tsum_signedColumn_reindex P E sector.1 W s w).trans ?_)
  · apply tsum_congr
    intro i
    by_cases hi : SeriesIndex (I.conductor E) i
    · simp only [ellipticColumnSectorWeight, dite_eq_left hi, W,
        dite_eq_left (DirichletSide.coprime_residueClassModulus E hi.1.2.2)]
      by_cases hsign : decide (0 < i.1) = sector.1
      · simp [ellipticColumnSector, hsign, Prod.ext_iff]
      · simp [ellipticColumnSector, hsign, Prod.ext_iff]
    · simp [DirichletInputs.term, hi]
  · apply tsum_congr
    intro i
    dsimp only [W]
    rw [dite_eq_left (DirichletSide.coprime_residueClassModulus E (Nat.coprime_mul_iff_left.mp i.property.2.2).1)]

private theorem modUnitClass_pow_two (m : ℕ) (C : ModUnitSquareClass m) : C ^ (2 : ℕ) = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective (modUnitSquares m) C
  change modUnitClass m u ^ (2 : ℕ) = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr ⟨u, rfl⟩

/-- The paper's finite character projection for the actual signed elliptic
column. The sign is kept fixed and the characters resolve its unit classes. -/
theorem ellipticColumn_sectorSum_eq_character_average {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (sector : CurveResidueSector I E) (s w : ℂ)
    (hSum : Summable (fun i : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧
        (i.1 * i.2).Coprime (2 * I.conductor E)} =>
      ‖P.term E s w ((if sector.1 then (i.val.1 : ℤ) else -(i.val.1 : ℤ)), i.val.2)‖)) :
    letI : Finite (Additive (CurveResidueClasses I E)) :=
      Finite.of_surjective (modUnitClass (residueClassModulus I E))
        (QuotientGroup.mk'_surjective (modUnitSquares (residueClassModulus I E)))
    letI : Fintype (ProjectionChar (CurveResidueClasses I E)) :=
      @AddChar.instFintype (Additive (CurveResidueClasses I E)) ℂ inferInstance inferInstance ‹_›
    ellipticColumnSum P E (ellipticColumnSectorWeight E sector) (s, w) =
      (Fintype.card (CurveResidueClasses I E) : ℂ)⁻¹ *
        ∑ ψ : ProjectionChar (CurveResidueClasses I E), ψ (Additive.ofMul sector.2) *
          ∑' i : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime (2 * I.conductor E)},
            ψ (Additive.ofMul (modUnitClass _ (ZMod.unitOfCoprime i.val.1
                (DirichletSide.coprime_residueClassModulus E (Nat.coprime_mul_iff_left.mp i.property.2.2).1)))) *
              P.term E s w ((if sector.1 then (i.val.1 : ℤ) else -(i.val.1 : ℤ)), i.val.2) := by
  classical
  let hFinite : Finite (Additive (CurveResidueClasses I E)) := Finite.of_fintype (CurveResidueClasses I E)
  let J := {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1 * i.2).Coprime (2 * I.conductor E)}
  let classOf (i : J) : CurveResidueClasses I E := modUnitClass _ (ZMod.unitOfCoprime i.val.1
    (DirichletSide.coprime_residueClassModulus E (Nat.coprime_mul_iff_left.mp i.property.2.2).1))
  let value (i : J) := P.term E s w ((if sector.1 then (i.val.1 : ℤ) else -(i.val.1 : ℤ)), i.val.2)
  have hTerms (ψ : ProjectionChar (CurveResidueClasses I E)) :
      Summable (fun i => ψ (Additive.ofMul (classOf i)) * value i) :=
    hSum.of_norm_bounded fun i => by
      change ‖ψ (Additive.ofMul (classOf i)) * value i‖ ≤ ‖value i‖
      have hnorm := @AddChar.norm_apply ℂ inferInstance inferInstance inferInstance
        (Additive (CurveResidueClasses I E)) inferInstance hFinite ψ (Additive.ofMul (classOf i))
      rw [norm_mul, hnorm, one_mul]
  rw [ellipticColumn_sectorSum_eq_squarefreeSum P E sector s w]
  change (∑' i : J, (if classOf i = sector.2 then (1 : ℂ) else 0) * value i) = _
  simpa only [ite_mul, one_mul, zero_mul] using
    @project_tsum_of_exponent_two (CurveResidueClasses I E) inferInstance (curveResidueClasses_fintype I E)
      inferInstance J (modUnitClass_pow_two (residueClassModulus I E)) classOf value sector.2 hTerms

end

end AbcLFunctions
