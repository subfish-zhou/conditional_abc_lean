import AbcLFunctions.ReflectionConductorSupport
import AbcLFunctions.LocalSquareClassEuler
import AbcLFunctions.SectorRepresentatives

namespace AbcLFunctions.DirichletSide
open IsDedekindDomain.HeightOneSpectrum
noncomputable section

private def reduceClass {m k : ℕ} (hk : k ∣ m) : UnitSquareClass m →* UnitSquareClass k :=
  QuotientGroup.lift _ ((unitSquareClassMap k).comp (ZMod.unitsMap hk)) (by
    rintro _ ⟨u, rfl⟩
    change unitSquareClassMap k (ZMod.unitsMap hk (u ^ 2)) = 1
    rw [map_pow, map_pow, unitSquareClass_sq])

private theorem reduceClass_primeComponent {m p k : ℕ} (hkm : k ∣ m) (hpk : ¬ p ∣ k)
    {h : UnitSquareClass m} (hh : h ∈ primeComponentClasses m p) :
    reduceClass hkm h = 1 := by
  obtain ⟨u, hu, rfl⟩ := hh
  change ZMod.unitsMap (Nat.ordCompl_dvd m p) u = 1 at hu
  have hkd := Nat.dvd_ordCompl_of_dvd_not_dvd hkm hpk
  change unitSquareClassMap k (ZMod.unitsMap hkm u) = 1
  rw [← ZMod.unitsMap_comp hkd (Nat.ordCompl_dvd m p), MonoidHom.comp_apply, hu, map_one, map_one]

private theorem representative_reduction {I : CurveInvariants} (E : RationalCurve)
    {k : ℕ} (hk : k ∣ residueClassModulus I E) (C : CurveResidueClasses I E) :
    let i := sectorRepresentative E (true, C)
    let hc := coprime_residueClassModulus E i.property.1.2.2
    unitSquareClassMap k (ZMod.unitOfCoprime i.val.1.natAbs (hc.coprime_dvd_right hk)) =
      reduceClass hk C := by
  let i := sectorRepresentative E (true, C)
  have hc := coprime_residueClassModulus E i.property.1.2.2
  have he : unitSquareClassMap _ (ZMod.unitOfCoprime i.val.1.natAbs hc) = C :=
    congrArg Prod.snd (sectorRepresentative_sector E (true, C))
  dsimp only
  refine Eq.trans ?_ (congrArg (reduceClass hk) he)
  change unitSquareClassMap k _ = unitSquareClassMap k (ZMod.unitsMap hk _)
  apply congrArg (unitSquareClassMap k)
  apply Units.ext
  change _ = ZMod.castHom hk (ZMod k) (ZMod.unitOfCoprime _ hc : ZMod _)
  simp [i]

private theorem representative_unit_square {I : CurveInvariants} (E : RationalCurve)
    {p k : ℕ} (hk : k ∣ residueClassModulus I E) (hpk : ¬ p ∣ k)
    {h : CurveResidueClasses I E} (hh : h ∈ primeComponentClasses _ p)
    (C : CurveResidueClasses I E) :
    let a := (sectorRepresentative E (true, h*C)).val.1.natAbs
    let b := (sectorRepresentative E (true, C)).val.1.natAbs
    ∃ u : (ZMod k)ˣ, (u : ZMod k)^2 * (b : ZMod k) = (a : ZMod k) := by
  let i := sectorRepresentative E (true, h*C)
  let j := sectorRepresentative E (true, C)
  let a := ZMod.unitOfCoprime i.val.1.natAbs
    ((coprime_residueClassModulus E i.property.1.2.2).coprime_dvd_right hk)
  let b := ZMod.unitOfCoprime j.val.1.natAbs
    ((coprime_residueClassModulus E j.property.1.2.2).coprime_dvd_right hk)
  have he : unitSquareClassMap k a = unitSquareClassMap k b := by
    rw [representative_reduction E hk (h*C), representative_reduction E hk C]
    exact ((reduceClass hk).map_mul h C).trans
      ((congrArg (fun x => x * reduceClass hk C) (reduceClass_primeComponent hk hpk hh)).trans
      (@one_mul (UnitSquareClass k) _ _))
  have hab : unitSquareClassMap k (a/b) = 1 := by rw [map_div, he, div_self']
  obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff (a/b)).mp hab
  change u^2 = a/b at hu
  refine ⟨u, ?_⟩
  simpa [a, b, i, j] using congrArg Units.val (eq_div_iff_mul_eq'.mp hu)

private theorem representative_pos {I : CurveInvariants} (E : RationalCurve)
    (C : CurveResidueClasses I E) : 0 < (sectorRepresentative E (true,C)).val.1 := by
  have h := congrArg Prod.fst (sectorRepresentative_sector E (true, C))
  exact of_decide_eq_true h

/-- Changing the component at an odd prime preserves the residue of the positive representative
modulo eight. All units modulo eight have square one. -/
theorem representative_natAbs_modEq_eight_of_primeComponent {I : CurveInvariants}
    (E : RationalCurve) {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    {h : CurveResidueClasses I E} (hh : h ∈ primeComponentClasses _ p)
    (C : CurveResidueClasses I E) :
    (sectorRepresentative E (true, h*C)).val.1.natAbs ≡
      (sectorRepresentative E (true, C)).val.1.natAbs [MOD 8] := by
  have h8 : 8 ∣ residueClassModulus I E := dvd_mul_right _ _
  have hp8 : ¬ p ∣ 8 := by
    change ¬ p ∣ 2^3
    exact fun hd => hp₂ ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd))
  obtain ⟨u, hu⟩ := representative_unit_square E h8 hp8 hh C
  have hs : ∀ v : (ZMod 8)ˣ, (v : ZMod 8)^2 = 1 := by decide
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa [hs] using hu.symm)

private theorem representative_padic_product_isSquare {I : CurveInvariants}
    (E : RationalCurve) {p q : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    [hq : Fact q.Prime] (hqp : q ≠ p) (hqN : q ∈ (2 * I.conductor E).primeFactors)
    {h : CurveResidueClasses I E} (hh : h ∈ primeComponentClasses _ p)
    (C : CurveResidueClasses I E) :
    let a := (sectorRepresentative E (true,h*C)).val.1
    let b := (sectorRepresentative E (true,C)).val.1
    IsSquare ((a*b : ℤ) : ℚ_[q]) := by
  let i := sectorRepresentative E (true,h*C)
  let j := sectorRepresentative E (true,C)
  let a := i.val.1
  let b := j.val.1
  change IsSquare ((a*b : ℤ) : ℚ_[q])
  have ha : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (representative_pos E (h*C)).le
  have hb : (b.natAbs : ℤ) = b := Int.natAbs_of_nonneg (representative_pos E C).le
  have huN := Nat.dvd_of_mem_primeFactors hqN
  have hnb : ¬ q ∣ b.natAbs :=
    hq.out.coprime_iff_not_dvd.mp (j.property.1.2.2.coprime_dvd_right huN).symm
  by_cases h₂ : q = 2
  · subst q
    have hmod : a ≡ b [ZMOD 8] := by
      rw [← ha, ← hb]
      exact_mod_cast representative_natAbs_modEq_eight_of_primeComponent E hp hp₂ hh C
    have hodd : ¬ (2:ℤ) ∣ b := fun hd => hnb (Int.natCast_dvd.mp hd)
    apply padicTwo_isSquare_intCast_of_eight_dvd_sub_one
    have hs : (1:ℤ) ≡ b*b [ZMOD 8] := by
      change 1 % 8 = (b*b) % 8
      rw [Int.mul_emod]
      have hres : b%8 = 1 ∨ b%8 = 3 ∨ b%8 = 5 ∨ b%8 = 7 := by omega
      rcases hres with e | e | e | e <;> norm_num [e]
    exact (hs.trans (hmod.mul_right b).symm).dvd
  have hqm : q ∣ residueClassModulus I E := by
    have hq' := (hq.out.dvd_mul.mp huN).resolve_left
      (fun hd => h₂ ((Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).mp hd))
    exact (Finset.dvd_prod_of_mem id (Finset.mem_erase.mpr
      ⟨h₂,hq.out.mem_primeFactors hq' (I.conductor_pos E).ne'⟩)).trans (dvd_mul_left _ 8)
  have hpq : ¬ p ∣ q := fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hp hq.out).mp hd).symm
  obtain ⟨u, hu⟩ := representative_unit_square E hqm hpq hh C
  change (u : ZMod q)^2 * (b.natAbs : ZMod q) = (a.natAbs : ZMod q) at hu
  have huc : (u : ZMod q)^2 * (b : ZMod q) = (a : ZMod q) := by
    rw [← ha, ← hb]
    simpa only [Int.cast_natCast] using hu
  have hna : ¬ q ∣ a.natAbs :=
    hq.out.coprime_iff_not_dvd.mp (i.property.1.2.2.coprime_dvd_right huN).symm
  apply padic_isSquare_intCast_of_congr_square h₂
  · intro hd
    rcases (Nat.prime_iff_prime_int.mp hq.out).dvd_mul.mp hd with h | h
    · exact hna (Int.natCast_dvd.mp h)
    · exact hnb (Int.natCast_dvd.mp h)
  · let t : ℤ := (u : ZMod q).val * b
    apply (ZMod.intCast_eq_intCast_iff (t^2) (a*b) q).mp
    simp only [t, Int.cast_pow, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [mul_pow, ← huc]
    ring

/-- Away from the changed component, the two positive parameters differ by a square in the
actual completion of the rational Euler place, including the place over two. -/
theorem representative_ratio_isSquare_of_primeComponent {I : CurveInvariants}
    (E : RationalCurve) {p : ℕ} (hp : p.Prime) (hp₂ : p ≠ 2)
    {h : CurveResidueClasses I E} (hh : h ∈ primeComponentClasses _ p)
    (C : CurveResidueClasses I E) (v : RationalEulerPlace)
    (hv : v ∈ rationalOmittedPlaces (2 * I.conductor E)) (hvp : rationalPlacePrime v ≠ p) :
    let a := (sectorRepresentative E (true,h*C)).val.1
    let b := (sectorRepresentative E (true,C)).val.1
    IsSquare ((a : v.adicCompletion ℚ) / (b : v.adicCompletion ℚ)) := by
  let a := (sectorRepresentative E (true,h*C)).val.1
  let b := (sectorRepresentative E (true,C)).val.1
  let K := v.adicCompletion ℚ
  let _ : Algebra ℚ (v.adicCompletion ℚ) :=
    instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
  let e := (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).symm.toRingEquiv
  let _ : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  let _ : Fact (rationalPlacePrime v).Prime := ⟨rationalPlacePrime_prime v⟩
  have hs := representative_padic_product_isSquare E hp hp₂ hvp (mem_rationalOmittedPlaces.mp hv) hh C
  have he : IsSquare ((a : K)*(b : K)) := by
    change IsSquare (((a*b : ℤ) : ℚ_[rationalPlacePrime v])) at hs
    simpa only [Int.cast_mul, map_mul, map_intCast] using IsSquare.map e hs
  obtain ⟨u, hu⟩ := he
  have hb : (b : K) ≠ 0 := Int.cast_ne_zero.mpr (representative_pos E C).ne'
  refine ⟨u / (b : K), ?_⟩
  change (a : K)/(b : K) = _
  rw [div_mul_div_comm, ← hu]
  field_simp [hb]

end
end AbcLFunctions.DirichletSide
