import AbcLFunctions.FreyResidueLower

/-! Restricting the Frey-curve use of the residue estimate to triples whose
product is divisible by sixteen suffices for Theorem 1.3. -/

namespace AbcLFunctions
open UniqueFactorizationMonoid
noncomputable section

/-- The primitive triple with outer entries a⁴ and c⁴. -/
def AbcTriple.fourthPower (t : AbcTriple) : AbcTriple := by
  let B := t.b*(t.c+t.a)*(t.c^2+t.a^2)
  have hsum : t.a^4+B = t.c^4 := by dsimp [B]; rw [← t.add_eq]; ring
  have hac := (t.coprime_ac.pow_left 4).pow_right 4
  have hab : (t.a^4).Coprime B := Nat.coprime_self_add_right.mp (hsum ▸ hac)
  exact ⟨t.a^4,B,t.c^4,pow_pos t.a_pos _,by
    have := t.a_pos
    have := t.b_pos
    dsimp [B]; positivity,hsum,hab,hac,
    hsum ▸ Nat.coprime_add_self_right.mpr hab.symm⟩

theorem AbcTriple.sixteen_dvd_fourthPower (t : AbcTriple) :
    16 ∣ t.fourthPower.a*t.fourthPower.b*t.fourthPower.c := by
  have residues : ∀ x : ZMod 16, x^4 = 0 ∨ x^4 = 1 := by decide
  apply (ZMod.natCast_eq_zero_iff _ 16).mp
  have h := congrArg (fun n : ℕ => (n : ZMod 16)) t.fourthPower.add_eq
  change ((t.a^4+t.fourthPower.b : ℕ) : ZMod 16) = ((t.c^4 : ℕ) : ZMod 16) at h
  change ((t.a^4*t.fourthPower.b*t.c^4 : ℕ) : ZMod 16) = 0
  push_cast at h ⊢
  have hb : (t.fourthPower.b : ZMod 16) = (t.c : ZMod 16)^4 - (t.a : ZMod 16)^4 := by
    linear_combination h
  rw [hb]
  rcases residues t.a with ha | ha <;> rcases residues t.c with hc | hc <;> simp [ha,hc]

theorem AbcTriple.rad_fourthPower_le (t : AbcTriple) :
    t.fourthPower.rad ≤ 4*t.c^3*t.rad := by
  let L := (t.c+t.a)*(t.c^2+t.a^2)
  have ha := t.a_pos
  have hb := t.b_pos
  have hc := t.c_pos
  have hL : 0 < L := by dsimp [L]; positivity
  have hd : t.fourthPower.a*t.fourthPower.b*t.fourthPower.c ∣ (t.a*t.b*t.c*L)^4 :=
    ⟨(t.b*L)^3, by change _ = t.a^4*(t.b*(t.c+t.a)*(t.c^2+t.a^2))*t.c^4*_; dsimp [L]; ring⟩
  have hr := radical_dvd_radical hd (by positivity)
  rw [radical_pow _ (by decide)] at hr
  have hrad : t.fourthPower.rad ∣ t.rad*L :=
    hr.trans (radical_mul_dvd.trans (mul_dvd_mul_left _ radical_dvd_self))
  have hac : t.a ≤ t.c := t.add_eq ▸ Nat.le_add_right _ _
  have hbound : L ≤ (t.c+t.c)*(t.c^2+t.c^2) :=
    Nat.mul_le_mul (Nat.add_le_add_left hac _) (Nat.add_le_add_left (Nat.pow_le_pow_left hac 2) _)
  have := Nat.le_of_dvd (Nat.mul_pos t.one_le_rad hL) hrad
  calc
    _ ≤ t.rad*L := this
    _ ≤ t.rad*((t.c+t.c)*(t.c^2+t.c^2)) := Nat.mul_le_mul_left _ hbound
    _ = _ := by ring

/-- A uniform abc inequality on the fourth-power triples implies abc for all
primitive positive triples. The exponent used on the image is ε/(4+3ε). -/
theorem abc_of_fourthPower (h : ∀ η : ℝ, 0 < η → ∃ A : ℝ, 0 < A ∧ ∀ t : AbcTriple,
    (t.fourthPower.c:ℝ) ≤ A*(t.fourthPower.rad:ℝ)^(1+η)) : AbcConjecture := by
  intro ε hε
  let η := ε/(4+3*ε)
  let q := 1-3*η
  have hden : 0 < 4+3*ε := by positivity
  have hη : 0 < η := div_pos hε hden
  have hqid : q*(4+3*ε) = 4 := by dsimp [q,η]; field_simp; ring
  have hq : 0 < q := by by_contra! hn; linarith [mul_nonpos_of_nonpos_of_nonneg hn hden.le]
  have hfrac : (1+η)*q⁻¹ = 1+ε := by
    rw [← div_eq_mul_inv,div_eq_iff hq.ne']
    dsimp [q,η]; field_simp; ring
  obtain ⟨A,hA,H⟩ := h η hη
  let K := A*4^(1+η)
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K^q⁻¹,by positivity,fun t => ?_⟩
  let c : ℝ := t.c
  let R : ℝ := t.rad
  have hc : 0 < c := Nat.cast_pos.mpr t.c_pos
  have hR : 0 < R := Nat.cast_pos.mpr t.one_le_rad
  have hrad : (t.fourthPower.rad:ℝ) ≤ 4*c^3*R := by
    dsimp only [c,R]
    exact_mod_cast t.rad_fourthPower_le
  have h₀ : c^4 ≤ A*(4*c^3*R)^(1+η) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hrad (by positivity)) hA.le)
    simpa only [show t.fourthPower.c = t.c^4 from rfl,Nat.cast_pow] using H t
  have hc4 : c^q*c^(3*(1+η)) = c^4 := by
    rw [← Real.rpow_add hc, show q+3*(1+η)=4 by dsimp [q]; ring,Real.rpow_ofNat]
  have h₁ : c^q ≤ K*R^(1+η) := by
    apply le_of_mul_le_mul_right (a := c^(3*(1+η))) _ (Real.rpow_pos_of_pos hc _)
    rw [hc4]
    apply h₀.trans_eq
    rw [Real.mul_rpow (by positivity) hR.le,Real.mul_rpow (by norm_num) (by positivity),
      ← Real.rpow_natCast_mul hc.le]
    dsimp [K]; ring
  have h₂ := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _) h₁ (inv_pos.mpr hq).le
  rwa [Real.rpow_rpow_inv hc.le hq.ne',Real.mul_rpow hK.le (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le,hfrac] at h₂

private def fourthArithmetic (I : CurveInvariants) : FreyArithmeticData AbcTriple ℤ :=
  let A := freyArithmetic I
  let g := AbcTriple.fourthPower
  ⟨A.height ∘ g,A.conductor ∘ g,A.radical ∘ g,A.twistSize ∘ g,A.twistConductor ∘ g,
    A.centralValue ∘ g,A.sha ∘ g,A.period ∘ g,A.tamagawa ∘ g,A.torsion ∘ g,
    A.discriminant ∘ g,A.admissible ∘ g⟩

private theorem fourthArithmetic_estimates {I : CurveInvariants} (H : (freyArithmetic I).Estimates) :
    (fourthArithmetic I).Estimates where
  height_one_le t := H.height_one_le t.fourthPower
  conductor_one_le t := H.conductor_one_le t.fourthPower
  radical_one_le t := H.radical_one_le t.fourthPower
  size_one_le t := H.size_one_le t.fourthPower
  twistConductor_nonneg t := H.twistConductor_nonneg t.fourthPower
  sha_nonneg t := H.sha_nonneg t.fourthPower
  period_nonneg t := H.period_nonneg t.fourthPower
  tamagawa_nonneg t := H.tamagawa_nonneg t.fourthPower
  torsion_one_le t := H.torsion_one_le t.fourthPower
  discriminant_nonneg t := H.discriminant_nonneg t.fourthPower
  conductor_le := by
    obtain ⟨K,hK,h⟩ := H.conductor_le
    exact ⟨K,hK,fun t => h t.fourthPower⟩
  twistConductor_le := by
    obtain ⟨K,hK,h⟩ := H.twistConductor_le
    exact ⟨K,hK,fun t => h t.fourthPower⟩
  period_le := by
    obtain ⟨K,hK,h⟩ := H.period_le
    exact ⟨K,hK,fun t => h t.fourthPower⟩
  discriminant_le t := H.discriminant_le t.fourthPower
  tamagawa_le η hη := by
    obtain ⟨K,hK,h⟩ := H.tamagawa_le η hη
    exact ⟨K,hK,fun t => h t.fourthPower⟩

/-- For the main conditional implication, the full subpower estimate is
needed only along the images (a⁴,c⁴-a⁴,c⁴). -/
theorem theorem1_3_of_fourthPower_residues (F : TateLevelFrickeForms)
    (lower : ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ t : AbcTriple,
      let E := freyCurve t.fourthPower
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E)
    (hBSD : F.Hypothesis11) (hLin : Hypothesis12 F.paperDoubleDirichlet) : AbcConjecture := by
  let I := F.bsdInvariants
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  let curve (t : AbcTriple) := freyCurve t.fourthPower
  have htw := theorem3_1_for_family_with_loss_of_residue_lower M curve lower hLin
  have hb := F.bsdInvariants_hypothesis11 hBSD
  apply abc_of_fourthPower
  apply (fourthArithmetic I).theorem_4_1 (fourthArithmetic_estimates (F.freyEstimates _ _ _).toArithmetic)
  intro η hη
  obtain ⟨D,hD,B,hB,ht⟩ := htw η hη
  obtain ⟨S,hS,hsha⟩ := hb.goldfeldSzpiro η hη
  refine ⟨D,B,S,hD,hB,hS,fun t => ?_⟩
  obtain ⟨d,hd,hsize,hvalue⟩ := ht t
  have hN : (0:ℝ) < I.conductor (curve t) := by exact_mod_cast I.conductor_pos (curve t)
  have hn : I.centralValue (twistAt (curve t) d) ≠ 0 :=
    ((mul_pos hB (Real.rpow_pos_of_pos hN (-η))).trans_le hvalue).ne'
  exact ⟨d,⟨hd.1,hd.2.1⟩,hsize,hvalue,hsha _ hn,hb.bsd _ hn⟩

end
end AbcLFunctions
