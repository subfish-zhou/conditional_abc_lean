import AbcLFunctions.FreyGeometry

namespace AbcLFunctions

open WeierstrassCurve

private lemma numerator_pow_dvd_of_integral_scale {u : ℚ} (hu : u ≠ 0) {m : ℕ}
    {A B : ℤ} (h : (A : ℚ) = u⁻¹ ^ m * B) :
    u.num.natAbs ^ m ∣ B.natAbs := by
  have hnum : (u.num : ℚ) ≠ 0 := by exact_mod_cast Rat.num_ne_zero.mpr hu
  rw [← u.num_div_den, inv_div, div_pow] at h
  have hq : ((A : ℚ) * (u.num : ℚ) ^ m) = (B : ℚ) * (u.den : ℚ) ^ m := by
    rw [h]
    field_simp
  have hi : A * u.num ^ m = B * (u.den : ℤ) ^ m := by exact_mod_cast hq
  have hn := congrArg Int.natAbs hi
  simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn
  apply (u.reduced.pow m m).dvd_of_dvd_mul_right
  exact ⟨A.natAbs, by rw [← hn, mul_comm]⟩

private lemma freyFourthForm_odd (t : AbcTriple) :
    ¬ 2 ∣ t.a ^ 2 + t.a * t.b + t.b ^ 2 := by
  intro h
  have h' := (ZMod.natCast_eq_zero_iff (t.a ^ 2 + t.a * t.b + t.b ^ 2) 2).mpr h
  push_cast at h'
  have small (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
  rcases small t.a with ha | ha <;> rcases small t.b with hb | hb
  · have hdiv : 2 ∣ t.a.gcd t.b := Nat.dvd_gcd
        ((ZMod.natCast_eq_zero_iff _ _).mp ha) ((ZMod.natCast_eq_zero_iff _ _).mp hb)
    rw [t.coprime_ab.gcd_eq_one] at hdiv
    norm_num at hdiv
  all_goals norm_num [ha, hb] at h'
  exact (by decide : (3 : ZMod 2) ≠ 0) h'

private lemma freyFourthForm_not_dvd (t : AbcTriple) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ t.a * t.b * t.c) : ¬p ∣ t.a ^ 2 + t.a * t.b + t.b ^ 2 := by
  have h1 : (1 : ZMod p) ≠ 0 := fun h0 => hp.not_dvd_one
    ((ZMod.natCast_eq_zero_iff 1 p).mp (by simpa only [Nat.cast_one] using h0))
  have hunit := @freyTwist_c₄_zmod_ne_zero p ⟨hp⟩ t 1 hp2 (by simpa using h1) h
  rw [freyTwistIntegralModel_c₄] at hunit
  push_cast at hunit
  intro hq
  have hz := (ZMod.natCast_eq_zero_iff (t.a ^ 2 + t.a * t.b + t.b ^ 2) p).mpr hq
  push_cast at hz
  exact hunit (by rw [hz, mul_zero])

private lemma factorization_sixteen (p : ℕ) :
    (16 : ℕ).factorization p = if p = 2 then 4 else 0 := by
  rw [show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.factorization_pow, Nat.prime_two.factorization]
  by_cases hp : p = 2 <;> simp [hp]

private lemma factorization_freyForm {d n : ℕ} (hd : d ≠ 0) (hn : n ≠ 0) (e f p : ℕ) :
    (16 * d ^ e * n ^ f).factorization p =
      (if p = 2 then 4 else 0) + e * d.factorization p + f * n.factorization p := by
  rw [Nat.factorization_mul
      (mul_ne_zero (by decide) (pow_ne_zero _ hd)) (pow_ne_zero _ hn),
    Nat.factorization_mul (by decide) (pow_ne_zero _ hd),
    Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul, factorization_sixteen]
  simp

private lemma freyC₄_natAbs (t : AbcTriple) (d : ℤ) :
    (freyTwistIntegralModel t d).c₄.natAbs =
      16 * d.natAbs ^ 2 * (t.a ^ 2 + t.a * t.b + t.b ^ 2) := by
  rw [freyTwistIntegralModel_c₄, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow]
  have h : (t.a : ℤ) ^ 2 + (t.a : ℤ) * t.b + (t.b : ℤ) ^ 2 =
      ((t.a ^ 2 + t.a * t.b + t.b ^ 2 : ℕ) : ℤ) := by push_cast; rfl
  rw [h, Int.natAbs_natCast]
  rfl

private lemma freyΔ_natAbs (t : AbcTriple) (d : ℤ) :
    (freyTwistIntegralModel t d).Δ.natAbs =
      16 * d.natAbs ^ 6 * (t.a * t.b * t.c) ^ 2 := by
  rw [freyTwistIntegralModel_Δ, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow,
    Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
  rfl

/-- Any rational change of variables from the displayed squarefree Frey twist
to an integral equation has scale at most two in absolute value. -/
theorem freyTwist_integral_change_scale_le_two (t : AbcTriple) (d : ℤ) (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (C : VariableChange ℚ) (V : WeierstrassCurve ℤ)
    (hC : C • (freyTwistIntegralModel t d).baseChange ℚ = V.baseChange ℚ) :
    |(C.u : ℚ)| ≤ 2 := by
  let u : ℚ := C.u
  have hu : u ≠ 0 := C.u.ne_zero
  let k := u.num.natAbs
  let D := d.natAbs
  let A := t.a * t.b * t.c
  let B := t.a ^ 2 + t.a * t.b + t.b ^ 2
  have hk : k ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hu)
  have hD : D ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have ha := t.a_pos
  have hb := t.b_pos
  have hc := t.c_pos
  have hA : A ≠ 0 := by dsimp [A]; positivity
  have hB : B ≠ 0 := by dsimp [B]; positivity
  have hfour : k ^ 4 ∣ 16 * D ^ 2 * B := by
    have hh := (congrArg WeierstrassCurve.c₄ hC).symm
    rw [variableChange_c₄, baseChange, baseChange, map_c₄, map_c₄] at hh
    have hh' : (V.c₄ : ℚ) = u⁻¹ ^ 4 * (freyTwistIntegralModel t d).c₄ := by
      simpa only [algebraMap_int_eq, Int.coe_castRingHom, Units.val_inv_eq_inv_val] using hh
    have h := numerator_pow_dvd_of_integral_scale hu hh'
    rw [freyC₄_natAbs t d] at h
    exact h
  have htwelve : k ^ 12 ∣ 16 * D ^ 6 * A ^ 2 := by
    have hh := (congrArg WeierstrassCurve.Δ hC).symm
    rw [variableChange_Δ, baseChange, baseChange, map_Δ, map_Δ] at hh
    have hh' : (V.Δ : ℚ) = u⁻¹ ^ 12 * (freyTwistIntegralModel t d).Δ := by
      simpa only [algebraMap_int_eq, Int.coe_castRingHom, Units.val_inv_eq_inv_val] using hh
    have h := numerator_pow_dvd_of_integral_scale hu hh'
    rw [freyΔ_natAbs t d] at h
    exact h
  have hfac4 (p : ℕ) : 4 * k.factorization p ≤
      (if p = 2 then 4 else 0) + 2 * D.factorization p + B.factorization p := by
    have h := ((Nat.factorization_le_iff_dvd (pow_ne_zero 4 hk)
      (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 2 hD)) hB)).2 hfour) p
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, ← pow_one B,
      factorization_freyForm hD hB] at h
    simpa using h
  have hfac12 (p : ℕ) : 12 * k.factorization p ≤
      (if p = 2 then 4 else 0) + 6 * D.factorization p + 2 * A.factorization p := by
    have h := ((Nat.factorization_le_iff_dvd (pow_ne_zero 12 hk)
      (mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero 6 hD)) (pow_ne_zero 2 hA))).2 htwelve) p
    rw [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, factorization_freyForm hD hA] at h
    exact h
  have hsq := (Nat.squarefree_iff_factorization_le_one hD).mp hs
  have hp2 : k.factorization 2 ≤ 1 := by
    have h := hfac4 2
    have hz : B.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd (freyFourthForm_odd t)
    rw [show (if (2 : ℕ) = 2 then (4 : ℕ) else 0) = 4 by decide, hz, add_zero] at h
    have h' := hsq 2
    omega
  have hp' (p : ℕ) (hp : p ∈ k.primeFactors) : p = 2 := by
    obtain ⟨hp', hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hp2
    have hpk : 1 ≤ k.factorization p := (hp'.pow_dvd_iff_le_factorization hk).mp
      (by simpa only [pow_one] using hpdvd)
    have hd1 := hsq p
    by_cases hpA : p ∣ A
    · have h := hfac4 p
      have hz : B.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd
        (freyFourthForm_not_dvd t hp' hp2 hpA)
      rw [ite_eq_right hp2, zero_add, hz, add_zero] at h
      omega
    · have h := hfac12 p
      simp only [ite_eq_right hp2, zero_add, Nat.factorization_eq_zero_of_not_dvd hpA,
        mul_zero, add_zero] at h
      omega
  have hkle : k ≤ 2 := by
    by_cases hmem : 2 ∈ k.primeFactors
    · have heq : k.primeFactors = {2} := Finset.Subset.antisymm
        (fun p hp => Finset.mem_singleton.mpr (hp' p hp)) (Finset.singleton_subset_iff.mpr hmem)
      calc
        k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := Nat.prod_primeFactors_pow_factorization hk
        _ = 2 ^ k.factorization 2 := by simp [heq]
        _ ≤ 2 := by interval_cases k.factorization 2 <;> norm_num
    · have heq : k.primeFactors = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        (fun p hp => hmem ((hp' p hp) ▸ hp))
      calc
        k = ∏ p ∈ k.primeFactors, p ^ k.factorization p := Nat.prod_primeFactors_pow_factorization hk
        _ = 1 := by simp [heq]
        _ ≤ 2 := by decide
  have hden : (1 : ℚ) ≤ (u.den : ℚ) := by exact_mod_cast Nat.succ_le_of_lt u.den_pos
  calc
    |(C.u : ℚ)| = (k : ℚ) / (u.den : ℚ) := by
      change |u| = (u.num.natAbs : ℚ) / (u.den : ℚ)
      calc
        |u| = |(u.num : ℚ) / (u.den : ℚ)| := congrArg abs (u.num_div_den.symm)
        _ = _ := by
          rw [abs_div, abs_of_nonneg (show (0 : ℚ) ≤ (u.den : ℚ) from Nat.cast_nonneg _),
            ← Int.cast_abs, ← Nat.cast_natAbs]
    _ ≤ (k : ℚ) := div_le_self (Nat.cast_nonneg _) hden
    _ ≤ 2 := by exact_mod_cast hkle

end AbcLFunctions
