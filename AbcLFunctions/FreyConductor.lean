import AbcLFunctions.FreyGeometry

/-! Local reduction of squarefree Frey twists, including the ramified odd primes. -/

namespace AbcLFunctions

open WeierstrassCurve WithZero IsDedekindDomain.HeightOneSpectrum

noncomputable section

section Local

variable (R K : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]

local notation "v" => valuation K (IsDiscreteValuationRing.maximalIdeal R)

private lemma exp_one_le_of_one_lt {a : ℤᵐ⁰} (ha : 1 < a) : exp (1 : ℤ) ≤ a := by
  have h0 : a ≠ 0 := ne_of_gt (zero_lt_one.trans ha)
  have hh : 0 < log a := one_lt_exp_iff.mp (exp_log h0 ▸ ha)
  rw [← exp_log h0]
  exact exp_le_exp.mpr (by omega)

/-- An integral equation whose discriminant exponent is less than twelve is minimal. -/
theorem isMinimal_of_discriminant_val_gt_exp_neg_twelve (W : WeierstrassCurve K) [IsIntegral R W]
    (hΔ : exp (-12 : ℤ) < v W.Δ) : IsMinimal R W := by
  constructor
  refine ⟨by simpa, ?_⟩
  intro C hC _
  have hbound : v (C • W).Δ ≤ 1 := by
    rw [← integralModel_Δ_eq R (C • W)]
    exact valuation_le_one _ _
  rw [variableChange_Δ, map_mul, map_pow] at hbound
  have hu : v (↑(C.u⁻¹) : K) ≤ 1 := by
    by_contra! h
    have hp : exp (12 : ℤ) ≤ v (↑(C.u⁻¹) : K) ^ 12 := by
      have hh := pow_le_pow_left₀ (exp_pos (a := (1 : ℤ))).le (exp_one_le_of_one_lt h) 12
      rw [← exp_nsmul] at hh
      simpa using hh
    have hh : 1 < v (↑(C.u⁻¹) : K) ^ 12 * v W.Δ := calc
      1 = exp (12 : ℤ) * exp (-12 : ℤ) := by rw [← exp_add]; norm_num
      _ < exp (12 : ℤ) * v W.Δ := mul_lt_mul_of_pos_left hΔ exp_pos
      _ ≤ _ := mul_le_mul_of_nonneg_right hp zero_le
    exact (not_lt_of_ge hbound) hh
  apply Subtype.coe_le_coe.mp
  simp only [valuation_Δ_aux_eq_of_isIntegral, one_smul, variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)

/-- An integral equation whose fourth-invariant exponent is less than four is minimal. -/
theorem isMinimal_of_c₄_val_gt_exp_neg_four (W : WeierstrassCurve K) [IsIntegral R W]
    (hc : exp (-4 : ℤ) < v W.c₄) : IsMinimal R W := by
  constructor
  refine ⟨by simpa, ?_⟩
  intro C hC _
  have hbound : v (C • W).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq R (C • W)]
    exact valuation_le_one _ _
  rw [variableChange_c₄, map_mul, map_pow] at hbound
  have hu : v (↑(C.u⁻¹) : K) ≤ 1 := by
    by_contra! h
    have hp : exp (4 : ℤ) ≤ v (↑(C.u⁻¹) : K) ^ 4 := by
      have hh := pow_le_pow_left₀ (exp_pos (a := (1 : ℤ))).le (exp_one_le_of_one_lt h) 4
      rw [← exp_nsmul] at hh
      simpa using hh
    have hh : 1 < v (↑(C.u⁻¹) : K) ^ 4 * v W.c₄ := calc
      1 = exp (4 : ℤ) * exp (-4 : ℤ) := by rw [← exp_add]; norm_num
      _ < exp (4 : ℤ) * v W.c₄ := mul_lt_mul_of_pos_left hc exp_pos
      _ ≤ _ := mul_le_mul_of_nonneg_right hp zero_le
    exact (not_lt_of_ge hbound) hh
  apply Subtype.coe_le_coe.mp
  simp only [valuation_Δ_aux_eq_of_isIntegral, one_smul, variableChange_Δ, map_mul, map_pow]
  exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)

end Local

section Padic

variable {p : ℕ} [Fact p.Prime]

local notation "P" => IsDiscreteValuationRing.maximalIdeal ℤ_[p]
local notation "v" => valuation ℚ_[p] P

private lemma padicMaximalIdeal_asIdeal :
    (P).asIdeal = Ideal.span {(p : ℤ_[p])} :=
  PadicInt.maximalIdeal_eq_span_p

/-- The canonical multiplicative valuation is normalized by `v(p)=exp(-1)`. -/
theorem padicCanonical_valuation_p : v (p : ℚ_[p]) = exp (-1 : ℤ) := by
  change v (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) = _
  rw [valuation_of_algebraMap, (P).intValuation_eq_exp_neg_multiplicity (NeZero.ne _)]
  have hm : multiplicity (P).asIdeal (Ideal.span {(p : ℤ_[p])}) = 1 := by
    rw [← padicMaximalIdeal_asIdeal (p := p)]
    exact multiplicity_self (.of_prime_left (P).prime (P).ne_bot)
  rw [hm]
  rfl

private lemma padicCanonical_valuation_eq_one_iff (x : ℤ) :
    v (x : ℚ_[p]) = 1 ↔ (x : ZMod p) ≠ 0 := by
  change v (algebraMap ℤ_[p] ℚ_[p] (x : ℤ_[p])) = 1 ↔ _
  rw [valuation_eq_one_iff_notMem]
  change (x : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p] ↔ _
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast]

/-- Comparison of the normalized valuation with integer prime factorization. -/
theorem padicCanonical_valuation_intCast (x : ℤ) (hx : x ≠ 0) :
    v (x : ℚ_[p]) = exp (-(x.natAbs.factorization p : ℤ)) := by
  let z : ℤ_[p] := x
  have hz : z ≠ 0 := by dsimp [z]; exact Int.cast_ne_zero.mpr hx
  let U := PadicInt.unitCoeff hz
  have hU : v (algebraMap ℤ_[p] ℚ_[p] (U : ℤ_[p])) = 1 := by
    rw [valuation_eq_one_iff_notMem]
    change (U : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p]
    rw [IsLocalRing.mem_maximalIdeal]
    exact not_not_intro U.isUnit
  have hval : z.valuation = x.natAbs.factorization p := by
    rw [Nat.factorization_def _ (Fact.out : p.Prime)]
    have h : (z.valuation : ℤ) = padicValInt p x := by
      rw [← PadicInt.valuation_coe, show (z : ℚ_[p]) = (x : ℚ_[p]) from rfl,
        Padic.valuation_intCast]
    exact_mod_cast h
  change v (algebraMap ℤ_[p] ℚ_[p] z) = _
  have h := congrArg (fun b : ℤ_[p] => v (algebraMap ℤ_[p] ℚ_[p] b)) (PadicInt.unitCoeff_spec hz)
  change v (algebraMap ℤ_[p] ℚ_[p] z) =
    v (algebraMap ℤ_[p] ℚ_[p] ((U : ℤ_[p]) * (p : ℤ_[p]) ^ z.valuation)) at h
  rw [map_mul, map_mul, map_pow, map_pow, hU, one_mul, hval] at h
  change _ = v (p : ℚ_[p]) ^ _ at h
  rw [padicCanonical_valuation_p, ← exp_nsmul] at h
  simpa using h

private lemma squarefree_twisting_val (d : ℤ) (hd : d ≠ 0) (hs : Squarefree d.natAbs)
    (hpd : (p : ℤ) ∣ d) :
    v (d : ℚ_[p]) = exp (-1 : ℤ) := by
  have h0 : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hle := (Nat.squarefree_iff_factorization_le_one h0).mp hs p
  have hge : 1 ≤ d.natAbs.factorization p := (Fact.out : p.Prime).pow_dvd_iff_le_factorization h0
    |>.mp (by simpa using Int.natCast_dvd.mp hpd)
  rw [padicCanonical_valuation_intCast d hd, le_antisymm hle hge]
  rfl

private def twistPadic (t : AbcTriple) (d : ℤ) : WeierstrassCurve ℚ_[p] :=
  (freyTwistIntegralModel t d).baseChange ℚ_[p]

private instance twistPadic_integral (t : AbcTriple) (d : ℤ) :
    IsIntegral ℤ_[p] (twistPadic (p := p) t d) := by
  refine ⟨(freyTwistIntegralModel t d).baseChange ℤ_[p], ?_⟩
  ext
  all_goals simp [twistPadic, baseChange]

private lemma twistPadic_Δ (t : AbcTriple) (d : ℤ) :
    (twistPadic (p := p) t d).Δ = (d : ℚ_[p]) ^ 6 * (twistPadic (p := p) t 1).Δ := by
  simp only [twistPadic, baseChange, map_Δ, freyTwistIntegralModel_Δ,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, one_pow, mul_one]
  ring

private lemma twistPadic_c₄ (t : AbcTriple) (d : ℤ) :
    (twistPadic (p := p) t d).c₄ = (d : ℚ_[p]) ^ 2 * (twistPadic (p := p) t 1).c₄ := by
  simp only [twistPadic, baseChange, map_c₄, freyTwistIntegralModel_c₄,
    algebraMap_int_eq, Int.coe_castRingHom, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, one_pow, mul_one]
  ring

/-- If (p ∣  d) and (p ∤  abc), the discriminant valuation of the displayed
twist equation is exactly six. -/
theorem freyTwist_ramified_good_discriminant_val (t : AbcTriple) (d : ℤ) (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (hp2 : p ≠ 2) (hpd : (p : ℤ) ∣ d)
    (hgood : ¬ p ∣ t.a * t.b * t.c) :
    v ((freyTwistIntegralModel t d).baseChange ℚ_[p]).Δ = exp (-6 : ℤ) := by
  change v (twistPadic (p := p) t d).Δ = _
  have hΔ : v (twistPadic (p := p) t 1).Δ = 1 :=
    (freyTwist_hasGoodReduction t 1 hp2 (by simp) hgood).goodReduction
  rw [twistPadic_Δ, map_mul, map_pow, squarefree_twisting_val d hd hs hpd, hΔ, mul_one, ← exp_nsmul]
  rfl

/-- If (p ∣  d) and (p ∣  abc), the fourth invariant valuation of the
displayed twist equation is exactly two. -/
theorem freyTwist_ramified_bad_c₄_val (t : AbcTriple) (d : ℤ) (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (hp2 : p ≠ 2) (hpd : (p : ℤ) ∣ d)
    (hbad : p ∣ t.a * t.b * t.c) :
    v ((freyTwistIntegralModel t d).baseChange ℚ_[p]).c₄ = exp (-2 : ℤ) := by
  change v (twistPadic (p := p) t d).c₄ = _
  have hc : v (twistPadic (p := p) t 1).c₄ = 1 :=
    (freyTwist_hasMultiplicativeReduction t 1 hp2 (by simp) hbad).multiplicativeReduction
  rw [twistPadic_c₄, map_mul, map_pow, squarefree_twisting_val d hd hs hpd, hc, mul_one, ← exp_nsmul]
  rfl

/-- The displayed Frey twist gives additive reduction and is already minimal at
every odd prime dividing its nonzero squarefree twisting parameter. -/
theorem freyTwist_hasAdditiveReduction_at_ramified (t : AbcTriple) (d : ℤ) (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (hp2 : p ≠ 2) (hpd : (p : ℤ) ∣ d) :
    HasAdditiveReduction ℤ_[p] ((freyTwistIntegralModel t d).baseChange ℚ_[p]) := by
  change HasAdditiveReduction ℤ_[p] (twistPadic (p := p) t d)
  have hΔ₀ : v (twistPadic (p := p) t 1).Δ ≤ 1 := by
    rw [← integralModel_Δ_eq ℤ_[p] (twistPadic (p := p) t 1)]
    exact valuation_le_one _ _
  have hc₀ : v (twistPadic (p := p) t 1).c₄ ≤ 1 := by
    rw [← integralModel_c₄_eq ℤ_[p] (twistPadic (p := p) t 1)]
    exact valuation_le_one _ _
  have hΔ : v (twistPadic (p := p) t d).Δ < 1 := by
    rw [twistPadic_Δ, map_mul, map_pow, squarefree_twisting_val d hd hs hpd, ← exp_nsmul]
    exact (mul_le_of_le_one_right zero_le hΔ₀).trans_lt (exp_lt_one_iff.mpr (by decide))
  have hc : v (twistPadic (p := p) t d).c₄ < 1 := by
    rw [twistPadic_c₄, map_mul, map_pow, squarefree_twisting_val d hd hs hpd, ← exp_nsmul]
    exact (mul_le_of_le_one_right zero_le hc₀).trans_lt (exp_lt_one_iff.mpr (by decide))
  have hm : IsMinimal ℤ_[p] (twistPadic (p := p) t d) := by
    by_cases hb : p ∣ t.a * t.b * t.c
    · apply isMinimal_of_c₄_val_gt_exp_neg_four ℤ_[p] ℚ_[p]
      change exp (-4 : ℤ) < v ((freyTwistIntegralModel t d).baseChange ℚ_[p]).c₄
      rw [freyTwist_ramified_bad_c₄_val t d hd hs hp2 hpd hb]
      exact exp_lt_exp.mpr (by decide)
    · apply isMinimal_of_discriminant_val_gt_exp_neg_twelve ℤ_[p] ℚ_[p]
      change exp (-12 : ℤ) < v ((freyTwistIntegralModel t d).baseChange ℚ_[p]).Δ
      rw [freyTwist_ramified_good_discriminant_val t d hd hs hp2 hpd hb]
      exact exp_lt_exp.mpr (by decide)
  exact {toIsMinimal := hm, badReduction := hΔ, additiveReduction := hc}

end Padic
end
end AbcLFunctions
