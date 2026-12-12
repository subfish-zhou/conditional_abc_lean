import AbcLFunctions.FreyTate
import AbcLFunctions.FreyReduction
import AbcLFunctions.FreyGoodEulerSupport
import AbcLFunctions.RamifiedGoodTwist
import TauCeti.AlgebraicGeometry.EllipticCurve.FreyCurve.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.LocalIndex
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
import TauCeti.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.LocalizationAtPrime
import Mathlib.Data.ZMod.QuotientRing

namespace AbcLFunctions

noncomputable section

open WeierstrassCurve IsDedekindDomain IsDiscreteValuationRing

def integerPrimePlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp), by simpa using hp.ne_zero⟩

local notation "R(" p "," hp ")" =>
  Localization.AtPrime (HeightOneSpectrum.asIdeal (integerPrimePlace p hp))

private theorem integerPrimePlace_uniformizer (p : ℕ) (hp : p.Prime) :
    Irreducible (algebraMap ℤ R(p,hp) (p : ℤ)) :=
  (integerPrimePlace p hp).irreducible_algebraMap_localizationAtPrime_of_prime
    (Nat.prime_iff_prime_int.mp hp) (Ideal.mem_span_singleton_self _)

private theorem integerPrimePlace_pow_dvd_iff (p : ℕ) (hp : p.Prime) (n : ℕ) (x : ℤ) :
    (algebraMap ℤ R(p,hp) (p : ℤ)) ^ n ∣ algebraMap ℤ R(p,hp) x ↔ (p : ℤ) ^ n ∣ x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (integerPrimePlace p hp).asIdeal.primeCompl y
    have he : x * (s : ℤ) = (p : ℤ) ^ n * a := by
      apply IsLocalization.injective R(p,hp) (integerPrimePlace p hp).asIdeal.primeCompl_le_nonZeroDivisors
      simp only [map_mul, map_pow]
      rw [hy, mul_assoc, hs]
    exact (Nat.prime_iff_prime_int.mp hp).pow_dvd_of_dvd_mul_left n
      (fun h => s.property (Ideal.mem_span_singleton.mpr h)) ⟨a, by simpa [mul_comm] using he⟩
  · intro h
    simpa using map_dvd (algebraMap ℤ R(p,hp)) h

private theorem integerPrimePlace_addVal (p : ℕ) (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    addVal R(p,hp) (algebraMap ℤ R(p,hp) x) = (x.natAbs.factorization p : ℕ∞) := by
  apply ENat.eq_of_forall_natCast_le_iff
  intro n
  calc
    (n : ℕ∞) ≤ addVal R(p,hp) (algebraMap ℤ R(p,hp) x) ↔ (p : ℤ) ^ n ∣ x := by
      rw [← (integerPrimePlace_uniformizer p hp).addVal_pow n, addVal_le_iff_dvd,
        integerPrimePlace_pow_dvd_iff]
    _ ↔ (n : ℕ∞) ≤ (x.natAbs.factorization p : ℕ∞) := by
      rw [ENat.natCast_le_natCast, ← Int.natCast_pow, Int.natCast_dvd]
      exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)

private theorem integerPrimePlace_ogg_of_terminal {W : WeierstrassCurve ℤ} {p : ℕ} (hp : p.Prime)
    [(W.baseChange ℚ).IsElliptic] {S : TauCeti.ReductionSymbol} (h : W.IsTateTerminal (p : ℤ) S) :
    ((W.baseChange ℚ).algorithmicOggExponent R(p,hp) : ℤ) =
      S.algorithmicOggExponent (W.Δ.natAbs.factorization p) := by
  have hf := (isTateTerminal_map_iff (algebraMap ℤ R(p,hp))
    (fun n x => integerPrimePlace_pow_dvd_iff p hp n x)).2 h
  change (W.baseChange R(p,hp)).IsTateTerminal (algebraMap ℤ R(p,hp) (p : ℤ)) S at hf
  have hx : ((W.baseChange R(p,hp)).baseChange ℚ) = W.baseChange ℚ := by
    ext <;> simp [baseChange]
  have hminimal := hf.isMinimal_baseChange (K := ℚ) (integerPrimePlace_uniformizer p hp)
  let _ : IsMinimal R(p,hp) ((W.baseChange R(p,hp)).baseChange ℚ) := hminimal
  have he : (1 : VariableChange ℚ) • W.baseChange ℚ = (W.baseChange R(p,hp)).baseChange ℚ := by
    simpa using hx.symm
  have hΔ : W.Δ ≠ 0 := by
    intro hz
    exact (IsElliptic.isUnit (W := W.baseChange ℚ)).ne_zero (by simp [baseChange, map_Δ, hz])
  have hv := localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
    R(p,hp) (W.baseChange ℚ) 1 he
  have hv' : (W.baseChange ℚ).localMinimalDiscriminantValuation R(p,hp) =
      W.Δ.natAbs.factorization p := by
    simp only [baseChange, map_Δ, integerPrimePlace_addVal p hp hΔ] at hv
    exact ENat.natCast_inj.mp hv
  rw [natCast_algorithmicOggExponent, reductionSymbol_eq_of_isTateTerminal 1 he
    (integerPrimePlace_uniformizer p hp) hf, hv']

/-- The exponent returned by Tate's algorithm over the localization at the prime `p`. -/
noncomputable def curveOggExponent (E : RationalCurve) (p : ℕ) (hp : p.Prime) : ℕ := by
  letI : E.val.IsElliptic := E.property
  exact E.val.algorithmicOggExponent R(p,hp)

/-- The norm of the conductor ideal computed from Tate's algorithm. -/
noncomputable def curveAlgorithmicConductor (E : RationalCurve) : ℕ := by
  letI : E.val.IsElliptic := E.property
  exact Ideal.absNorm (algorithmicConductor ℤ E.val)

theorem curveAlgorithmicConductor_ne_zero (E : RationalCurve) :
    curveAlgorithmicConductor E ≠ 0 := by
  let _ : E.val.IsElliptic := E.property
  exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_iff_ne_zero.mpr (algorithmicConductor_ne_bot ℤ E.val))

theorem curveAlgorithmicConductor_factorization (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    (curveAlgorithmicConductor E).factorization p = curveOggExponent E p hp := by
  let _ : E.val.IsElliptic := E.property
  have h (n : ℕ) : n ≤ (curveAlgorithmicConductor E).factorization p ↔
      n ≤ curveOggExponent E p hp := by
    exact ((hp.pow_dvd_iff_le_factorization (curveAlgorithmicConductor_ne_zero E)).symm.trans
      (pow_dvd_absNorm_algorithmicConductor_iff (E := E.val)
        (v := integerPrimePlace p hp) rfl n))
  exact le_antisymm ((h _).mp le_rfl) ((h _).mpr le_rfl)

private theorem oggExponent_congr {p : ℕ} (hp : p.Prime) {W W' : WeierstrassCurve ℚ}
    [W.IsElliptic] [W'.IsElliptic] (h : W = W') :
    W.algorithmicOggExponent R(p,hp) = W'.algorithmicOggExponent R(p,hp) := by
  subst W'
  rfl

private theorem factorization_sixteen_odd {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (16 : ℕ).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  rw [show (16 : ℕ) = 2 ^ 4 by decide]
  intro h
  exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)

/-- Tate's algorithm returns type `I₀*` at an odd prime which divides the squarefree twist
parameter and does not divide `abc`. Its local algorithmic conductor exponent is two. -/
theorem freyTwist_ogg_at_ramified_good (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : (p : ℤ) ∣ d) (hgood : ¬p ∣ t.a * t.b * t.c) :
    curveOggExponent (twistAt (freyCurve t) d) p hp = 2 := by
  let W := freyTwistIntegralModel t d
  have hW := freyTwistIntegralModel_baseChange t d hd
  let _ : (W.baseChange ℚ).IsElliptic := hW ▸ (twistAt (freyCurve t) d).property
  have hterm : W.IsTateTerminal (p : ℤ) (.IStar 0) :=
    (isTateTerminal_IStar_zero).mpr (freyTwist_IStar_zero_tests t hd hs hp hpd hgood)
  have h := integerPrimePlace_ogg_of_terminal hp hterm
  have h16 := factorization_sixteen_odd hp hp2
  have hdv : d.natAbs.factorization p = 1 := by
    have hd₀ := Int.natAbs_ne_zero.mpr hd
    apply le_antisymm ((Nat.squarefree_iff_factorization_le_one hd₀).mp hs p)
    exact (hp.pow_dvd_iff_le_factorization hd₀).mp (by simpa using Int.natCast_dvd.mp hpd)
  have hval : W.Δ.natAbs.factorization p = 6 := by
    have ha : (t.a : ℤ) ≠ 0 := by exact_mod_cast t.a_pos.ne'
    have hb : (t.b : ℤ) ≠ 0 := by exact_mod_cast t.b_pos.ne'
    have hab : (t.a : ℤ) + t.b ≠ 0 := by
      rw [← Nat.cast_add, t.add_eq]
      exact_mod_cast t.c_pos.ne'
    have ha' := Nat.factorization_eq_zero_of_not_dvd (fun h => hgood (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left h t.b) t.c))
    have hb' := Nat.factorization_eq_zero_of_not_dvd (fun h => hgood (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h t.a) t.c))
    have hc' := Nat.factorization_eq_zero_of_not_dvd (fun h => hgood (dvd_mul_of_dvd_right h _))
    rw [show W = splitFreyModel _ _ d from rfl, splitFreyModel_discriminant_factorization
      ha hb hab hd, h16, hdv, ← Nat.cast_add, t.add_eq]
    simp [ha', hb', hc']
  rw [hval] at h
  have h₀ : (W.baseChange ℚ).algorithmicOggExponent R(p,hp) = 2 := by
    norm_num [TauCeti.ReductionSymbol.algorithmicOggExponent] at h
    exact_mod_cast h
  let _ : ((twistAt (freyCurve t) d).val).IsElliptic := (twistAt (freyCurve t) d).property
  exact (oggExponent_congr hp hW).symm.trans h₀

/-- At a prime dividing both `abc` and the twist parameter, the appropriate signed
split equation has type `I*(2 vₚ(abc))`. -/
theorem freyTwist_ogg_at_ramified_bad_general (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) {p : ℕ} (hp : p.Prime)
    (hpd : (p : ℤ) ∣ d) (hbad : p ∣ t.a * t.b * t.c) :
    curveOggExponent (twistAt (freyCurve t) d) p hp = (16 : ℕ).factorization p + 2 := by
  obtain ⟨A, B, C, hC, hpA, hpB, hpAB, hA, hB, hAB⟩ := freyTwist_collidingRoots t d hp hbad
  let W := splitFreyModel A B d
  have hC' : C.baseChange ℚ • (twistAt (freyCurve t) d).val = W.baseChange ℚ := by
    rw [← freyTwistIntegralModel_baseChange t d hd, baseChange_smul_baseChange, hC]
  let _ : ((twistAt (freyCurve t) d).val).IsElliptic := (twistAt (freyCurve t) d).property
  let _ : (W.baseChange ℚ).IsElliptic := hC' ▸ inferInstance
  have hr : 0 < A.natAbs.factorization p := by
    apply Nat.pos_of_ne_zero
    exact fun h => (hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hA)
      (Int.natCast_dvd.mp hpA)).ne' h
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have htest := splitFreyModel_evenStar_tests hp hA hB hd hs hpd hk hpB
  change (p : ℤ) ∣ W.a₁ ∧ (p : ℤ) ∣ W.a₂ ∧ ¬(p : ℤ) ^ 2 ∣ W.a₂ ∧
    (p : ℤ) ^ (k + 3) ∣ W.a₃ ∧ (p : ℤ) ^ (k + 3) ∣ W.a₄ ∧
    (p : ℤ) ^ (2 * k + 5) ∣ W.a₆ ∧
    ¬(p : ℤ) ^ (2 * k + 7) ∣ discrim W.a₂ W.a₄ W.a₆ at htest
  rcases htest with ⟨h₁, h₂, h₂', h₃, h₄, h₆, hdisc⟩
  have ht : W.IsTateTerminal (p : ℤ) (.IStar ((2 * k + 1) + 1)) :=
    isTateTerminal_IStar_add_one.mpr (.inr ⟨k, rfl,
      isTateEvenStage_iff.mpr ⟨h₁, h₂, h₂', h₃, h₄, h₆⟩, hdisc⟩)
  have h := integerPrimePlace_ogg_of_terminal hp ht
  have hdv : d.natAbs.factorization p = 1 := by
    have hd₀ := Int.natAbs_ne_zero.mpr hd
    apply le_antisymm ((Nat.squarefree_iff_factorization_le_one hd₀).mp hs p)
    exact (hp.pow_dvd_iff_le_factorization hd₀).mp (by simpa using Int.natCast_dvd.mp hpd)
  have hBv := Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hpB)
  have hABv := Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hpAB)
  have hval : W.Δ.natAbs.factorization p = (16 : ℕ).factorization p + 2 * (k + 1) + 6 := by
    rw [show W = splitFreyModel A B d from rfl, splitFreyModel_discriminant_factorization
      hA hB hAB hd, hdv, hk, hBv, hABv]
    omega
  rw [hval, TauCeti.ReductionSymbol.algorithmicOggExponent,
    TauCeti.ReductionSymbol.componentCount_IStar] at h
  have h' : (W.baseChange ℚ).algorithmicOggExponent R(p,hp) =
      (16 : ℕ).factorization p + 2 := by omega
  have heq := algorithmicOggExponent_smul (R := R(p,hp)) (C.baseChange ℚ)
    (twistAt (freyCurve t) d).val
  exact heq.symm.trans ((oggExponent_congr hp hC').trans h')

theorem freyTwist_ogg_at_ramified_bad (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : (p : ℤ) ∣ d) (hbad : p ∣ t.a * t.b * t.c) :
    curveOggExponent (twistAt (freyCurve t) d) p hp = 2 := by
  rw [freyTwist_ogg_at_ramified_bad_general t hd hs hp hpd hbad,
    factorization_sixteen_odd hp hp2, zero_add]

/-- The terminal algorithmic local index at the ramified good primes is four. -/
theorem freyTwist_tateLocalIndex_at_ramified_good (t : AbcTriple) {d : ℤ}
    {p : ℕ} (hp : p.Prime) (hs : Squarefree d.natAbs) (hpd : (p : ℤ) ∣ d)
    (hgood : ¬p ∣ t.a * t.b * t.c) :
    (freyTwistIntegralModel t d).tateLocalIndex (p : ℤ) (.IStar 0) = 4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hpd
  let W := freyTwistIntegralModel t d
  let b₂ : ℤ := q * ((t.b : ℤ) - t.a)
  let b₄ : ℤ := -(q ^ 2 * ((t.a : ℤ) * t.b))
  have h₂ : W.a₂ = (p : ℤ) * b₂ := by simp [W, freyTwistIntegralModel, hq, b₂, mul_assoc]
  have h₄ : W.a₄ = (p : ℤ) ^ 2 * b₄ := by
    simp only [W, freyTwistIntegralModel, hq, b₄]
    ring
  have h₆ : W.a₆ = (p : ℤ) ^ 3 * 0 := by simp [W, freyTwistIntegralModel]
  let e := Int.quotientSpanNatEquivZMod p
  let S : Set (ZMod p) := {x | x ^ 3 + ((q : ZMod p) * ((t.b : ZMod p) - t.a)) * x ^ 2 -
      ((q : ZMod p) ^ 2 * ((t.a : ZMod p) * t.b)) * x = 0}
  have he : ∀ z, z ∈ W.tateCubicRoots (p : ℤ) ↔ e z ∈ S := by
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [mk_mem_tateCubicRoots_iff (by exact_mod_cast hp.ne_zero) h₂ h₄ h₆,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hmk : e (Ideal.Quotient.mk _ x) = (x : ZMod p) := by
      exact RingHom.congr_fun (Int.quotientSpanNatEquivZMod_comp_Quotient_mk p) x
    rw [hmk]
    simp [S, b₂, b₄, sub_eq_add_neg]
  change W.tateLocalIndex (p : ℤ) (.IStar 0) = 4
  rw [tateLocalIndex_IStar_zero, Nat.card_congr (e.toEquiv.subtypeEquiv he),
    Nat.card_coe_set_eq, freyTwist_residue_cubic_root_count t hs hq hgood]

theorem freyTwist_ogg_at_ramified_odd (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpd : (p : ℤ) ∣ d) : curveOggExponent (twistAt (freyCurve t) d) p hp = 2 := by
  by_cases hbad : p ∣ t.a * t.b * t.c
  · exact freyTwist_ogg_at_ramified_bad t hd hs hp hp2 hpd hbad
  · exact freyTwist_ogg_at_ramified_good t hd hs hp hp2 hpd hbad

/-- The odd primes outside the twist parameter have the original Frey reduction. -/
theorem freyTwist_ogg_at_unramified_odd (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpd : ¬(p : ℤ) ∣ d) :
    curveOggExponent (twistAt (freyCurve t) d) p hp = if p ∣ t.a * t.b * t.c then 1 else 0 := by
  let _ : ((twistAt (freyCurve t) d).val).IsElliptic := (twistAt (freyCurve t) d).property
  by_cases hbad : p ∣ t.a * t.b * t.c
  · rw [ite_eq_left hbad]
    obtain ⟨A, B, C, hC, hpA, hpB, _, hA, hB, hAB⟩ := freyTwist_collidingRoots t d hp hbad
    let W := splitFreyModel A B d
    have hC' : C.baseChange ℚ • (twistAt (freyCurve t) d).val = W.baseChange ℚ := by
      rw [← freyTwistIntegralModel_baseChange t d hd, baseChange_smul_baseChange, hC]
    let _ : (W.baseChange ℚ).IsElliptic := hC' ▸ inferInstance
    have hΔ : W.Δ ≠ 0 := by
      rw [show W = splitFreyModel A B d from rfl, splitFreyModel_Δ]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
        (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hA hB) hAB))
    have hΔp : (p : ℤ) ∣ W.Δ := by
      rw [show W = splitFreyModel A B d from rfl, splitFreyModel_Δ]
      exact dvd_mul_of_dvd_right (dvd_pow (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpA _) _)
        (by decide : (2 : ℕ) ≠ 0)) _
    have hpint : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp2int : ¬(p : ℤ) ∣ 2 := by
      intro h
      exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (by exact_mod_cast h)).resolve_left hp.ne_one)
    have hpBA : ¬(p : ℤ) ∣ B - A :=
      fun h => hpB (sub_add_cancel B A ▸ dvd_add h hpA)
    have hb₂ : ¬(p : ℤ) ∣ W.b₂ := by
      change ¬(p : ℤ) ∣ 0 ^ 2 + 4 * (d * (B - A))
      rw [zero_pow (by decide), zero_add]
      intro h
      rcases hpint.dvd_mul.mp h with h | h
      · apply hp2int
        exact hpint.dvd_of_dvd_pow (show (p : ℤ) ∣ (2 : ℤ) ^ 2 from by simpa using h)
      · exact (hpint.dvd_mul.mp h).elim hpd hpBA
    have hr := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hΔ) (Int.natCast_dvd.mp hΔp)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have hdvd {j : ℕ} : (p : ℤ) ^ j ∣ W.Δ ↔ j ≤ n + 1 := by
      rw [← Int.natCast_pow, Int.natCast_dvd, hp.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr hΔ), hn]
    have hterm : W.IsTateTerminal (p : ℤ) (.I (n + 1)) := by
      apply isTateTerminal_I_add_one.mpr
      refine ⟨dvd_zero _, ?_, dvd_zero _, hb₂, hdvd.mpr le_rfl, fun H => by have := hdvd.mp H; omega⟩
      exact dvd_neg.mpr (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpA _) _)
    have hW := integerPrimePlace_ogg_of_terminal hp hterm
    rw [hn, TauCeti.ReductionSymbol.algorithmicOggExponent_I _ (by omega)] at hW
    have h₁ : (W.baseChange ℚ).algorithmicOggExponent R(p,hp) = 1 := by exact_mod_cast hW
    have heq := algorithmicOggExponent_smul (R := R(p,hp)) (C.baseChange ℚ)
      (twistAt (freyCurve t) d).val
    exact heq.symm.trans ((oggExponent_congr hp hC').trans h₁)
  · rw [ite_eq_right hbad]
    let _ : Fact p.Prime := ⟨hp⟩
    let W := freyTwistIntegralModel t d
    have hW := freyTwistIntegralModel_baseChange t d hd
    let _ : (W.baseChange ℚ).IsElliptic := hW ▸ (twistAt (freyCurve t) d).property
    have hΔ : ¬(p : ℤ) ∣ W.Δ := by
      intro H
      have hp' : (d : ZMod p) ≠ 0 := fun hd' => hpd ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd')
      exact hbad ((freyTwist_Δ_zmod_eq_zero t d hp2 hp').mp
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr H))
    have hterm : W.IsTateTerminal (p : ℤ) (.I 0) := isTateTerminal_I_zero.mpr hΔ
    have h := integerPrimePlace_ogg_of_terminal hp hterm
    rw [Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hΔ),
      TauCeti.ReductionSymbol.algorithmicOggExponent_I_zero] at h
    have h₀ : (W.baseChange ℚ).algorithmicOggExponent R(p,hp) = 0 := by exact_mod_cast h
    exact (oggExponent_congr hp hW).symm.trans h₀

private theorem integerPrimePlace_local_minimal_le_int_model (E : RationalCurve)
    {p : ℕ} (hp : p.Prime) [E.val.IsElliptic]
    (V : WeierstrassCurve ℤ) (D : VariableChange ℚ) (hD : D • E.val = V.baseChange ℚ) :
    E.val.localMinimalDiscriminantValuation R(p,hp) ≤ V.Δ.natAbs.factorization p := by
  let _ : (V.baseChange ℚ).IsElliptic := hD ▸ inferInstance
  let _ : IsIntegral ℤ (V.baseChange ℚ) := ⟨V, rfl⟩
  have hDΔ : algebraMap ℤ ℚ V.Δ = (V.baseChange ℚ).Δ := by simp [baseChange, map_Δ]
  have hΔ : V.Δ ≠ 0 := by
    intro h
    exact (IsElliptic.isUnit (W := V.baseChange ℚ)).ne_zero (by simp [baseChange, map_Δ, h])
  have hI : Ideal.span {V.Δ} ≠ (0 : Ideal ℤ) := by simpa using hΔ
  let v := integerPrimePlace p hp
  have he := localMinimalDiscriminantValuation_le_count_span_Δ (V.baseChange ℚ) v hDΔ
  have hm {W W' : WeierstrassCurve ℚ} [W.IsElliptic] [W'.IsElliptic] (h : W = W') :
      W.localMinimalDiscriminantValuation R(p,hp) =
        W'.localMinimalDiscriminantValuation R(p,hp) := by
    subst W'
    rfl
  have hv : E.val.localMinimalDiscriminantValuation R(p,hp) =
      (V.baseChange ℚ).localMinimalDiscriminantValuation R(p,hp) := by
    calc
      _ = (D • E.val).localMinimalDiscriminantValuation R(p,hp) :=
        (localMinimalDiscriminantValuation_smul (R := R(p,hp)) D E.val).symm
      _ = _ := hm hD
  rw [hv]
  have hdvd := (v.le_count_associates_iff_le_pow hI _).mp he
  change Ideal.span {V.Δ} ≤ Ideal.span {(p : ℤ)} ^ _ at hdvd
  rw [Ideal.span_singleton_pow, Ideal.span_singleton_le_span_singleton, ← Int.natCast_pow,
    Int.natCast_dvd] at hdvd
  exact (hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hΔ)).mp hdvd

theorem integerPrimePlace_local_minimal_le (E : RationalCurve) {p : ℕ} (hp : p.Prime)
    [E.val.IsElliptic] :
    E.val.localMinimalDiscriminantValuation R(p,hp) ≤ (leastIntegralDiscriminant E).factorization p := by
  obtain ⟨V, D, hD, hV⟩ := leastIntegralDiscriminant_mem E
  simpa [hV] using integerPrimePlace_local_minimal_le_int_model E hp V D hD

/-- The algorithmic conductor divides the least absolute discriminant of
every rational elliptic curve. -/
theorem curveAlgorithmicConductor_dvd_leastIntegralDiscriminant (E : RationalCurve) :
    curveAlgorithmicConductor E ∣ leastIntegralDiscriminant E := by
  apply (Nat.factorization_le_iff_dvd (curveAlgorithmicConductor_ne_zero E)
    (leastIntegralDiscriminant_pos E).ne').mp
  intro p
  by_cases hp : p.Prime
  · rw [curveAlgorithmicConductor_factorization E hp]
    let _ : E.val.IsElliptic := E.property
    exact (algorithmicOggExponent_le_localMinimalDiscriminantValuation (R := R(p,hp)) E.val).trans
      (integerPrimePlace_local_minimal_le E hp)
  · simp [Nat.factorization_eq_zero_of_not_prime, hp]

theorem conductor_dvd_leastIntegralDiscriminant_of_algorithmic (I : CurveInvariants)
    (h : ∀ E, I.conductor E = curveAlgorithmicConductor E) (E : RationalCurve) :
    I.conductor E ∣ leastIntegralDiscriminant E := by
  rw [h E]
  exact curveAlgorithmicConductor_dvd_leastIntegralDiscriminant E

private theorem two_dvd_abc (t : AbcTriple) : 2 ∣ t.a * t.b * t.c := by
  by_cases ha : 2 ∣ t.a
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _
  by_cases hb : 2 ∣ t.b
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _
  have hc : 2 ∣ t.c := by
    have h := t.add_eq
    omega
  exact dvd_mul_of_dvd_right hc _

private theorem factorization_sixteen_two : (16 : ℕ).factorization 2 = 4 := by
  rw [show (16 : ℕ) = 2 ^ 4 by decide, Nat.factorization_pow, Finsupp.smul_apply,
    Nat.Prime.factorization_self Nat.prime_two]
  decide

/-- At two, a squarefree even twist has algorithmic local conductor exponent six. -/
theorem freyTwist_ogg_at_two_even (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (hpd : (2 : ℤ) ∣ d) :
    curveOggExponent (twistAt (freyCurve t) d) 2 Nat.prime_two = 6 := by
  rw [freyTwist_ogg_at_ramified_bad_general t hd hs Nat.prime_two hpd (two_dvd_abc t),
    factorization_sixteen_two]

private theorem integerPrimePlace_ogg_of_multiplicative {W : WeierstrassCurve ℤ} {p : ℕ}
    (hp : p.Prime) [(W.baseChange ℚ).IsElliptic] (h₃ : (p : ℤ) ∣ W.a₃)
    (h₄ : (p : ℤ) ∣ W.a₄) (h₆ : (p : ℤ) ∣ W.a₆) (hb₂ : ¬(p : ℤ) ∣ W.b₂)
    (hΔp : (p : ℤ) ∣ W.Δ) : (W.baseChange ℚ).algorithmicOggExponent R(p,hp) = 1 := by
  have hΔ : W.Δ ≠ 0 := fun h =>
    (IsElliptic.isUnit (W := W.baseChange ℚ)).ne_zero (by simp [baseChange, map_Δ, h])
  have hr := hp.factorization_pos_of_dvd (Int.natAbs_ne_zero.mpr hΔ) (Int.natCast_dvd.mp hΔp)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hdvd {j : ℕ} : (p : ℤ) ^ j ∣ W.Δ ↔ j ≤ n + 1 := by
    rw [← Int.natCast_pow, Int.natCast_dvd, hp.pow_dvd_iff_le_factorization
      (Int.natAbs_ne_zero.mpr hΔ), hn]
  have hterm : W.IsTateTerminal (p : ℤ) (.I (n + 1)) :=
    isTateTerminal_I_add_one.mpr ⟨h₃, h₄, h₆, hb₂, hdvd.mpr le_rfl, fun H => by have := hdvd.mp H; omega⟩
  have h := integerPrimePlace_ogg_of_terminal hp hterm
  rw [hn, TauCeti.ReductionSymbol.algorithmicOggExponent_I _ (by omega)] at h
  exact_mod_cast h

private theorem curveOggExponent_change {E E' : RationalCurve} {p : ℕ} (hp : p.Prime)
    (C : VariableChange ℚ) (hC : C • E.val = E'.val) :
    curveOggExponent E p hp = curveOggExponent E' p hp := by
  let _ : E.val.IsElliptic := E.property
  let _ : E'.val.IsElliptic := E'.property
  exact (algorithmicOggExponent_smul (R := R(p,hp)) C E.val).symm.trans (oggExponent_congr hp hC)

private theorem splitFrey_ogg_at_two_odd_le {A B d : ℤ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) (hd : d ≠ 0)
    (hpA : ¬(2 : ℤ) ∣ A) (hpB : (2 : ℤ) ∣ B) (hpd : ¬(2 : ℤ) ∣ d)
    [((splitFreyModel A B d).baseChange ℚ).IsElliptic] :
    ((splitFreyModel A B d).baseChange ℚ).algorithmicOggExponent R(2,Nat.prime_two) ≤ 8 := by
  let W := splitFreyModel A B d
  let E : RationalCurve := ⟨W.baseChange ℚ, inferInstance⟩
  let r := B.natAbs.factorization 2
  let hp := Nat.prime_two
  have hpAB : ¬(2 : ℤ) ∣ A + B := fun H => hpA (add_sub_cancel_right A B ▸ dvd_sub H hpB)
  have ha := Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hpA)
  have hab := Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hpAB)
  have hdf := Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hpd)
  have hdisc : W.Δ.natAbs.factorization 2 = 4 + 2 * r := by
    rw [show W = splitFreyModel A B d from rfl, splitFreyModel_discriminant_factorization
      hA hB hAB hd, factorization_sixteen_two, ha, hab, hdf]
    omega
  by_cases hr : r ≤ 2
  · have hle := integerPrimePlace_local_minimal_le_int_model E hp W 1 (one_smul _ _)
    have hOgg := algorithmicOggExponent_le_localMinimalDiscriminantValuation (R := R(2,hp)) E.val
    rw [hdisc] at hle
    exact hOgg.trans (hle.trans (by omega))
  have h8 : (8 : ℤ) ∣ B := by
    rw [show (8 : ℤ) = ((2 ^ 3 : ℕ) : ℤ) by norm_num, Int.natCast_dvd,
      hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)]
    omega
  let α₀ := d * (B - A) - 1
  let C₀ : VariableChange ℤ := ⟨1, 0, 1, 0⟩
  let W' := C₀ • W
  have hpint : Prime (2 : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hBA : ¬(2 : ℤ) ∣ B - A := fun h =>
    hpA (sub_sub_cancel B A ▸ dvd_sub hpB h)
  have hprod : ¬(2 : ℤ) ∣ d * (B - A) := fun h => (hpint.dvd_mul.mp h).elim hpd hBA
  have ha₂ : W'.a₂ = α₀ := by simp [W', C₀, W, variableChange_def, splitFreyModel, α₀]
  have ha₄ : W'.a₄ = -(d ^ 2 * (A * B)) := by
    simp [W', C₀, W, variableChange_def, splitFreyModel]
  have hA₄ : W'.a₄ ≠ 0 := by
    rw [ha₄]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hd) (mul_ne_zero hA hB))
  have hv : W'.a₄.natAbs.factorization 2 = r := by
    rw [ha₄, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_mul,
      Nat.factorization_mul (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hd))
        (mul_ne_zero (Int.natAbs_ne_zero.mpr hA) (Int.natAbs_ne_zero.mpr hB)),
      Nat.factorization_mul (Int.natAbs_ne_zero.mpr hA) (Int.natAbs_ne_zero.mpr hB),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, ha, hdf]
    simp [r]
  have h₁ : (2 : ℤ) ∣ W'.a₁ := by simp [W', C₀, W, variableChange_def, splitFreyModel]
  have h₃ : W'.a₃ = 0 := by simp [W', C₀, W, variableChange_def, splitFreyModel]
  have h₆ : W'.a₆ = 0 := by simp [W', C₀, W, variableChange_def, splitFreyModel]
  have hC : C₀.baseChange ℚ • E.val = W'.baseChange ℚ := by
    rw [show E.val = W.baseChange ℚ from rfl, baseChange_smul_baseChange]
  let _ : (W'.baseChange ℚ).IsElliptic := hC ▸ inferInstance
  have hDisc : W'.Δ.natAbs.factorization 2 = 4 + 2 * r := by
    change (C₀ • W).Δ.natAbs.factorization 2 = _
    rw [variableChange_Δ]
    simpa [C₀] using hdisc
  have hvaluation (n : ℕ) : (2 : ℤ)^n ∣ W'.a₄ ↔ n ≤ r := by
    change ((2 : ℕ) : ℤ)^n ∣ W'.a₄ ↔ n ≤ r
    rw [← Int.natCast_pow, Int.natCast_dvd,
      hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hA₄), hv]
  by_cases hα : (4 : ℤ) ∣ α₀
  · by_cases hr₃ : r = 3
    · have hterm : W'.IsTateTerminal (2 : ℤ) .IIIStar := by
        refine isTateTerminal_IIIStar.mpr ⟨h₁, ?_, ?_, (hvaluation 3).mpr (by omega), ?_,
          fun h => (by omega : ¬ 4 ≤ r) ((hvaluation 4).mp h)⟩
        · rw [ha₂]; exact hα
        · rw [h₃]; exact dvd_zero _
        · rw [h₆]; exact dvd_zero _
      have he := integerPrimePlace_ogg_of_terminal hp hterm
      rw [hDisc, hr₃, TauCeti.ReductionSymbol.algorithmicOggExponent_IIIStar] at he
      change curveOggExponent E 2 hp ≤ 8
      rw [curveOggExponent_change hp (C₀.baseChange ℚ) (E' := ⟨W'.baseChange ℚ, inferInstance⟩) hC]
      change (W'.baseChange ℚ).algorithmicOggExponent R(2,hp) ≤ 8
      omega
    have h16 : (16 : ℤ) ∣ B := by
      rw [show (16 : ℤ) = ((2 ^ 4 : ℕ) : ℤ) by norm_num, Int.natCast_dvd,
        hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hB)]
      omega
    have hD4 : (4 : ℤ) ∣ d * B :=
      (show (4 : ℤ) ∣ 8 by decide).trans (dvd_mul_of_dvd_right h8 _)
    have hA4 : (4 : ℤ) ∣ d * A + 1 := by
      convert dvd_sub hD4 hα using 1
      simp only [α₀]
      ring
    obtain ⟨a, ha₄⟩ := hA4
    have ha' : d * A = 4 * a - 1 := by omega
    obtain ⟨b, hb₄⟩ := dvd_mul_of_dvd_right h16 d
    let V := TauCeti.freyCurveModel a b
    let C : VariableChange ℚ := ⟨Units.mk0 2 (by norm_num), 0, 1, 0⟩
    have hE : E.val = TauCeti.freyCurve (4 * (a : ℚ) - 1) (16 * (b : ℚ)) := by
      have haQ : (d : ℚ) * A = 4 * a - 1 := by exact_mod_cast ha'
      have hbQ : (d : ℚ) * B = 16 * b := by exact_mod_cast hb₄
      rw [← haQ, ← hbQ]
      ext <;> simp [E, W, splitFreyModel, TauCeti.freyCurve, baseChange] <;> ring
    have hV : C • E.val = V.baseChange ℚ := by
      rw [hE]
      simpa [C, V, baseChange, TauCeti.map_freyCurveModel] using
        TauCeti.smul_freyCurve_eq_freyCurveModel (by norm_num : (2 : ℚ) ≠ 0) (a : ℚ) (b : ℚ)
    let _ : (V.baseChange ℚ).IsElliptic := hV ▸ inferInstance
    change curveOggExponent E 2 hp ≤ 8
    rw [curveOggExponent_change hp C (E' := ⟨V.baseChange ℚ, inferInstance⟩) hV]
    change (V.baseChange ℚ).algorithmicOggExponent R(2,hp) ≤ 8
    by_cases hb : (2 : ℤ) ∣ b
    · have h₄ : (2 : ℤ) ∣ V.a₄ := dvd_neg.mpr (dvd_mul_of_dvd_right hb _)
      have hΔp : (2 : ℤ) ∣ V.Δ := by
        rw [show V = TauCeti.freyCurveModel a b from rfl, TauCeti.freyCurveModel_Δ]
        exact dvd_pow (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hb _) _) (by decide : (2 : ℕ) ≠ 0)
      have hb₂ : ¬(2 : ℤ) ∣ V.b₂ := by
        rw [show V.b₂ = 1 + 4 * (4 * b - a) by simp [V, TauCeti.freyCurveModel, b₂]]
        omega
      rw [integerPrimePlace_ogg_of_multiplicative hp (W := V) (dvd_zero _) h₄ (dvd_zero _) hb₂ hΔp]
      decide
    · have hΔ : ¬(2 : ℤ) ∣ V.Δ := by
        rw [show V = TauCeti.freyCurveModel a b from rfl, TauCeti.freyCurveModel_Δ]
        intro h
        rcases hpint.dvd_mul.mp (hpint.dvd_of_dvd_pow h) with hab | hab
        · rcases hpint.dvd_mul.mp hab with h | h <;> omega
        · omega
      have he := integerPrimePlace_ogg_of_terminal hp (isTateTerminal_I_zero.mpr hΔ)
      rw [Nat.factorization_eq_zero_of_not_dvd (mt Int.natCast_dvd.mpr hΔ),
        TauCeti.ReductionSymbol.algorithmicOggExponent_I_zero] at he
      omega
  · have h₂ : (2 : ℤ) ∣ W'.a₂ := by rw [ha₂]; dsimp [α₀]; omega
    have h₂' : ¬(2 : ℤ) ^ 2 ∣ W'.a₂ := by simpa [ha₂] using hα
    let k := r - 3
    have hk : r = k + 3 := by dsimp [k]; omega
    have hdvd := (hvaluation (k + 3)).mpr hk.ge
    have hdiscrim : ¬(2 : ℤ) ^ (2 * k + 7) ∣ discrim W'.a₂ W'.a₄ W'.a₆ := by
      rw [h₆, show discrim W'.a₂ W'.a₄ 0 = W'.a₄ ^ 2 by simp [discrim]]
      intro H
      have H' : (2 : ℕ) ^ (2 * k + 7) ∣ (W'.a₄ ^ 2).natAbs :=
        Int.natCast_dvd.mp (by simpa only [Int.natCast_pow, Nat.cast_ofNat] using H)
      have h := (hp.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr (pow_ne_zero _ hA₄))).mp H'
      rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hv, hk] at h
      omega
    have hterm : W'.IsTateTerminal (2 : ℤ) (.IStar ((2 * k + 1) + 1)) := by
      refine isTateTerminal_IStar_add_one.mpr (.inr ⟨k, rfl, isTateEvenStage_iff.mpr
        ⟨h₁, h₂, h₂', ?_, hdvd, ?_⟩, hdiscrim⟩)
      · rw [h₃]; exact dvd_zero _
      · rw [h₆]; exact dvd_zero _
    have h := integerPrimePlace_ogg_of_terminal hp hterm
    rw [hDisc, TauCeti.ReductionSymbol.algorithmicOggExponent_IStar, hk] at h
    have h₄ : (W'.baseChange ℚ).algorithmicOggExponent R(2,hp) = 4 := by omega
    change curveOggExponent E 2 hp ≤ 8
    rw [curveOggExponent_change hp (C₀.baseChange ℚ) (E' := ⟨W'.baseChange ℚ, inferInstance⟩) hC]
    change (W'.baseChange ℚ).algorithmicOggExponent R(2,hp) ≤ 8
    rw [h₄]
    decide

/-- The algorithmic conductor exponent at two is uniformly bounded for every squarefree twist. -/
theorem freyTwist_ogg_at_two_le_eight (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) : curveOggExponent (twistAt (freyCurve t) d) 2 Nat.prime_two ≤ 8 := by
  by_cases hpd : (2 : ℤ) ∣ d
  · rw [freyTwist_ogg_at_two_even t hd hs hpd]
    decide
  obtain ⟨B, A, C, hC, hpB, hpA, _, hB, hA, hBA⟩ :=
    freyTwist_collidingRoots t d Nat.prime_two (two_dvd_abc t)
  let E := twistAt (freyCurve t) d
  let W := splitFreyModel (-A) (-B) d
  have hCW : C.baseChange ℚ • E.val = W.baseChange ℚ := by
    rw [show E = twistAt (freyCurve t) d from rfl,
      ← freyTwistIntegralModel_baseChange t d hd, baseChange_smul_baseChange, hC]
    rw [show W = splitFreyModel B A d from splitFreyModel_swap B A d]
  let _ : E.val.IsElliptic := E.property
  let _ : (W.baseChange ℚ).IsElliptic := hCW ▸ inferInstance
  rw [curveOggExponent_change Nat.prime_two (C.baseChange ℚ)
    (E := E) (E' := ⟨W.baseChange ℚ, inferInstance⟩) hCW]
  exact splitFrey_ogg_at_two_odd_le (neg_ne_zero.mpr hA) (neg_ne_zero.mpr hB)
    (by rw [← neg_add, add_comm A B]; exact neg_ne_zero.mpr hBA) hd
    (fun H => hpA (dvd_neg.mp H)) (dvd_neg.mpr hpB) hpd

theorem freyTwist_ogg_at_two_le (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) : curveOggExponent (twistAt (freyCurve t) d) 2 Nat.prime_two ≤ 12 :=
  (freyTwist_ogg_at_two_le_eight t hd hs).trans (by decide)

/-- The norm of the algorithmic conductor of a squarefree Frey twist divides
`2 ^ 12 * rad(abc) * |d|²`. -/
theorem freyTwist_algorithmicConductor_dvd (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) : curveAlgorithmicConductor (twistAt (freyCurve t) d) ∣
      2 ^ 12 * t.rad * d.natAbs ^ 2 := by
  let E := twistAt (freyCurve t) d
  have hd₀ := Int.natAbs_ne_zero.mpr hd
  have hrad₀ : t.rad ≠ 0 := by have := t.one_le_rad; omega
  have h2rad₀ : 2 ^ 12 * t.rad ≠ 0 := mul_ne_zero (by decide) hrad₀
  have hm := mul_ne_zero h2rad₀ (pow_ne_zero 2 hd₀)
  apply (Nat.factorization_prime_le_iff_dvd (curveAlgorithmicConductor_ne_zero E) hm).mp
  intro p hp
  rw [curveAlgorithmicConductor_factorization E hp,
    Nat.factorization_mul h2rad₀ (pow_ne_zero 2 hd₀),
    Nat.factorization_mul (by decide : (2 : ℕ) ^ 12 ≠ 0) hrad₀,
    Nat.factorization_pow, Nat.factorization_pow, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.Prime.factorization_self Nat.prime_two]
    have h := freyTwist_ogg_at_two_le t hd hs
    change curveOggExponent E 2 Nat.prime_two ≤ 12 at h
    omega
  · by_cases hpd : (p : ℤ) ∣ d
    · rw [freyTwist_ogg_at_ramified_odd t hd hs hp hp2 hpd]
      have hv := hp.factorization_pos_of_dvd hd₀ (Int.natCast_dvd.mp hpd)
      omega
    · rw [freyTwist_ogg_at_unramified_odd t hd hp hp2 hpd]
      split_ifs with h
      · have hprod := mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
        have hrad : p ∣ t.rad :=
          (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hp hprod).mpr h
        have hv := hp.factorization_pos_of_dvd hrad₀ hrad
        omega
      · exact Nat.zero_le _

theorem freyTwist_one (t : AbcTriple) : twistAt (freyCurve t) 1 = freyCurve t := by
  apply Subtype.ext
  rw [← freyTwistIntegralModel_baseChange t 1 (by decide)]
  ext <;> simp [freyTwistIntegralModel, freyCurve, freyModel, baseChange]

theorem freyCurve_algorithmicConductor_dvd (t : AbcTriple) :
    curveAlgorithmicConductor (freyCurve t) ∣ 2 ^ 12 * t.rad := by
  simpa [freyTwist_one] using freyTwist_algorithmicConductor_dvd t (d := 1)
    (by decide) (by simp)

/-- Every odd prime dividing `abc` occurs in the untwisted algorithmic Frey conductor. -/
theorem abcRad_dvd_twice_algorithmicConductor (t : AbcTriple) :
    t.rad ∣ 2 * curveAlgorithmicConductor (freyCurve t) := by
  let E := freyCurve t
  have hrad₀ : t.rad ≠ 0 := by have := t.one_le_rad; omega
  have hN₀ := curveAlgorithmicConductor_ne_zero E
  apply (Nat.factorization_prime_le_iff_dvd hrad₀ (mul_ne_zero (by decide) hN₀)).mp
  intro p hp
  rw [Nat.factorization_mul (by decide) hN₀, Finsupp.add_apply,
    curveAlgorithmicConductor_factorization E hp]
  have hrad : t.rad.factorization p ≤ 1 :=
    (Nat.squarefree_iff_factorization_le_one hrad₀).mp UniqueFactorizationMonoid.squarefree_radical p
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.Prime.factorization_self Nat.prime_two]
    omega
  · have h := freyTwist_ogg_at_unramified_odd t (d := 1) (by decide) hp hp2
      ((Nat.prime_iff_prime_int.mp hp).not_dvd_one)
    rw [freyTwist_one] at h
    change curveOggExponent E p hp = _ at h
    rw [h]
    split_ifs with hbad
    · omega
    · have hpRad : ¬p ∣ t.rad := fun H => hbad (H.trans UniqueFactorizationMonoid.radical_dvd_self)
      rw [Nat.factorization_eq_zero_of_not_dvd hpRad]
      exact Nat.zero_le _

/-- Uniform twisted-to-untwisted comparison for the algorithmic Frey conductors. -/
theorem freyTwist_algorithmicConductor_dvd_untwisted (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) :
    curveAlgorithmicConductor (twistAt (freyCurve t) d) ∣
      2 ^ 13 * curveAlgorithmicConductor (freyCurve t) * d.natAbs ^ 2 := by
  refine (freyTwist_algorithmicConductor_dvd t hd hs).trans ?_
  calc
    _ ∣ 2 ^ 12 * (2 * curveAlgorithmicConductor (freyCurve t)) * d.natAbs ^ 2 :=
      mul_dvd_mul_right (mul_dvd_mul_left _ (abcRad_dvd_twice_algorithmicConductor t)) _
    _ = _ := by ring

private theorem exists_terminal_index (E : RationalCurve) {p : ℕ} (hp : p.Prime)
    [E.val.IsElliptic] :
    ∃ c : ℕ, ∃ (W : WeierstrassCurve R(p,hp)) (u : R(p,hp)),
      Irreducible u ∧ W.IsTateTerminal u (E.val.reductionSymbol R(p,hp)) ∧
        c = W.tateLocalIndex u (E.val.reductionSymbol R(p,hp)) := by
  obtain ⟨W, _, u, _, _, hu, hW⟩ := E.val.exists_isTateTerminal_reductionSymbol R(p,hp)
  exact ⟨W.tateLocalIndex u _, W, u, hu, hW, rfl⟩

/-- Choose a local index from a terminal presentation in Tate's algorithm. -/
noncomputable def curveTateLocalIndex (E : RationalCurve) (p : ℕ) : ℕ := by
  classical
  letI : E.val.IsElliptic := E.property
  exact if hp : p.Prime then (exists_terminal_index E hp).choose else 1

/-- Every terminal presentation gives index one at good reduction and an index bounded
by the minimal discriminant exponent at bad reduction. -/
theorem curveTateLocalIndex_bounds (E : RationalCurve) {p : ℕ} (hp : p.Prime) :
    0 < curveTateLocalIndex E p ∧
      (curveOggExponent E p hp = 0 → curveTateLocalIndex E p = 1) ∧
      (0 < curveOggExponent E p hp →
        curveTateLocalIndex E p ≤ (leastIntegralDiscriminant E).factorization p) := by
  let _ : E.val.IsElliptic := E.property
  have hchoice : curveTateLocalIndex E p = (exists_terminal_index E hp).choose := by
    classical
    simp only [curveTateLocalIndex, dite_eq_left hp]
  obtain ⟨W, u, hu, hW, he⟩ := (exists_terminal_index E hp).choose_spec
  rw [hchoice, he]
  refine ⟨W.tateLocalIndex_pos _, ?_, ?_⟩
  · intro he
    have hg := (algorithmicOggExponent_eq_zero_iff E.val).mp he
    rw [(reductionSymbol_eq_I_zero_iff E.val).mpr hg, tateLocalIndex_I_zero]
  · intro hn
    have h := natCast_algorithmicOggExponent (R := R(p,hp)) E.val
    unfold TauCeti.ReductionSymbol.algorithmicOggExponent at h
    have hc : (E.val.reductionSymbol R(p,hp)).componentCount ≤
        E.val.localMinimalDiscriminantValuation R(p,hp) := by
      change 0 < E.val.algorithmicOggExponent R(p,hp) at hn
      omega
    exact (hW.tateLocalIndex_le_componentCount hu.prime).trans
      (hc.trans (integerPrimePlace_local_minimal_le E hp))

private theorem curveTateLocalIndex_le_four_exponent (E : RationalCurve) {p : ℕ}
    (hp : p ∈ (leastIntegralDiscriminant E).primeFactors) :
    curveTateLocalIndex E p ≤ 4 * (leastIntegralDiscriminant E).factorization p := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  obtain ⟨_, hg, hb⟩ := curveTateLocalIndex_bounds E hp'
  by_cases he : curveOggExponent E p hp' = 0
  · rw [hg he]
    have hpos := hp'.factorization_pos_of_dvd (leastIntegralDiscriminant_pos E).ne'
      (Nat.dvd_of_mem_primeFactors hp)
    omega
  · exact (hb (Nat.pos_of_ne_zero he)).trans (by omega)

/-- The product of the local indices computed by Tate's algorithm satisfies the
subpolynomial discriminant estimate. -/
theorem curveTateLocalIndex_product_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ E : RationalCurve,
      (↑(∏ p ∈ (leastIntegralDiscriminant E).primeFactors, curveTateLocalIndex E p) : ℝ) ≤
        C * (leastIntegralDiscriminant E : ℝ) ^ δ := by
  obtain ⟨C, hC, H⟩ := tamagawaProduct_le_of_local_bounds hδ
  exact ⟨C, hC, fun E => H _ _ (leastIntegralDiscriminant_pos E).ne'
    (fun _ hp => curveTateLocalIndex_le_four_exponent E hp)⟩

/-- A single conductor comparison supplies the good Euler places and hence
the actual Jacobi expansion for every squarefree twist of the Frey curve. -/
theorem incompleteLSeries_frey_eq_jacobi_of_tateComparison (I : CurveInvariants) (t : AbcTriple)
    (hN : I.conductor (freyCurve t) = curveAlgorithmicConductor (freyCurve t))
    {d : ℤ} (hd : d ≠ 0) (hs : Squarefree d.natAbs) (s : ℂ) :
    incompleteLSeries I (freyCurve t) d s = LSeries (fun n : ℕ =>
      if n.Coprime (2 * I.conductor (freyCurve t)) then
        (jacobiSym d n : ℂ) * ((freyCurve t).val.LFunction n : ℂ) else 0) (s + 1 / 2) := by
  apply incompleteLSeries_eq_jacobi I (freyCurve t) hd hs s
  apply rationalPlaceGoodAt_frey_of_rad_dvd_twice t
  rw [hN]
  exact abcRad_dvd_twice_algorithmicConductor t

/-- Comparing the invariants in Hypothesis 1.1 with the values from Tate's algorithm
on squarefree Frey twists supplies the arithmetic input used in Section 4. -/
theorem FreyEstimates.of_tateComparisons {I : CurveInvariants}
    (hConductor : ∀ (t : AbcTriple) (d : ℤ), SquarefreeTwist d →
      I.conductor (twistAt (freyCurve t) d) =
        curveAlgorithmicConductor (twistAt (freyCurve t) d))
    (hTamagawa : ∀ (t : AbcTriple) (d : ℤ), SquarefreeTwist d →
      let E := twistAt (freyCurve t) d
      I.tamagawaProduct E =
        ∏ p ∈ (leastIntegralDiscriminant E).primeFactors, curveTateLocalIndex E p) :
    FreyEstimates I := by
  have hs₁ : SquarefreeTwist 1 := by
    refine ⟨by decide, ?_⟩
    change Squarefree (1 : ℕ)
    exact squarefree_one
  have hUntwisted (t : AbcTriple) :
      I.conductor (freyCurve t) = curveAlgorithmicConductor (freyCurve t) := by
    simpa [freyTwist_one] using hConductor t 1 hs₁
  constructor
  · refine ⟨(2 : ℝ) ^ (12 : ℕ), by positivity, fun t => ?_⟩
    rw [hUntwisted t]
    have hle := Nat.le_of_dvd (mul_pos (by decide) t.one_le_rad)
      (freyCurve_algorithmicConductor_dvd t)
    exact_mod_cast hle
  · refine ⟨(2 : ℝ) ^ (13 : ℕ), by positivity, fun t d hd => ?_⟩
    rw [hConductor t d hd, hUntwisted t]
    have hpos := mul_pos (mul_pos (by decide : (0 : ℕ) < 2 ^ 13)
      (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero (freyCurve t))))
      (pow_pos (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hd.1)) 2)
    have hle := Nat.le_of_dvd hpos (freyTwist_algorithmicConductor_dvd_untwisted t hd.1 hd.2)
    exact_mod_cast hle
  · intro t d hd
    let E := twistAt (freyCurve t) d
    exact ⟨curveTateLocalIndex E, hTamagawa t d hd,
      fun _ hp => curveTateLocalIndex_le_four_exponent E hp⟩

#print axioms curveAlgorithmicConductor_dvd_leastIntegralDiscriminant
#print axioms incompleteLSeries_frey_eq_jacobi_of_tateComparison
#print axioms FreyEstimates.of_tateComparisons

end
end AbcLFunctions
