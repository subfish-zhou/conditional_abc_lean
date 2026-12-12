import AbcLFunctions.FreyGeometry
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Integrality of the j-invariant singles out a single positive Frey triple. -/

namespace AbcLFunctions

noncomputable section

def freyJ (t : AbcTriple) : ℚ :=
  letI := (freyCurve t).property
  (freyCurve t).val.j

/-- For c > 2 at least one of the odd entries is greater than one. -/
theorem AbcTriple.exists_odd_prime_factor (t : AbcTriple) (hc : 2 < t.c) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ t.a * t.b * t.c := by
  have pick (n : ℕ) (hn : n ≠ 1) (ho : ¬2 ∣ n) (hd : n ∣ t.a * t.b * t.c) :
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ t.a * t.b * t.c := by
    obtain ⟨p, hp, hp'⟩ := Nat.exists_prime_and_dvd hn
    exact ⟨p, hp, fun he => ho (he ▸ hp'), hp'.trans hd⟩
  by_cases he : 2 ∣ t.c
  · have ha : ¬2 ∣ t.a := fun h => Nat.prime_two.not_dvd_one
        (t.coprime_ac.gcd_eq_one ▸ Nat.dvd_gcd h he)
    have hb : ¬2 ∣ t.b := fun h => Nat.prime_two.not_dvd_one
        (t.coprime_bc.gcd_eq_one ▸ Nat.dvd_gcd h he)
    by_cases h : t.a = 1
    · exact pick t.b (by rw [← t.add_eq, h] at hc; omega) hb (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    · exact pick t.a h ha (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  · exact pick t.c (by omega) he (dvd_mul_left _ _)

theorem freyJ_not_integral_of_two_lt (t : AbcTriple) (ht : 2 < t.c) :
    ¬ IsIntegral ℤ (freyJ t) := by
  intro hj
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hj
  obtain ⟨p, hp, h₂, hdiv⟩ := t.exists_odd_prime_factor ht
  let : Fact p.Prime := ⟨hp⟩
  let W := freyTwistIntegralModel t 1
  have hmodel : W.baseChange ℚ = (freyCurve t).val := by
    change (freyTwistIntegralModel t 1).baseChange ℚ = freyModel t.a t.b
    ext <;> simp [freyTwistIntegralModel, freyModel, WeierstrassCurve.baseChange]
  let := (freyCurve t).property
  have hdisc : (freyCurve t).val.Δ ≠ 0 := (freyCurve t).property.isUnit.ne_zero
  have hEq : (k : ℚ) * (freyCurve t).val.Δ = (freyCurve t).val.c₄ ^ 3 := by
    change (k : ℚ) = (freyCurve t).val.j at hk
    rw [hk, WeierstrassCurve.j_eq]; field_simp
  rw [← hmodel, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄] at hEq
  change (k:ℚ) * (W.Δ : ℚ) = (W.c₄ : ℚ) ^ 3 at hEq
  have hInt : k * W.Δ = W.c₄ ^ 3 := by exact_mod_cast hEq
  have hm := congrArg (Int.castRingHom (ZMod p)) hInt
  simp only [map_mul, map_pow, Int.coe_castRingHom] at hm
  have hz := (freyTwist_Δ_zmod_eq_zero t 1 h₂ (by simp)).mpr hdiv
  have hn := freyTwist_c₄_zmod_ne_zero t 1 h₂ (by simp) hdiv
  change (W.Δ : ZMod p) = 0 at hz
  change (W.c₄ : ZMod p) ≠ 0 at hn
  rw [hz, mul_zero] at hm
  exact pow_ne_zero 3 hn hm.symm

def smallestAbcTriple : AbcTriple := ⟨1, 1, 2, by decide, by decide, rfl, by decide, by decide, by decide⟩

theorem freyJ_integral_iff (t : AbcTriple) :
    IsIntegral ℤ (freyJ t) ↔ t = smallestAbcTriple := by
  constructor
  · intro h
    have hc : t.c ≤ 2 := le_of_not_gt (fun hc => freyJ_not_integral_of_two_lt t hc h)
    obtain ⟨a,b,c,ha,hb,he,hab,hac,hbc⟩ := t
    change c ≤ 2 at hc
    have ha' : a = 1 := by omega
    have hb' : b = 1 := by omega
    subst a; subst b; subst c
    rfl
  · rintro rfl
    have hj : freyJ smallestAbcTriple = (1728:ℚ) := by
      unfold freyJ
      rw [WeierstrassCurve.j_eq]
      norm_num [freyCurve, smallestAbcTriple, freyModel, WeierstrassCurve.c₄, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    rw [hj]
    exact IsIntegrallyClosed.isIntegral_iff.mpr ⟨1728, by norm_num⟩

/-- A positive family value on the exceptional triple can be absorbed into a
uniform logarithmic lower bound. This avoids the separate CM zero-free calculation. -/
theorem frey_log_lower_of_nonintegral_j (Q : AbcTriple → ℕ) (V : AbcTriple → ℝ)
    (hV : ∀ t, 0 < V t) {c : ℝ} (hc : 0 < c)
    (h : ∀ t, ¬ IsIntegral ℤ (freyJ t) → 142 ≤ Q t → c / Real.log (Q t) ≤ V t) :
    ∃ d : ℝ, 0 < d ∧ ∀ t, 142 ≤ Q t → d / Real.log (Q t) ≤ V t := by
  let e := smallestAbcTriple
  let v := V e * Real.log 142
  have hv : 0 < v := mul_pos (hV _) (Real.log_pos (by norm_num))
  refine ⟨min c v, lt_min hc hv, fun t ht => ?_⟩
  have ht' : (142:ℝ) ≤ Q t := by exact_mod_cast ht
  have hlog : 0 < Real.log (Q t) := Real.log_pos (by linarith)
  by_cases hi : IsIntegral ℤ (freyJ t)
  · obtain rfl := (freyJ_integral_iff _).mp hi
    apply (div_le_iff₀ hlog).mpr
    exact (min_le_right c v).trans (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by norm_num) ht') (hV _).le)
  · exact (div_le_div_of_nonneg_right (min_le_left c v) hlog.le).trans (h t hi ht)

end
end AbcLFunctions
