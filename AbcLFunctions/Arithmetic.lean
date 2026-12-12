import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The arithmetic argument in §§4.1–4.2

The real-valued inputs below represent the invariants of the Frey curves and
their quadratic twists.  The conductor, minimal discriminant, real period,
and Tamagawa estimates are explicit hypotheses.
-/

namespace AbcLFunctions

/-- The quantities used in the proof of Theorem 4.1.  For a Frey triple,
`height` is its third entry, `radical` is `rad(abc)`, and `conductor` is the
conductor of the untwisted Frey curve. -/
structure FreyArithmeticData (ι τ : Type*) where
  height : ι → ℝ
  conductor : ι → ℝ
  radical : ι → ℝ
  twistSize : ι → τ → ℝ
  twistConductor : ι → τ → ℝ
  centralValue : ι → τ → ℝ
  sha : ι → τ → ℝ
  period : ι → τ → ℝ
  tamagawa : ι → τ → ℝ
  torsion : ι → τ → ℝ
  discriminant : ι → τ → ℝ
  admissible : ι → τ → Prop

namespace FreyArithmeticData

variable {ι τ : Type*} (F : FreyArithmeticData ι τ)

/-- Positivity and the uniform estimates used from the Frey curve and its
twists.  The discriminant field represents the absolute minimal discriminant. -/
structure Estimates : Prop where
  height_one_le : ∀ i, 1 ≤ F.height i
  conductor_one_le : ∀ i, 1 ≤ F.conductor i
  radical_one_le : ∀ i, 1 ≤ F.radical i
  size_one_le : ∀ i d, F.admissible i d → 1 ≤ F.twistSize i d
  twistConductor_nonneg : ∀ i d, F.admissible i d → 0 ≤ F.twistConductor i d
  sha_nonneg : ∀ i d, F.admissible i d → 0 ≤ F.sha i d
  period_nonneg : ∀ i d, F.admissible i d → 0 ≤ F.period i d
  tamagawa_nonneg : ∀ i d, F.admissible i d → 0 ≤ F.tamagawa i d
  torsion_one_le : ∀ i d, F.admissible i d → 1 ≤ F.torsion i d
  discriminant_nonneg : ∀ i d, F.admissible i d → 0 ≤ F.discriminant i d
  conductor_le : ∃ C : ℝ, 0 < C ∧ ∀ i, F.conductor i ≤ C * F.radical i
  twistConductor_le : ∃ C : ℝ, 0 < C ∧ ∀ i d, F.admissible i d →
    F.twistConductor i d ≤ C * F.conductor i * F.twistSize i d ^ (2 : ℕ)
  period_le : ∃ C : ℝ, 0 < C ∧ ∀ i d, F.admissible i d →
    F.period i d ≤ C * Real.log (2 * F.height i) /
      (F.twistSize i d * F.height i) ^ (1 / 2 : ℝ)
  discriminant_le : ∀ i d, F.admissible i d →
    F.discriminant i d ≤ 16 * (F.twistSize i d * F.height i) ^ (6 : ℕ)
  tamagawa_le : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ i d, F.admissible i d →
    F.tamagawa i d ≤ C * F.discriminant i d ^ δ

/-- The rank-zero Birch–Swinnerton-Dyer identity (1.1) for an individual
twist. The Tamagawa field is the product over the finite primes. -/
def BSDFormula (i : ι) (d : τ) : Prop :=
  F.centralValue i d = F.sha i d * F.period i d * F.tamagawa i d /
    F.torsion i d ^ (2 : ℕ)

/-- Uniform choice of a twist at a fixed exponent η.  At θ = 0, this is
(4.1), together with the BSD identity for the chosen twist. -/
def TwistBoundsAt (θ η : ℝ) : Prop :=
  ∃ D L S : ℝ, 0 < D ∧ 0 < L ∧ 0 < S ∧ ∀ i, ∃ d,
    F.admissible i d ∧
    F.twistSize i d ≤ D * F.conductor i ^ (2 * θ + η) ∧
    L * F.conductor i ^ (-η) ≤ F.centralValue i d ∧
    F.sha i d ≤ S * F.twistConductor i d ^ (1 / 2 + η) ∧
    F.BSDFormula i d

/-- The choice of twist is available for every positive η. -/
def TwistBounds (θ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → F.TwistBoundsAt θ η

private theorem log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  apply (le_div_iff₀ hδ).2
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)
  rw [Real.log_rpow hx] at h
  linarith

/-- Absorb the logarithm and the product of the Tamagawa numbers into a
power of `|d|c`. -/
theorem log_mul_tamagawa_le (h : F.Estimates) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ i d, F.admissible i d →
      Real.log (2 * F.height i) * F.tamagawa i d ≤
        C * (F.twistSize i d * F.height i) ^ η := by
  obtain ⟨K, hK, hTam⟩ := h.tamagawa_le (η / 12) (by positivity)
  refine ⟨2 ^ (η / 2) / (η / 2) * (K * 16 ^ (η / 12)), by positivity, ?_⟩
  intro i d hd
  let X := F.twistSize i d * F.height i
  have hc : 0 < F.height i := zero_lt_one.trans_le (h.height_one_le i)
  have hX : 0 < X := mul_pos (zero_lt_one.trans_le (h.size_one_le i d hd)) hc
  have hXc : F.height i ≤ X := le_mul_of_one_le_left hc.le (h.size_one_le i d hd)
  have hlog : Real.log (2 * F.height i) ≤
      (2 ^ (η / 2) / (η / 2)) * X ^ (η / 2) := by
    calc
      Real.log (2 * F.height i) ≤ Real.log (2 * X) :=
        (Real.log_le_log_iff (by positivity) (by positivity)).2 (by gcongr)
      _ ≤ (2 * X) ^ (η / 2) / (η / 2) := log_le_rpow_div (by positivity) (by positivity)
      _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX.le]; ring
  have ht : F.tamagawa i d ≤ K * 16 ^ (η / 12) * X ^ (η / 2) := by
    calc
      F.tamagawa i d ≤ K * F.discriminant i d ^ (η / 12) := hTam i d hd
      _ ≤ K * (16 * X ^ (6 : ℕ)) ^ (η / 12) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (h.discriminant_nonneg i d hd) (h.discriminant_le i d hd)
            (by positivity)) hK.le
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by positivity),
          ← Real.rpow_natCast X 6, ← Real.rpow_mul hX.le]
        norm_num only [Nat.cast_ofNat]
        rw [show (6 : ℝ) * (η / 12) = η / 2 by ring, mul_assoc]
  calc
    Real.log (2 * F.height i) * F.tamagawa i d ≤
        ((2 ^ (η / 2) / (η / 2)) * X ^ (η / 2)) *
          (K * 16 ^ (η / 12) * X ^ (η / 2)) :=
      mul_le_mul hlog ht (h.tamagawa_nonneg i d hd) (by positivity)
    _ = (2 ^ (η / 2) / (η / 2) * (K * 16 ^ (η / 12))) *
        (X ^ (η / 2) * X ^ (η / 2)) := by ring
    _ = _ := by rw [← Real.rpow_add hX, show η / 2 + η / 2 = η by ring]

/-- Combine the period and conductor estimates with BSD and the
Goldfeld–Szpiro input to bound the central value uniformly. -/
theorem centralValue_le (h : F.Estimates) {η S : ℝ} (hη : 0 < η) (hS : 0 < S) :
    ∃ A : ℝ, 0 < A ∧ ∀ i d, F.admissible i d → F.BSDFormula i d →
      F.sha i d ≤ S * F.twistConductor i d ^ (1 / 2 + η) →
      F.centralValue i d ≤ A * F.conductor i ^ (1 / 2 + η) *
        F.height i ^ (-1 / 2 + η) * F.twistSize i d ^ (1 / 2 + 3 * η) := by
  obtain ⟨B, hB, hNd⟩ := h.twistConductor_le
  obtain ⟨P, hP, hPeriod⟩ := h.period_le
  obtain ⟨T, hT, hTam⟩ := F.log_mul_tamagawa_le h hη
  refine ⟨S * B ^ (1 / 2 + η) * P * T, by positivity, ?_⟩
  intro i d hd hBSD hSha
  let N := F.conductor i
  let c := F.height i
  let b := F.twistSize i d
  have hN : 0 < N := zero_lt_one.trans_le (h.conductor_one_le i)
  have hc : 0 < c := zero_lt_one.trans_le (h.height_one_le i)
  have hb : 0 < b := zero_lt_one.trans_le (h.size_one_le i d hd)
  have hbc : 0 < b * c := mul_pos hb hc
  have hpow : 0 < (b * c) ^ (1 / 2 : ℝ) := by positivity
  have hSha' : F.sha i d ≤ S * (B * N * b ^ (2 : ℕ)) ^ (1 / 2 + η) :=
    hSha.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      (h.twistConductor_nonneg i d hd) (hNd i d hd) (by positivity)) hS.le)
  have hPT : F.period i d * F.tamagawa i d ≤ P * (T * (b * c) ^ η) / (b * c) ^ (1 / 2 : ℝ) := by
    calc
      F.period i d * F.tamagawa i d ≤
          (P * Real.log (2 * c) / (b * c) ^ (1 / 2 : ℝ)) * F.tamagawa i d :=
        mul_le_mul_of_nonneg_right (hPeriod i d hd) (h.tamagawa_nonneg i d hd)
      _ = P * (Real.log (2 * c) * F.tamagawa i d) / (b * c) ^ (1 / 2 : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hTam i d hd) hP.le) hpow.le
  have htors : 1 ≤ F.torsion i d ^ (2 : ℕ) := one_le_pow₀ (h.torsion_one_le i d hd)
  have hBSD' : F.centralValue i d ≤ F.sha i d * (F.period i d * F.tamagawa i d) := by
    unfold BSDFormula at hBSD
    rw [hBSD, mul_assoc]
    exact div_le_self (mul_nonneg (h.sha_nonneg i d hd)
      (mul_nonneg (h.period_nonneg i d hd) (h.tamagawa_nonneg i d hd))) htors
  calc
    F.centralValue i d ≤ F.sha i d * (F.period i d * F.tamagawa i d) := hBSD'
    _ ≤ (S * (B * N * b ^ (2 : ℕ)) ^ (1 / 2 + η)) *
          (P * (T * (b * c) ^ η) / (b * c) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hSha' hPT (mul_nonneg (h.period_nonneg i d hd) (h.tamagawa_nonneg i d hd))
        (by positivity)
    _ = _ := by
      change _ = _ * N ^ (1 / 2 + η) * c ^ (-1 / 2 + η) * b ^ (1 / 2 + 3 * η)
      have hcombine : P * (T * (b * c) ^ η) / (b * c) ^ (1 / 2 : ℝ) =
          P * T * (b * c) ^ (-1 / 2 + η) := by
        rw [div_eq_mul_inv (P * (T * (b * c) ^ η)) ((b * c) ^ (1 / 2 : ℝ)),
          ← Real.rpow_neg hbc.le, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_add hbc]
        ring
      rw [hcombine, Real.mul_rpow hb.le hc.le,
        Real.mul_rpow (mul_nonneg hB.le hN.le) (by positivity),
        Real.mul_rpow hB.le hN.le, ← Real.rpow_natCast b 2, ← Real.rpow_mul hb.le]
      norm_num only [Nat.cast_ofNat]
      rw [show 1 / 2 + 3 * η = (2 : ℝ) * (1 / 2 + η) + (-1 / 2 + η) by ring,
        Real.rpow_add hb (2 * (1 / 2 + η)) (-1 / 2 + η)]
      ring_nf

/-- The exponent before sending η to zero. -/
noncomputable def freyExponent (θ η : ℝ) : ℝ :=
  (1 / 2 + 2 * η + (2 * θ + η) * (1 / 2 + 3 * η)) / (1 / 2 - η)

theorem freyExponent_explicit (θ η : ℝ) :
    freyExponent θ η = (1 + 2 * θ + 5 * η + 12 * θ * η + 6 * η ^ 2) / (1 - 2 * η) := by
  by_cases hη : η = 1 / 2
  · subst η
    norm_num [freyExponent]
  unfold freyExponent
  have h₁ : 1 / 2 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
  have h₂ : 1 - 2 * η ≠ 0 := by
    intro h
    apply hη
    linarith
  field_simp
  ring

/-- The finite-η estimate in §§4.1–4.2, with a uniform constant. -/
theorem abc_bound_at (h : F.Estimates) {θ η : ℝ} (hθ : 0 ≤ θ)
    (hη : 0 < η) (hη' : η < 1 / 6) (hw : F.TwistBoundsAt θ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ i, F.height i ≤ C * F.radical i ^ freyExponent θ η := by
  obtain ⟨D, L, S, hD, hL, hS, hW⟩ := hw
  obtain ⟨K, hK, hKN⟩ := h.conductor_le
  obtain ⟨A, hA, hValue⟩ := F.centralValue_le h hη hS
  let q := 1 / 2 - η
  have hq : 0 < q := by dsimp [q]; linarith
  let p := 1 / 2 + 3 * η
  have hp : 0 < p := by dsimp [p]; positivity
  let e := 1 / 2 + 2 * η + (2 * θ + η) * p
  have he : 0 < e := by dsimp [e, p]; positivity
  let C := A * D ^ p / L
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨(C * K ^ e) ^ q⁻¹, by positivity, ?_⟩
  intro i
  obtain ⟨d, hd, hdSize, hLow, hSha, hBSD⟩ := hW i
  let N := F.conductor i
  let c := F.height i
  let R := F.radical i
  let b := F.twistSize i d
  have hN : 0 < N := zero_lt_one.trans_le (h.conductor_one_le i)
  have hc : 0 < c := zero_lt_one.trans_le (h.height_one_le i)
  have hR : 0 < R := zero_lt_one.trans_le (h.radical_one_le i)
  have hb : 0 < b := zero_lt_one.trans_le (h.size_one_le i d hd)
  have hHigh : F.centralValue i d ≤ A * N ^ (1 / 2 + η) * c ^ (-q) * b ^ p := by
    dsimp [q, p]
    rw [show -(1 / 2 - η) = -1 / 2 + η by ring]
    exact hValue i d hd hBSD hSha
  have hDist : b ^ p ≤ D ^ p * N ^ ((2 * θ + η) * p) := by
    rw [Real.rpow_mul hN.le, ← Real.mul_rpow hD.le (Real.rpow_nonneg hN.le _)]
    exact Real.rpow_le_rpow hb.le hdSize hp.le
  have hCore : c ^ q ≤ C * N ^ e := by
    have hI := mul_le_mul_of_nonneg_right (hLow.trans hHigh)
      (show 0 ≤ N ^ η * c ^ q by positivity)
    have hJ : L * c ^ q ≤ A * N ^ (1 / 2 + 2 * η) * b ^ p := by
      convert hI using 1
      · rw [Real.rpow_neg hN.le]
        field_simp
      · calc
          A * N ^ (1 / 2 + 2 * η) * b ^ p =
              A * (N ^ (1 / 2 + η) * N ^ η) * b ^ p := by
            rw [show 1 / 2 + 2 * η = (1 / 2 + η) + η by ring,
              Real.rpow_add hN (1 / 2 + η) η]
          _ = _ := by rw [Real.rpow_neg hc.le]; field_simp
    have hJ' : L * c ^ q ≤ A * D ^ p * N ^ e := by
      calc
        L * c ^ q ≤ A * N ^ (1 / 2 + 2 * η) * b ^ p := hJ
        _ ≤ A * N ^ (1 / 2 + 2 * η) * (D ^ p * N ^ ((2 * θ + η) * p)) :=
          mul_le_mul_of_nonneg_left hDist (by positivity)
        _ = _ := by
          dsimp [e]
          rw [Real.rpow_add hN (1 / 2 + 2 * η) ((2 * θ + η) * p)]
          ring
    dsimp [C]
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hL).2 (by simpa [mul_comm] using hJ')
  have hCore' : c ^ q ≤ C * K ^ e * R ^ e := by
    rw [mul_assoc, ← Real.mul_rpow hK.le hR.le]
    exact hCore.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le (hKN i) he.le) hC.le)
  change c ≤ (C * K ^ e) ^ q⁻¹ * R ^ freyExponent θ η
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hc.le q) hCore' (inv_pos.mpr hq).le
  rw [← Real.rpow_mul hc.le, mul_inv_cancel₀ hq.ne', Real.rpow_one,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hR.le e), ← Real.rpow_mul hR.le] at hr
  simpa [freyExponent, e, p, q, div_eq_mul_inv] using hr

/-- For any positive ε, a single choice of η works for the whole family. -/
theorem exists_freyExponent_le {θ ε : ℝ} (hθ : 0 ≤ θ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1 / 6 ∧ freyExponent θ η ≤ 1 + 2 * θ + ε := by
  let η := min (1 / 12 : ℝ) (ε / (12 + 24 * θ))
  have hden : 0 < 12 + 24 * θ := by positivity
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε hden)
  have hη' : η ≤ 1 / 12 := min_le_left _ _
  have hscale : η * (12 + 24 * θ) ≤ ε :=
    (le_div_iff₀ hden).1 (min_le_right _ _)
  refine ⟨η, hη, by linarith, ?_⟩
  rw [freyExponent_explicit, div_le_iff₀ (by linarith : 0 < 1 - 2 * η)]
  have hloss : η * (7 + 16 * θ + 6 * η) ≤ ε * (1 - 2 * η) := by
    calc
      η * (7 + 16 * θ + 6 * η) ≤ η * (8 + 16 * θ) :=
        mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = η * (12 + 24 * θ) * (2 / 3) := by ring
      _ ≤ ε * (2 / 3) := mul_le_mul_of_nonneg_right hscale (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le
  nlinarith only [hloss]

/-- The bound (4.3) after the analytic estimates have provided the twists. -/
theorem abc_bound (h : F.Estimates) {θ : ℝ} (hθ : 0 ≤ θ) (hw : F.TwistBounds θ) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ i,
      F.height i ≤ C * F.radical i ^ (1 + 2 * θ + ε) := by
  intro ε hε
  obtain ⟨η, hη, hη', hexp⟩ := exists_freyExponent_le hθ hε
  obtain ⟨C, hC, hBound⟩ := F.abc_bound_at h hθ hη hη' (hw η hη)
  refine ⟨C, hC, fun i => (hBound i).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (h.radical_one_le i) hexp) hC.le

/-- Theorem 4.1, with the arithmetic estimates stated in `Estimates`. -/
theorem theorem_4_1 (h : F.Estimates) (hw : F.TwistBounds 0) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ i,
      F.height i ≤ C * F.radical i ^ (1 + ε) := by
  simpa using F.abc_bound h (show (0 : ℝ) ≤ 0 from le_rfl) hw

end FreyArithmeticData
end AbcLFunctions

