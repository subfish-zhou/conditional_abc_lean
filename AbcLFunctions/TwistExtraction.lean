import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Extracting a small twist from a first moment

The finite weighted-average argument and the choice of the smoothing scale
in §3.3 of Li–Liu–Zhai. The hypotheses here state the uniform estimates
that enter this part of the paper. They can also accommodate the conductor
loss in (4.2).
-/

open scoped BigOperators

namespace AbcLFunctions

/-- The simultaneous local restrictions on the twisting parameter in (3.1). -/
def TwistAdmissible (N : ℕ) (d : ℤ) : Prop :=
  d ≠ 0 ∧ Squarefree d.natAbs ∧ d.natAbs.Coprime (2 * N)

/-- Uniform small-twist assertion in Theorem 3.1. -/
def HasUniformTwistBounds {Curve : Type*} (N : Curve → ℕ) (L : Curve → ℤ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ D : ℝ, 0 < D ∧ ∃ B : ℝ, 0 < B ∧
      ∀ E, ∃ d : ℤ, TwistAdmissible (N E) d ∧
        (d.natAbs : ℝ) ≤ D * (N E : ℝ) ^ η ∧ B * (N E : ℝ) ^ (-η) ≤ L E d

/-- A finite collection of coefficients for (3.4). Positive mass must be
supported on the eligible twists with `|d| m² < 2X`. -/
structure TwistMoment {Curve : Type*} (N : Curve → ℕ) where
  indices : Curve → ℝ → Finset (ℤ × ℕ)
  weight : Curve → ℝ → (ℤ × ℕ) → ℝ
  weight_nonneg : ∀ E X i, i ∈ indices E X → 0 ≤ weight E X i
  weight_support : ∀ E X i, i ∈ indices E X → 0 < weight E X i →
    TwistAdmissible (N E) i.1 ∧ 0 < i.2 ∧
      (i.1.natAbs : ℝ) * (i.2 : ℝ) ^ (2 : ℕ) < 2 * X

/-- The smoothed first moment of the incomplete central values, as in (3.4). -/
def TwistMoment.value {Curve : Type*} {N : Curve → ℕ}
    (M : TwistMoment N) (L₀ : Curve → ℤ → ℝ) (E : Curve) (X : ℝ) : ℝ :=
  ∑ i ∈ M.indices E X, M.weight E X i * L₀ E i.1

/-- The weighted average step in (3.6). Signed central values are allowed. -/
theorem exists_pos_weight_of_moment_ge {ι : Type*} (s : Finset ι)
    (w v : ι → ℝ) {mass average : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hmass : ∑ i ∈ s, w i ≤ mass)
    (haverage : 0 < average) (hpositive : 0 < mass * average)
    (hmoment : mass * average ≤ ∑ i ∈ s, w i * v i) :
    ∃ i ∈ s, 0 < w i ∧ average ≤ v i := by
  classical
  have hpositiveWeight : ∃ i ∈ s, 0 < w i := by
    by_contra! h
    have hzero : ∑ i ∈ s, w i * v i = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [le_antisymm (h i hi) (hw i hi), zero_mul]
    linarith
  by_contra! h
  obtain ⟨j, hj, hjpos⟩ := hpositiveWeight
  have hstrict : ∑ i ∈ s, w i * v i < ∑ i ∈ s, w i * average := by
    apply Finset.sum_lt_sum
    · intro i hi
      rcases (hw i hi).eq_or_lt with hz | hpos
      · rw [← hz, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h i hi hpos).le (hw i hi)
    · exact ⟨j, hj, mul_lt_mul_of_pos_left (h j hj hjpos) hjpos⟩
  rw [← Finset.sum_mul] at hstrict
  exact (not_lt_of_ge hmoment) (hstrict.trans_le
    (mul_le_mul_of_nonneg_right hmass haverage.le))

/-- Uniform twist extraction from the residue lower bound (3.7), the
smoothed first-moment error (3.11), the total weight bound (3.5), and the
Euler-product restoration bound (3.12). The conductor loss `θ` is zero in
Theorem 3.1 and can be positive in §4.2. -/
theorem smallTwists_of_moment_with_loss {Curve : Type*} {N : Curve → ℕ}
    (hN : ∀ E, 0 < N E)
    {L₀ L localProduct : Curve → ℤ → ℝ} {κ : Curve → ℝ}
    (M : TwistMoment N) {θ : ℝ}
    (hweight : ∃ W : ℝ, 0 < W ∧ ∀ E X, 0 < X →
      ∑ i ∈ M.indices E X, M.weight E X i ≤ W * X)
    (hresidue : ∀ δ : ℝ, 0 < δ →
      ∃ k : ℝ, 0 < k ∧ ∀ E, k * (N E : ℝ) ^ (-δ) ≤ κ E)
    (herror : ∀ δ : ℝ, 0 < δ →
      ∃ K : ℝ, 0 < K ∧ ∀ E X, 0 < X →
        |M.value L₀ E X - κ E * X| ≤ K * (N E : ℝ) ^ (θ + δ) * Real.sqrt X)
    (hlocal : ∀ δ : ℝ, 0 < δ →
      ∃ F : ℝ, 0 < F ∧ ∀ E d, TwistAdmissible (N E) d →
        F * (N E : ℝ) ^ (-δ) ≤ localProduct E d)
    (hrestore : ∀ E d, TwistAdmissible (N E) d → L E d = localProduct E d * L₀ E d) :
    ∀ η : ℝ, 0 < η →
      ∃ D : ℝ, 0 < D ∧ ∃ B : ℝ, 0 < B ∧
        ∀ E, ∃ d : ℤ, TwistAdmissible (N E) d ∧
          (d.natAbs : ℝ) ≤ D * (N E : ℝ) ^ (2 * θ + η) ∧
          B * (N E : ℝ) ^ (-η) ≤ L E d := by
  intro η hη
  let δ : ℝ := η / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨W, hW, hmass⟩ := hweight
  obtain ⟨k, hk, hκ⟩ := hresidue δ hδ
  obtain ⟨K, hK, hmoment⟩ := herror δ hδ
  obtain ⟨F, hF, hproduct⟩ := hlocal δ hδ
  let A : ℝ := max 1 (2 * K / k)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  have hKk : 2 * K ≤ k * A := by
    have h : 2 * K / k ≤ A := le_max_right _ _
    simpa only [mul_comm A k] using (div_le_iff₀ hk).mp h
  refine ⟨2 * A ^ 2, by positivity, F * (k / (2 * W)), by positivity, ?_⟩
  intro E
  let n : ℝ := N E
  have hn : 0 < n := by
    dsimp [n]
    exact_mod_cast hN E
  have hn₁ : 1 ≤ n := by
    dsimp [n]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hN E).ne'
  let Y : ℝ := A * n ^ (θ + 2 * δ)
  have hY : 0 < Y := by dsimp [Y]; positivity
  let X : ℝ := Y ^ 2
  have hX : 0 < X := by dsimp [X]; positivity
  have hYX : Real.sqrt X = Y := Real.sqrt_sq hY.le
  have hcombine : n ^ (θ + δ) = n ^ (-δ) * n ^ (θ + 2 * δ) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have herrorLe : K * n ^ (θ + δ) * Real.sqrt X ≤ (k * n ^ (-δ)) * X / 2 := by
    have hscaled := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hKk (Real.rpow_nonneg hn.le (θ + δ))) hY.le
    rw [hcombine] at hscaled
    rw [hYX, hcombine]
    dsimp [X, Y] at hscaled ⊢
    nlinarith only [hscaled]
  have hmain : k * n ^ (-δ) * X / 2 ≤ M.value L₀ E X := by
    have hlow := (abs_le.mp (hmoment E X hX)).1
    have hres := mul_le_mul_of_nonneg_right (hκ E) hX.le
    change -(K * n ^ (θ + δ) * Real.sqrt X) ≤ M.value L₀ E X - κ E * X at hlow
    change k * n ^ (-δ) * X ≤ κ E * X at hres
    linarith only [hlow, hres, herrorLe]
  let t : ℝ := k / (2 * W) * n ^ (-δ)
  have ht : 0 < t := by dsimp [t]; positivity
  have hmass_t : W * X * t = k * n ^ (-δ) * X / 2 := by
    dsimp [t]
    field_simp
  have hwitness : ∃ i ∈ M.indices E X, 0 < M.weight E X i ∧ t ≤ L₀ E i.1 := by
    apply exists_pos_weight_of_moment_ge (M.indices E X) (M.weight E X) (fun i => L₀ E i.1)
      (M.weight_nonneg E X) (hmass E X hX) ht (by positivity : 0 < W * X * t)
    rw [hmass_t]
    exact hmain
  obtain ⟨⟨d, m⟩, hi, hw, hL₀⟩ := hwitness
  obtain ⟨hd, hm, hsupport⟩ := M.weight_support E X (d, m) hi hw
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hdsize : (d.natAbs : ℝ) ≤ 2 * X := by
    have hm₂ : (1 : ℝ) ≤ (m : ℝ) ^ (2 : ℕ) := by nlinarith
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hm₂).trans hsupport.le
  have hXeq : X = A ^ 2 * n ^ (2 * θ + η) := by
    dsimp [X, Y]
    rw [mul_pow, ← Real.rpow_mul_natCast hn.le]
    rw [show (θ + 2 * δ) * (↑(2 : ℕ) : ℝ) = 2 * θ + η by
      push_cast
      dsimp [δ]
      ring]
  have hloc := hproduct E d hd
  change F * n ^ (-δ) ≤ localProduct E d at hloc
  have hlocalscale : 0 ≤ localProduct E d :=
    (by positivity : 0 ≤ F * n ^ (-δ)).trans hloc
  have hproduct_exp : n ^ (-δ) * n ^ (-δ) = n ^ (-2 * δ) := by
    rw [← Real.rpow_add hn]
    congr 1
    ring
  have hexp : n ^ (-η) ≤ n ^ (-2 * δ) :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by dsimp [δ]; linarith)
  refine ⟨d, hd, ?_, ?_⟩
  · change (d.natAbs : ℝ) ≤ 2 * A ^ 2 * n ^ (2 * θ + η)
    rw [hXeq] at hdsize
    linarith only [hdsize]
  · rw [hrestore E d hd]
    change F * (k / (2 * W)) * n ^ (-η) ≤ localProduct E d * L₀ E d
    calc
      _ ≤ F * (k / (2 * W)) * n ^ (-2 * δ) := by gcongr
      _ = (F * n ^ (-δ)) * t := by
        dsimp [t]
        rw [← hproduct_exp]
        ring
      _ ≤ localProduct E d * L₀ E d :=
        mul_le_mul hloc hL₀ ht.le hlocalscale

/-- Theorem 3.1's small-twist conclusion from the estimates in §3.3. -/
theorem smallTwists_of_moment {Curve : Type*} {N : Curve → ℕ}
    (hN : ∀ E, 0 < N E)
    {L₀ L localProduct : Curve → ℤ → ℝ} {κ : Curve → ℝ}
    (M : TwistMoment N)
    (hweight : ∃ W : ℝ, 0 < W ∧ ∀ E X, 0 < X →
      ∑ i ∈ M.indices E X, M.weight E X i ≤ W * X)
    (hresidue : ∀ δ : ℝ, 0 < δ →
      ∃ k : ℝ, 0 < k ∧ ∀ E, k * (N E : ℝ) ^ (-δ) ≤ κ E)
    (herror : ∀ δ : ℝ, 0 < δ →
      ∃ K : ℝ, 0 < K ∧ ∀ E X, 0 < X →
        |M.value L₀ E X - κ E * X| ≤ K * (N E : ℝ) ^ δ * Real.sqrt X)
    (hlocal : ∀ δ : ℝ, 0 < δ →
      ∃ F : ℝ, 0 < F ∧ ∀ E d, TwistAdmissible (N E) d →
        F * (N E : ℝ) ^ (-δ) ≤ localProduct E d)
    (hrestore : ∀ E d, TwistAdmissible (N E) d → L E d = localProduct E d * L₀ E d) :
    HasUniformTwistBounds N L := by
  simpa only [HasUniformTwistBounds, mul_zero, zero_add] using smallTwists_of_moment_with_loss hN M
    (θ := 0) hweight hresidue (by simpa only [zero_add] using herror) hlocal hrestore

end AbcLFunctions
