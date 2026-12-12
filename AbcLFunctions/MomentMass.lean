import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! The weight-mass estimate (3.5) from a summable divisor-weight majorant. -/

open scoped BigOperators

namespace AbcLFunctions

/-- Counting both signs gives at most `2Y` nonzero integer parameters of
absolute value at most `Y`. -/
theorem card_signedParameters_le (s : Finset ℤ) {Y : ℝ} (hY : 0 ≤ Y)
    (hs : ∀ d ∈ s, d ≠ 0 ∧ (d.natAbs : ℝ) ≤ Y) :
    (s.card : ℝ) ≤ 2 * Y := by
  let H : ℕ := ⌊Y⌋₊
  let t : Finset ℤ := (Finset.Icc (-(H : ℤ)) (H : ℤ)).erase 0
  have hsub : s ⊆ t := by
    intro d hd
    obtain ⟨hne, hbound⟩ := hs d hd
    have hnat : d.natAbs ≤ H := (Nat.le_floor_iff hY).mpr hbound
    have hcast : (d.natAbs : ℤ) ≤ (H : ℤ) := by exact_mod_cast hnat
    rw [Int.natCast_natAbs] at hcast
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_Icc.mpr (abs_le.mp hcast)⟩
  have ht : t.card = 2 * H := by
    dsimp [t]
    rw [Finset.card_erase_of_mem, Int.card_Icc]
    · omega
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  calc
    (s.card : ℝ) ≤ (t.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ = 2 * (H : ℝ) := by rw [ht]; push_cast; rfl
    _ ≤ 2 * Y := mul_le_mul_of_nonneg_left (Nat.floor_le hY) (by norm_num)

/-- Summing over the second coordinate gives the upper bound in (3.5), with
`P m = τ(m)^5` in the paper. The weight bound includes the factor `1/2`. -/
theorem sum_twistWeights_le (s : Finset (ℤ × ℕ)) (w : ℤ × ℕ → ℝ) (P : ℕ → ℝ)
    {X H : ℝ} (hX : 0 < X) (hH : 0 ≤ H) (hP : ∀ m, 0 ≤ P m)
    (hindices : ∀ i ∈ s, i.1 ≠ 0 ∧ 0 < i.2 ∧
      (i.1.natAbs : ℝ) * (i.2 : ℝ) ^ (2 : ℕ) < 2 * X)
    (hweight : ∀ i ∈ s, w i ≤ H * P i.2 / 2)
    (hsum : Summable (fun m : ℕ => P m / (m : ℝ) ^ (2 : ℕ))) :
    ∑ i ∈ s, w i ≤ (2 * H * ∑' m : ℕ, P m / (m : ℝ) ^ (2 : ℕ)) * X := by
  let ms : Finset ℕ := s.image Prod.snd
  let fiber (m : ℕ) : Finset (ℤ × ℕ) := s.filter (fun i => i.2 = m)
  have hsplit : ∑ m ∈ ms, ∑ i ∈ fiber m, w i = ∑ i ∈ s, w i :=
    Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem Prod.snd hi) w
  have hterm (m : ℕ) (hm : m ∈ ms) :
      ∑ i ∈ fiber m, w i ≤ (2 * H * X) * (P m / (m : ℝ) ^ (2 : ℕ)) := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    have hm₀ : 0 < (j.2 : ℝ) := by exact_mod_cast (hindices j hj).2.1
    let Y : ℝ := 2 * X / (j.2 : ℝ) ^ (2 : ℕ)
    have hY : 0 ≤ Y := by dsimp [Y]; positivity
    have himage : (fiber j.2).card = ((fiber j.2).image Prod.fst).card := by
      symm
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp (show a ∈ fiber j.2 from ha)).2
      have hb' := (Finset.mem_filter.mp (show b ∈ fiber j.2 from hb)).2
      exact Prod.ext hab (ha'.trans hb'.symm)
    have hcard : ((fiber j.2).card : ℝ) ≤ 2 * Y := by
      rw [himage]
      apply card_signedParameters_le _ hY
      intro d hd
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨his, hieq⟩ := Finset.mem_filter.mp hi
      obtain ⟨hne, _, hb⟩ := hindices i his
      refine ⟨hne, ?_⟩
      rw [hieq] at hb
      exact (le_div_iff₀ (by positivity : 0 < (j.2 : ℝ) ^ (2 : ℕ))).mpr hb.le
    calc
      ∑ i ∈ fiber j.2, w i ≤ ∑ _i ∈ fiber j.2, H * P j.2 / 2 := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨his, heq⟩ := Finset.mem_filter.mp hi
        simpa only [heq] using hweight i his
      _ = ((fiber j.2).card : ℝ) * (H * P j.2 / 2) := by simp [nsmul_eq_mul]
      _ ≤ (2 * Y) * (H * P j.2 / 2) :=
        mul_le_mul_of_nonneg_right hcard
          (div_nonneg (mul_nonneg hH (hP j.2)) (by norm_num))
      _ = (2 * H * X) * (P j.2 / (j.2 : ℝ) ^ (2 : ℕ)) := by dsimp [Y]; ring
  calc
    ∑ i ∈ s, w i = ∑ m ∈ ms, ∑ i ∈ fiber m, w i := hsplit.symm
    _ ≤ ∑ m ∈ ms, (2 * H * X) * (P m / (m : ℝ) ^ (2 : ℕ)) := Finset.sum_le_sum hterm
    _ = (2 * H * X) * ∑ m ∈ ms, P m / (m : ℝ) ^ (2 : ℕ) := by rw [Finset.mul_sum]
    _ ≤ (2 * H * X) * ∑' m : ℕ, P m / (m : ℝ) ^ (2 : ℕ) :=
      mul_le_mul_of_nonneg_left (hsum.sum_le_tsum ms
        (fun m _ => div_nonneg (hP m) (by positivity)))
        (by positivity)
    _ = _ := by ring

end AbcLFunctions
