import AbcLFunctions.JacobiGcdReduction

namespace AbcLFunctions.HeathBrown
open Finset
noncomputable section

/-- Iterate Heath-Brown's Lemma 2 on its actual dyadic norms until the column
height is at most Δ. The input E bounds the sum of the small gcd layers at
every visited scale. The terminal contribution uses the actual row mass. -/
theorem heathBrown_repeated_reduction {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (rows : Finset ℕ) (w : ℕ → ℝ) {N₀ Δ E : ℝ} (R : ℕ),
      (∀ m∈rows,0≤w m) → 1≤Δ → 0<N₀ → N₀≤Δ^(R+1) → 0≤E →
      (∀ N : ℝ,Δ<N → N≤N₀ → (∑ δ∈Icc 1 ⌊Δ⌋₊,layerNorm δ rows (dyadicColumns N) w)≤E) →
      weightedJacobiNorm rows (dyadicColumns N₀) w ≤
        (1+C*N₀^ε)^R*((∑ m∈rows,|w m|)*(2*Δ)+E) := by
  obtain ⟨C,hC,step⟩ := heathBrown_lemma_two hε
  refine ⟨C,hC,?_⟩
  intro rows w N₀ Δ E R hw hΔ hN₀ hbound hE hsmall
  let A := C*N₀^ε
  let T := (∑ m∈rows,|w m|)*(2*Δ)
  have hA : 0≤A := by dsimp [A];positivity
  have hT : 0≤T := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by linarith)
  have hA1 : 1≤1+A := by linarith
  have hbase {N : ℝ} (hN : 0<N) (hlt : N≤Δ) :
      weightedJacobiNorm rows (dyadicColumns N) w ≤ T := by
    apply (weightedJacobiNorm_dyadic_elementary rows w hN.le).trans
    exact mul_le_mul_of_nonneg_left (by linarith) (sum_nonneg fun _ _ => abs_nonneg _)
  suffices key : ∀ r : ℕ, ∀ N : ℝ,0<N → N≤N₀ → N≤Δ^(r+1) →
      weightedJacobiNorm rows (dyadicColumns N) w ≤ (1+A)^r*(T+E) from
    key R N₀ hN₀ le_rfl hbound
  intro r
  induction r with
  | zero =>
    intro N hN _ hb
    simp only [zero_add,pow_one] at hb
    simpa using (hbase hN hb).trans (le_add_of_nonneg_right hE)
  | succ r ih =>
    intro N hN hle hb
    let U := (1+A)^r*(T+E)
    have hU : T+E≤U := le_mul_of_one_le_left (add_nonneg hT hE) (one_le_pow₀ hA1)
    by_cases hterm : N≤Δ
    · apply ((hbase hN hterm).trans (le_add_of_nonneg_right hE)).trans
      exact le_mul_of_one_le_left (add_nonneg hT hE) (one_le_pow₀ hA1)
    obtain ⟨N₁,hp,hdiv,h⟩ := step rows w N Δ hw hΔ (le_of_not_ge hterm)
    have hΔp : 0<Δ := zero_lt_one.trans_le hΔ
    have h1 : N₁≤Δ^(r+1) := hdiv.trans ((div_le_iff₀ hΔp).mpr (by rwa [←pow_succ]))
    have h2 : N₁≤N₀ := (hdiv.trans (div_le_self hN.le hΔ)).trans hle
    have h3 := ih N₁ hp h2 h1
    have hcoef : C*N^ε≤A := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hN.le hle hε.le) hC.le
    apply h.trans
    calc
      _ ≤ E+A*U := add_le_add (hsmall N (lt_of_not_ge hterm) hle)
        ((mul_le_mul_of_nonneg_left h3 (by positivity)).trans
          (mul_le_mul_of_nonneg_right hcoef ((add_nonneg hT hE).trans hU)))
      _ ≤ U+A*U := add_le_add ((le_add_of_nonneg_left hT).trans hU) le_rfl
      _ = _ := by dsimp only [U]; rw [pow_succ]; ring

/-- Individual δ⁴ losses from Lemma 6 sum to Δ⁵ in equation (24). -/
theorem heathBrown_repeated_layer_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (rows : Finset ℕ) (w : ℕ → ℝ) {N₀ Δ U : ℝ} (R : ℕ),
      (∀ m∈rows,0≤w m) → 1≤Δ → 0<N₀ → N₀≤Δ^(R+1) → 0≤U →
      (∀ (N : ℝ),Δ<N → N≤N₀ → ∀ δ∈Icc 1 ⌊Δ⌋₊,
        layerNorm δ rows (dyadicColumns N) w ≤ (δ:ℝ)^4*U) →
      weightedJacobiNorm rows (dyadicColumns N₀) w ≤
        (1+C*N₀^ε)^R*((∑ m∈rows,|w m|)*(2*Δ)+Δ^5*U) := by
  obtain ⟨C,hC,h⟩ := heathBrown_repeated_reduction hε
  refine ⟨C,hC,?_⟩
  intro rows w N₀ Δ U R hw hΔ hN₀ hb hU hδ
  have hΔ' : 0≤Δ := zero_le_one.trans hΔ
  apply h rows w R hw hΔ hN₀ hb (by positivity)
  intro N hN hn
  calc
    _ ≤ ∑ _δ∈Icc 1 ⌊Δ⌋₊,Δ^4*U := by
      apply sum_le_sum
      intro δ hi
      have hd : (δ:ℝ)≤Δ := (Nat.cast_le.mpr (mem_Icc.mp hi).2).trans (Nat.floor_le hΔ')
      exact (hδ N hN hn δ hi).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hd 4) hU)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
      apply (mul_le_mul_of_nonneg_right (Nat.floor_le hΔ') (by positivity : 0≤Δ^4*U)).trans_eq
      ring

end
end AbcLFunctions.HeathBrown
