import AbcLFunctions.FreyLeftDirichletEuler
import JacobiReflectionMatrix

namespace AbcLFunctions.DirichletSide
open Complex
noncomputable section

/-- Uniform bound for the actual Dirichlet matrix entries on the left lines of §4.2.
The height exponent works simultaneously for all distances from the imaginary axis
and for every size of the subpower loss. -/
theorem jacobiReflectionEntry_left_uniform :
    ∃ k : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℝ, 0 < B ∧
      ∀ (ρ : ℝ), 0 ≤ ρ → ρ ≤ 1/4 → ∀ (m : ℕ) [NeZero m], 4 ∣ m →
      ∀ (M : ℕ), 0 < M → ∀ (ψ : ProjectionChar (UnitSquareClass m))
      (C : UnitSquareClass m) (w : ℂ), w.re = -ρ →
      ‖jacobiReflectionEntry M.primeFactors ψ C w‖ ≤ B * (1 + |w.im|)^k *
        ((squareClassDirichletCharacter ψ).conductor : ℝ)^(1/2+ρ) * (M:ℝ)^(ρ+δ) := by
  classical
  obtain ⟨A,hA,k,hg⟩ := gammaRatio_uniform_strip_bound (-(1/4):ℝ) (b := 0) (by norm_num)
  refine ⟨k,fun δ hδ => ?_⟩
  obtain ⟨K,hK,he⟩ := omittedEuler_left_ratio_uniform hδ
  have hA₀ : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A * 2^k * K, by positivity, ?_⟩
  intro ρ hρ hρ' m _ h4 M hM ψ C w hw
  let χ := squareClassDirichletCharacter ψ
  by_cases h : ∃ i : {n : ℕ // n.Coprime m}, natUnitSquareClass i.val i.property = C
  · let i := h.choose
    let θ := primitiveJacobiTwist χ i.val
    let : NeZero (χ.conductor * squarefreePart i.val) :=
      ⟨mul_ne_zero χ.conductor_ne_zero (squarefree_squarefreePart _).ne_zero⟩
    have hi : i.val ≠ 0 := by
      intro hz
      have hc := i.property
      rw [hz, Nat.coprime_zero_left] at hc
      exact (by decide : ¬ 4 ∣ 1) (hc ▸ h4)
    have hθ : θ.IsPrimitive := primitiveJacobiTwist_isPrimitive χ
      (even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4)) hi i.property
    have hg' := hg _ θ w ⟨by linarith,by linarith⟩
    have hw' : 1 + ‖w‖ ≤ 2*(1+|w.im|) := by
      have hh := Complex.norm_le_abs_re_add_abs_im w
      rw [hw,abs_neg,abs_of_nonneg hρ] at hh
      linarith [abs_nonneg w.im]
    have bound := hg'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hw' k) hA₀.le)
    have hpow : ‖(χ.conductor:ℂ)^((1/2:ℂ)-w)‖ =
        (χ.conductor:ℝ)^(1/2+ρ) := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero χ.conductor_ne_zero)]
      congr 1
      simp [hw]
    rw [jacobiReflectionEntry, dite_eq_left h]
    change ‖reflectionMultiplier θ M.primeFactors χ.conductor w‖ ≤ _
    simp only [reflectionMultiplier, norm_mul, DirichletCharacter.norm_rootNumber hθ, mul_one, hpow]
    calc
      _ ≤ (χ.conductor:ℝ)^(1/2+ρ) * (A * (2 * (1+|w.im|))^k) *
          (K*(M:ℝ)^(ρ+δ)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left bound (by positivity)) (he ρ hρ M hM _ θ w hw)
            (norm_nonneg _) (by positivity)
      _ = _ := by rw [mul_pow]; dsimp only [χ]; ring
  · rw [jacobiReflectionEntry, dite_eq_right h, norm_zero]
    positivity

end
end AbcLFunctions.DirichletSide
