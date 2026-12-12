import AbcLFunctions.AdjointSmallConductor
import AbcLFunctions.AdjointSmallContour

/-! Uniform lower bound for the symmetric-square value at bounded conductor. -/

namespace AbcLFunctions
open Complex Set

noncomputable section

/-- Exponential smoothing at a power of four detects an even prime-power coefficient.
The error decays as the inverse square root of the scale, uniformly at bounded conductor. -/
theorem small_adjoint_uniform_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ {Q value : ℝ}, 1 ≤ Q → Q ≤ 142 → AdjointLData Q value → c ≤ value := by
  obtain ⟨C,hC,k,hstrip⟩ := zeta_adjoint_small_conductor_strip
  obtain ⟨K,hK,herr⟩ := adjoint_small_smoothed_error C k hC
  let e := Real.exp (-1)
  have he : 0 < e := Real.exp_pos _
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (K / (e/4)) (by norm_num : (1 : ℝ) < 2)
  let n : ℕ := 2^(2*j)
  let X : ℝ := n
  have hX : 0 < X := by dsimp [X,n]; positivity
  have hsqr : X = ((2 : ℝ)^j)^2 := by
    dsimp only [X, n]
    push_cast
    rw [← pow_mul, Nat.mul_comm]
  have hinv : X^(-1/2 : ℝ) = ((2 : ℝ)^j)⁻¹ := by
    rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg hX.le, ← Real.sqrt_eq_rpow, hsqr, Real.sqrt_sq (by positivity)]
  have herror : K * X^(-1/2 : ℝ) ≤ e/4 := by
    rw [hinv, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ (by positivity)).mp hj])
  refine ⟨(e/4)/X, by positivity, ?_⟩
  intro Q value hQ hsmall D
  let L := fun s : ℂ => riemannZeta s * D.L s
  let J := fun s : ℂ => riemannZeta₁ s * D.L s
  let a := zetaSymmetricSquareCoefficient D.root
  have hJ : Differentiable ℂ J := differentiable_riemannZeta₁.mul D.entire
  have hregen (s : ℂ) (hs : s ≠ 1) : J s = (s-1)*L s := by
    dsimp only [J,L]
    rw [riemannZeta_eq_inv_sub_mul hs]
    field_simp [sub_ne_zero.mpr hs]
  have hsum := (summable_nat_add_iff 1).mpr
    (summable_zetaSymmetricSquareCoefficient D.root D.local_degree D.local_root_norm (le_rfl : (5 : ℝ) ≤ 5))
  have hseries (t : ℝ) : L ⟨5,t⟩ = ∑' i : ℕ, (a (i+1) : ℂ) * ((i+1 : ℕ) : ℂ)^(-(⟨5,t⟩ : ℂ)) :=
    zeta_mul_symmetricSquare_eq_series D.root D.local_degree D.local_root_norm D.real_local_coefficient
      (s := ⟨5,t⟩) le_rfl (D.eulerProduct _ (by norm_num))
  have hgrow (z : ℂ) (hz : z.re ∈ Icc (-1/2 : ℝ) 5) (ht : 1 ≤ |z.im|) : ‖L z‖ ≤ (C*2^k)*|z.im|^k := by
    calc
      _ ≤ C*(1+|z.im|)^k := hstrip hQ hsmall D z hz (Or.inr ht)
      _ ≤ C*(2*|z.im|)^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hC
      _ = _ := by rw [mul_pow, mul_assoc]
  obtain ⟨hS,hE⟩ := herr a L J value (fun z _ => hJ.analyticAt z) (by simp [J,D.centralValue])
    (fun z _ => hregen z) hsum hseries ⟨_, by positivity, k, hgrow⟩
    (fun t => hstrip hQ hsmall D ⟨-1/2,t⟩ (by norm_num) (Or.inl rfl)) X hX
  have hA : ∀ m, 0 ≤ a m := zetaSymmetricSquareCoefficient_nonneg D.root D.local_root_cases
  have hW : adjointSmallWeight X n = e := by
    simp only [adjointSmallWeight, show (n : ℝ) = X from rfl, div_self hX.ne', one_mul, e]
  have hcoef : 1/2 ≤ a n :=
    zetaSymmetricSquareCoefficient_even_prime_power D.root Nat.prime_two j (D.local_root_cases 2 Nat.prime_two)
  have hterm := hS.le_tsum n (fun m _ => mul_nonneg (hA m) (by unfold adjointSmallWeight; positivity))
  rw [hW] at hterm
  have hmass := (mul_le_mul_of_nonneg_right hcoef he.le).trans hterm
  apply (div_le_iff₀ hX).2
  linarith [(le_abs_self _).trans (hE.trans herror)]

end
end AbcLFunctions
