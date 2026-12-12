import AbcLFunctions.JacobiMainRectangle

namespace AbcLFunctions.HeathBrown
open Finset
noncomputable section

/-- The contribution of the two leading terms to Lemma 6. J is the fixed
common factor (half the integral of W(x²)). The implied constant may depend
on J, ξ and ε, and is uniform in all lengths and coefficients. -/
theorem leadingForm_lemma_six {ξ : ℝ} (hξ : 1≤ξ) (hξ' : ξ≤2)
    (adm : AdmissibleExponent ξ) (J : ℂ) {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ (M N : ℝ) (Δ K H : ℕ), Squarefree Δ → Odd Δ →
      0<K → 0<H → (K:ℝ)≤M → (H:ℝ)≤N → (Δ:ℝ)≤N →
      ∀ (cols : Finset ℕ) (a : ℕ → ℂ),
      (∀ m∈cols, Odd m ∧ Squarefree m ∧ m≤H ∧ Δ.Coprime m) →
      ‖(Real.sqrt M:ℂ)*J*(leadingForm cols a (leadingThree Δ K) -
          leadingForm cols a (leadingFour Δ K))‖ ≤
        C*(Δ:ℝ)^4*(M*N)^ε*
          (Real.sqrt M*(K:ℝ)^(ξ-1/2) + Real.sqrt M*N/Real.sqrt K) *
          ∑ n ∈ cols,‖a n‖^2 := by
  let η := ε/7
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨A,hA,hmain⟩ := leadingForm_comparison hξ adm hη
  obtain ⟨D,hD,hdiv⟩ := cardDivisors_le_rpow hη
  refine ⟨(1+‖J‖)*A*D,by positivity,?_⟩
  intro M N Δ K H hd ho hK hH hKM hHN hdN cols a hc
  have hK' : (1:ℝ)≤K := by exact_mod_cast hK
  have hH' : (1:ℝ)≤H := by exact_mod_cast hH
  have hd' : (1:ℝ)≤Δ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd.ne_zero
  have hM := hK'.trans hKM
  have hN := hH'.trans hHN
  have hp : 0<M*N := mul_pos (by linarith) (by linarith)
  have hdP := hdN.trans (le_mul_of_one_le_left (by linarith : 0≤N) hM)
  have hKH : (K:ℝ)*H ≤ M*N := mul_le_mul hKM hHN (Nat.cast_nonneg _) (by linarith)
  have hscale : (K:ℝ)*(Δ:ℝ)^2*H ≤ (M*N)^3 := by
    calc
      _ = ((K:ℝ)*H)*(Δ:ℝ)^2 := by ring
      _ ≤ (M*N)*(M*N)^2 := mul_le_mul hKH (pow_le_pow_left₀ (Nat.cast_nonneg _) hdP 2)
        (sq_nonneg _) hp.le
      _ = _ := by ring
  have hpow : ((K:ℝ)*(Δ:ℝ)^2*H)^(2*η) ≤ (M*N)^(3*(2*η)) := by
    apply (Real.rpow_le_rpow (by positivity) hscale (by positivity : 0≤2*η)).trans_eq
    rw [←Real.rpow_natCast_mul hp.le]
    norm_num
  have hτ := (hdiv Δ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg Δ) hdP hη.le) hD.le)
  have hsmall : ((K:ℝ)*(Δ:ℝ)^2*H)^(2*η)*(Δ.divisors.card:ℝ) ≤ D*(M*N)^ε := by
    apply (mul_le_mul hpow hτ (Nat.cast_nonneg _) (by positivity)).trans_eq
    rw [←mul_left_comm,←Real.rpow_add hp,show 3*(2*η)+η=ε by dsimp [η];ring]
  have hδ₂ : (1:ℝ) ≤ (Δ:ℝ)^2 := one_le_pow₀ hd'
  have hδ₄ : (1:ℝ) ≤ (Δ:ℝ)^4 := one_le_pow₀ hd'
  have hδpow : ((Δ:ℝ)^2)^ξ ≤ (Δ:ℝ)^4 := by
    apply (Real.rpow_le_rpow_of_exponent_le hδ₂ hξ').trans_eq
    rw [Real.rpow_two]
    ring
  have hsize : (H:ℝ)+((K:ℝ)*(Δ:ℝ)^2)^ξ ≤ (Δ:ℝ)^4*(N+(K:ℝ)^ξ) := by
    rw [Real.mul_rpow (Nat.cast_nonneg K) (sq_nonneg _),mul_add]
    apply add_le_add (hHN.trans (le_mul_of_one_le_left (by linarith) hδ₄))
    exact (mul_le_mul_of_nonneg_left hδpow (by positivity)).trans_eq (mul_comm ..)
  have h := hmain Δ K H hd ho hK hH cols a hc
  simp only [Nat.cast_mul,Nat.cast_pow] at h
  have hfac : A*((K:ℝ)*(Δ:ℝ)^2*H)^(2*η)*(Δ.divisors.card:ℝ)/Real.sqrt K*
      ((H:ℝ)+((K:ℝ)*(Δ:ℝ)^2)^ξ) ≤ A*(D*(M*N)^ε)/Real.sqrt K*
        ((Δ:ℝ)^4*(N+(K:ℝ)^ξ)) := by
    rw [mul_assoc A]
    gcongr
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left h (by positivity)).trans
  have hE : 0 ≤ ∑ n∈cols,‖a n‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hE
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (show ‖J‖≤1+‖J‖ by linarith) (Real.sqrt_nonneg _))
    hfac (by positivity) (by positivity)).trans_eq
  rw [Real.rpow_sub (by positivity : 0<(K:ℝ)),←Real.sqrt_eq_rpow]
  ring

end
end AbcLFunctions.HeathBrown
