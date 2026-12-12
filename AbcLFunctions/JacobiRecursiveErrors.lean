import AbcLFunctions.JacobiLeadingRecursion

namespace AbcLFunctions.HeathBrown
noncomputable section

/-- Product of the two square roots in (20), keeping both divisor lengths.
This estimate does not require an ordering of D₁ and D₂. -/
theorem recursive_box_product {X N D₁ D₂ F : ℝ} (hX : 0≤X) (hN : 0≤N)
    (hd₁ : 0<D₁) (hd₂ : 0<D₂) (hf₁ : 1≤F*D₁) (hf₂ : 1≤F*D₂) :
    Real.sqrt (X+N/D₁)*Real.sqrt (X+N/D₂) ≤
      X+2*Real.sqrt (X*N*F)+N/Real.sqrt (D₁*D₂) := by
  have hadd {u v : ℝ} (hu : 0≤u) (hv : 0≤v) : Real.sqrt (u+v) ≤ Real.sqrt u+Real.sqrt v := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [Real.sq_sqrt hu,Real.sq_sqrt hv,mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]
  have h₁ : N/D₁ ≤ N*F := (div_le_iff₀ hd₁).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hf₁ hN])
  have h₂ : N/D₂ ≤ N*F := (div_le_iff₀ hd₂).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hf₂ hN])
  have hcross (D : ℝ) (h : N/D ≤ N*F) :
      Real.sqrt X*Real.sqrt (N/D) ≤ Real.sqrt (X*N*F) := by
    rw [←Real.sqrt_mul hX,mul_assoc]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h hX)
  have hdiag : Real.sqrt (N/D₁)*Real.sqrt (N/D₂) = N/Real.sqrt (D₁*D₂) := by
    rw [Real.sqrt_div hN,Real.sqrt_div hN,Real.sqrt_mul hd₁.le,div_mul_div_comm,Real.mul_self_sqrt hN]
  apply (mul_le_mul (hadd hX (div_nonneg hN hd₁.le)) (hadd hX (div_nonneg hN hd₂.le))
    (Real.sqrt_nonneg _) (by positivity)).trans
  calc
    _ = X+Real.sqrt X*Real.sqrt (N/D₁)+Real.sqrt X*Real.sqrt (N/D₂)+N/Real.sqrt (D₁*D₂) := by
      nlinarith only [Real.sq_sqrt hX,hdiag]
    _ ≤ _ := by linarith only [hcross D₁ h₁,hcross D₂ h₂]

/-- Inequality (19), with X=B^ξ.  F is any common loss in the lower
bounds on D₁,D₂, so it can be a small power of MN. -/
theorem recursive_error_three_bound {M N B D₁ D₂ F X : ℝ} (hM : 0<M)
    (hN : 0<N) (hB : 0<B) (hd₁ : 0<D₁) (hd₂ : 0<D₂) (hF : 1≤F) (hX : 0≤X)
    (hf₁ : 1≤F*D₁) (hf₂ : 1≤F*D₂) :
    M/N*Real.sqrt (D₁*D₂)*
        min 1 (N/Real.sqrt (M*B)/(D₁*D₂))*
        (Real.sqrt (X+N/D₁)*Real.sqrt (X+N/D₂)) ≤
      2*F*(M+M/Real.sqrt (M*B)*X) := by
  let S := Real.sqrt (D₁*D₂)
  let L := Real.sqrt (M*B)
  let z := min 1 (N/L/(D₁*D₂))
  have hS : 0<S := Real.sqrt_pos.mpr (mul_pos hd₁ hd₂)
  have hL : 0<L := Real.sqrt_pos.mpr (mul_pos hM hB)
  have hF' := zero_lt_one.trans_le hF
  have hSsq : S^2 = D₁*D₂ := Real.sq_sqrt (mul_nonneg hd₁.le hd₂.le)
  have hFS : 1≤F*S := by
    have h := mul_le_mul hf₁ hf₂ zero_le_one (mul_nonneg hF'.le hd₁.le)
    nlinarith only [h,hSsq,mul_nonneg hF'.le hS.le,
      show F^2*S^2=F^2*(D₁*D₂) by rw [hSsq],
      sq_nonneg (1-F*S)]
  have hz₀ : 0≤z := le_min zero_le_one (by positivity)
  have hz₁ : z≤1 := min_le_left .. 
  have hz₂ : z*S^2 ≤ N/L := by
    rw [hSsq]; exact (le_div_iff₀ (mul_pos hd₁ hd₂)).mp (min_le_right ..)
  have hzsq : (z*S)^2 ≤ N/L := by
    have hzz : z*z≤z := mul_le_of_le_one_right hz₀ hz₁
    nlinarith only [mul_le_mul_of_nonneg_right hzz (sq_nonneg S),hz₂]
  let P := M/N*S*z
  have hP : 0≤P := by dsimp [P]; positivity
  have hx : P*X ≤ F*(M/L*X) := by
    have h' : z*S≤F*(N/L) := by
      have h := mul_le_mul_of_nonneg_left hFS (mul_nonneg hz₀ hS.le)
      nlinarith only [h,mul_le_mul_of_nonneg_left hz₂ hF'.le]
    calc
      _ = (M/N*X)*(z*S) := by dsimp [P];ring
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_left h' (by positivity : 0≤M/N*X)).trans_eq
        field_simp
  have hn : P*(N/S)≤M := by
    dsimp only [P]
    calc
      _ = M*z := by field_simp
      _ ≤ M := mul_le_of_le_one_right hM.le hz₁
  have hcross : 2*P*Real.sqrt (X*N*F) ≤ M+F*(M/L*X) := by
    have hG : (P*Real.sqrt (X*N*F))^2 ≤ M*(F*(M/L*X)) := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      calc
        _ = (M^2/N^2*(X*N*F))*(z*S)^2 := by dsimp [P]; ring
        _ ≤ _ := by
          apply (mul_le_mul_of_nonneg_left hzsq (by positivity : 0≤M^2/N^2*(X*N*F))).trans_eq
          field_simp
    have hright : 0≤M+F*(M/L*X) := by positivity
    nlinarith only [hG,sq_nonneg (M-F*(M/L*X)),hright,
      mul_nonneg hP (Real.sqrt_nonneg (X*N*F))]
  have hr := mul_le_mul_of_nonneg_left (recursive_box_product hX hN.le hd₁ hd₂ hf₁ hf₂) hP
  change P*_ ≤ 2*F*(M+M/L*X)
  apply hr.trans
  change P*(X+2*Real.sqrt (X*N*F)+N/S) ≤ _
  nlinarith only [hx,hn,hcross,mul_le_mul_of_nonneg_right hF hM.le]

/-- The subsidiary term (21). L=√(M/B), X=B^ξ. The last input is
exactly (22) with its small power and fixed multiplicative constant in F. -/
theorem recursive_error_four_bound {L N X Δ D₁ D₂ F : ℝ} (hL : 0<L)
    (hN : 0<N) (hX : 0≤X) (hΔ : 1≤Δ) (hd₁ : 0<D₁) (hd₂ : 0<D₂) (hF : 1≤F)
    (hf₁ : 1≤F*D₁) (hf₂ : 1≤F*D₂) (hprod : L≤F*Δ*(D₁*D₂)) :
    L/Real.sqrt (D₁*D₂)*(Real.sqrt (X+N/D₁)*Real.sqrt (X+N/D₂)) ≤
      2*F*Δ*(L*X+N) := by
  let S := Real.sqrt (D₁*D₂)
  have hS : 0<S := Real.sqrt_pos.mpr (mul_pos hd₁ hd₂)
  have hSsq : S^2 = D₁*D₂ := Real.sq_sqrt (mul_nonneg hd₁.le hd₂.le)
  have hF' := zero_lt_one.trans_le hF
  have hΔ' := zero_lt_one.trans_le hΔ
  have hFS : 1≤F*S := by
    have h := mul_le_mul hf₁ hf₂ zero_le_one (mul_nonneg hF'.le hd₁.le)
    nlinarith only [h,mul_nonneg hF'.le hS.le,
      show F^2*S^2=F^2*(D₁*D₂) by rw [hSsq],sq_nonneg (1-F*S)]
  have hLX : L/S*X ≤ F*(L*X) := by
    have h := (div_le_iff₀ hS).mpr hFS
    calc
      _ = (L*X)*(1/S) := by ring
      _ ≤ (L*X)*F := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := mul_comm .. 
  have hLN : L/S*(N/S) ≤ F*Δ*N := by
    calc
      _ = (L/S^2)*N := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hN.le
        exact (div_le_iff₀ (pow_pos hS 2)).mpr (hSsq.symm ▸ hprod)
  have hcross : 2*(L/S)*Real.sqrt (X*N*F) ≤ F*(L*X)+F*Δ*N := by
    have hP : (L/S*Real.sqrt (X*N*F))^2 ≤ F*(L*X)*(F*Δ*N) := by
      rw [mul_pow,Real.sq_sqrt (by positivity),div_pow]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (pow_pos hS 2)).mpr
      rw [hSsq]
      have h := mul_le_mul_of_nonneg_left hprod (show 0≤L*X*N*F by positivity)
      nlinarith only [h]
    have hright : 0≤F*(L*X)+F*Δ*N := by positivity
    nlinarith only [hP,sq_nonneg (F*(L*X)-F*Δ*N),hright,
      mul_nonneg (div_nonneg hL.le hS.le) (Real.sqrt_nonneg (X*N*F))]
  apply (mul_le_mul_of_nonneg_left (recursive_box_product hX hN.le hd₁ hd₂ hf₁ hf₂)
    (div_nonneg hL.le hS.le)).trans
  change L/S*(X+2*Real.sqrt (X*N*F)+N/S) ≤ _
  nlinarith only [hLX,hLN,hcross,mul_le_mul_of_nonneg_right hΔ (show 0≤F*L*X by positivity)]

private theorem recursive_root_weight {M B ξ : ℝ} (hM : 0<M) (hB : 0<B) :
    M/Real.sqrt (M*B)*B^ξ = Real.sqrt M*B^(ξ-1/2) := by
  rw [Real.sqrt_mul hM.le,Real.rpow_sub hB,←Real.sqrt_eq_rpow]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hM),ne_of_gt (Real.sqrt_pos.mpr hB)]
  exact (Real.sq_sqrt hM.le).symm

/-- With the box bounds (20) inserted into (19), the E₃ factor has the
K-dependence of Lemma 6. F measures the losses in the divisor ranges and
Z the common coefficient of the two side estimates in (20). -/
theorem recursive_error_three_at_cutoff {M N B K D₁ D₂ F Z ξ Y₁ Y₂ : ℝ}
    (hM : 0<M) (hN : 0<N) (hB : 0<B) (hBK : B≤K) (hξ : 1/2≤ξ)
    (hd₁ : 0<D₁) (hd₂ : 0<D₂) (hF : 1≤F) (hZ : 0≤Z)
    (hf₁ : 1≤F*D₁) (hf₂ : 1≤F*D₂)
    (hb₁ : Y₁≤Z*(B^ξ+N/D₁)) (hb₂ : Y₂≤Z*(B^ξ+N/D₂)) :
    M/N*Real.sqrt (D₁*D₂)*min 1 (N/Real.sqrt (M*B)/(D₁*D₂))*
      (Real.sqrt Y₁*Real.sqrt Y₂) ≤
      2*F*Z*(M+Real.sqrt M*K^(ξ-1/2)) := by
  let P := M/N*Real.sqrt (D₁*D₂)*min 1 (N/Real.sqrt (M*B)/(D₁*D₂))
  have hP : 0≤P := by dsimp [P]; positivity
  have h := mul_le_mul (Real.sqrt_le_sqrt hb₁) (Real.sqrt_le_sqrt hb₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul hZ,Real.sqrt_mul hZ] at h
  have h' := recursive_error_three_bound (X:=B^ξ) hM hN hB hd₁ hd₂ hF (by positivity) hf₁ hf₂
  rw [recursive_root_weight hM hB] at h'
  change P*_ ≤ _
  calc
    _ ≤ P*((Real.sqrt Z*Real.sqrt (B^ξ+N/D₁))*(Real.sqrt Z*Real.sqrt (B^ξ+N/D₂))) :=
      mul_le_mul_of_nonneg_left h hP
    _ = Z*(P*(Real.sqrt (B^ξ+N/D₁)*Real.sqrt (B^ξ+N/D₂))) := by
      nlinarith only [show (Real.sqrt Z)^2*(P*(Real.sqrt (B^ξ+N/D₁)*Real.sqrt (B^ξ+N/D₂)))=
        Z*(P*(Real.sqrt (B^ξ+N/D₁)*Real.sqrt (B^ξ+N/D₂))) by rw [Real.sq_sqrt hZ]]
    _ ≤ Z*(2*F*(M+Real.sqrt M*B^(ξ-1/2))) := mul_le_mul_of_nonneg_left h' hZ
    _ ≤ _ := by
      rw [←mul_assoc,show Z*(2*F)=2*F*Z by ring]
      gcongr

/-- Inequalities (20)–(22) at the cutoff K in the E₄ contribution of
Lemma 6. The lower product bound is used in its original scale. -/
theorem recursive_error_four_at_cutoff {M N B K Δ D₁ D₂ F Z ξ Y₁ Y₂ : ℝ}
    (hM : 0<M) (hN : 0<N) (hB : 0<B) (hBK : B≤K) (hξ : 1/2≤ξ) (hΔ : 1≤Δ)
    (hd₁ : 0<D₁) (hd₂ : 0<D₂) (hF : 1≤F) (hZ : 0≤Z)
    (hf₁ : 1≤F*D₁) (hf₂ : 1≤F*D₂)
    (hprod : Real.sqrt (M/B)≤F*Δ*(D₁*D₂))
    (hb₁ : Y₁≤Z*(B^ξ+N/D₁)) (hb₂ : Y₂≤Z*(B^ξ+N/D₂)) :
    Real.sqrt (M/(B*D₁*D₂))*(Real.sqrt Y₁*Real.sqrt Y₂) ≤
      2*F*Δ*Z*(Real.sqrt M*K^(ξ-1/2)+N) := by
  let L := Real.sqrt (M/B)
  have hL : 0<L := Real.sqrt_pos.mpr (div_pos hM hB)
  have h := mul_le_mul (Real.sqrt_le_sqrt hb₁) (Real.sqrt_le_sqrt hb₂)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul hZ,Real.sqrt_mul hZ] at h
  have h' := recursive_error_four_bound (X:=B^ξ) hL hN (by positivity) hΔ hd₁ hd₂ hF hf₁ hf₂ hprod
  have he : L*B^ξ=Real.sqrt M*B^(ξ-1/2) := by
    dsimp only [L]
    rw [Real.sqrt_div hM.le,Real.rpow_sub hB,←Real.sqrt_eq_rpow]
    ring
  rw [he] at h'
  have hP : Real.sqrt (M/(B*D₁*D₂)) = L/Real.sqrt (D₁*D₂) := by
    dsimp only [L]
    rw [←Real.sqrt_div (div_nonneg hM.le hB.le)]
    congr 1
    ring
  rw [hP]
  let P := L/Real.sqrt (D₁*D₂)
  change P*_ ≤ _
  calc
    _ ≤ P*((Real.sqrt Z*Real.sqrt (B^ξ+N/D₁))*(Real.sqrt Z*Real.sqrt (B^ξ+N/D₂))) :=
      mul_le_mul_of_nonneg_left h (div_nonneg hL.le (Real.sqrt_nonneg _))
    _ = Z*(P*(Real.sqrt (B^ξ+N/D₁)*Real.sqrt (B^ξ+N/D₂))) := by
      nlinarith only [show (Real.sqrt Z)^2*(P*(Real.sqrt (B^ξ+N/D₁)*Real.sqrt (B^ξ+N/D₂)))=
        Z*(P*(Real.sqrt (B^ξ+N/D₁)*Real.sqrt (B^ξ+N/D₂))) by rw [Real.sq_sqrt hZ]]
    _ ≤ Z*(2*F*Δ*(Real.sqrt M*B^(ξ-1/2)+N)) := mul_le_mul_of_nonneg_left h' hZ
    _ ≤ _ := by
      rw [←mul_assoc,show Z*(2*F*Δ)=2*F*Δ*Z by ring]
      gcongr

end
end AbcLFunctions.HeathBrown
