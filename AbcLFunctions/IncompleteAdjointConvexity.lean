import AbcLFunctions.IncompleteAdjointAxis
import AbcLFunctions.IncompleteAdjointReflectionBound
import AbcLFunctions.AdjointCriticalLine

/-! Conductor-uniform strip growth for the incomplete symmetric square of a rational curve. -/

namespace AbcLFunctions
open Complex Set
noncomputable section
namespace TateLevelFrickeForms

/-- The continued function s L(s) has a conductor-uniform bound also to the
left of zero. Keeping the factor s avoids assuming regularity there. -/
theorem exists_mul_incompleteAdjoint_strip (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ E : RationalCurve, ∃ B : ℂ → ℂ,
      Differentiable ℂ B ∧ (∀ s : ℂ, 0 < s.re → B s = s*F.incompleteAdjoint E s) ∧
      ∀ u : ℂ, u.re ∈ Icc (-(3/4):ℝ) 5 → ‖B u‖ ≤
        C*(curveAlgorithmicConductor E:ℝ)^18*(1+|u.im|)^k := by
  obtain ⟨M,hM,k,hm⟩ := F.adjointResidueMultiplier_left_bound
  let Z := 1 + ‖riemannZeta ((7/4 : ℝ):ℂ)‖^3 + ‖riemannZeta (5:ℂ)‖^3
  let K := 36*(M+1)*Z
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  let d := k+2
  refine ⟨K*27^d,by positivity,d,fun E => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  have hN₁ : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hN : 0 < N := zero_lt_one.trans_le hN₁
  let L := F.incompleteAdjoint E
  let R : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
  have hright (z : ℂ) (hz : z.re = 7/4 ∨ z.re = 5) : ‖L z‖ ≤ Z := by
    have hr : 1 < z.re := by rcases hz with h | h <;> rw [h] <;> norm_num
    have H := adjoint_norm_le_of_eulerProduct _ R.degree_le R.root_norm hr (F.incompleteAdjoint_hasProd E hr)
    apply H.trans
    rcases hz with h | h <;> rw [h] <;> dsimp only [Z] <;> push_cast <;>
      linarith [norm_nonneg (riemannZeta (5:ℂ)),pow_nonneg (norm_nonneg (riemannZeta (5:ℂ))) 3,
        pow_nonneg (norm_nonneg (riemannZeta (7/4:ℂ))) 3]
  obtain ⟨A,hA,he,hfe,Agrowth⟩ := F.exists_cleared_incomplete_axis E
  have hA₁ : A 1 = 0 := by simpa using he 1 (by norm_num)
  let B := dslope A 1
  have hB : Differentiable ℂ B := fun z => ((hA.analyticAt z).dslope 1).differentiableAt
  have hBne (z : ℂ) (hz : z ≠ 1) : B z = A z / (z-1) := by
    simp [B,dslope_of_ne A hz,slope_def_field,hA₁]
  have hBL : EqOn B (fun z => z*L z) {z : ℂ | 0 < z.re} := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := (2:ℂ)) (fun z _ => hB.analyticAt z)
      (fun z hz => analyticAt_id.mul (F.incompleteAdjoint_analytic E z hz)) (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
      (show (2:ℂ) ∈ {z : ℂ | 0 < z.re} by norm_num)
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) continuous_re).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with z hz
    have hn : z ≠ 1 := fun h => by norm_num [h] at hz
    rw [hBne z hn,he z (zero_lt_one.trans hz)]
    change z*(z-1)*L z/(z-1) = _
    field_simp [sub_ne_zero.mpr hn]
    rfl
  have hleft (z : ℂ) (hz : z.re = -(3/4)) :
      ‖B z‖ ≤ (K*N^18)*(1+|z.im|)^d := by
    have hr : (1-z).re = 7/4 := by rw [sub_re,one_re,hz]; norm_num
    have hden : 1 ≤ ‖z-1‖ := (show 1 ≤ |(z-1).re| by rw [sub_re,one_re,hz]; norm_num).trans (abs_re_le_norm _)
    have hn : z ≠ 1 := fun h => by norm_num [h] at hz
    let T := 1+|z.im|
    have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
    have h₁ : ‖1-z‖ ≤ 6*T := by
      have h := norm_le_abs_re_add_abs_im (1-z)
      rw [hr,sub_im,one_im,zero_sub,abs_neg] at h
      norm_num at h
      dsimp only [T]; linarith [abs_nonneg z.im]
    have h₂ : ‖1-z-1‖ ≤ 6*T := by
      rw [show 1-z-1 = -z by ring,norm_neg]
      have h := norm_le_abs_re_add_abs_im z
      rw [hz] at h
      norm_num at h
      dsimp only [T]; linarith [abs_nonneg z.im]
    rw [hBne z hn,norm_div]
    apply (div_le_self (norm_nonneg _) hden).trans
    rw [hfe z (by linarith),he (1-z) (by rw [hr]; norm_num),norm_mul,norm_mul,norm_mul]
    have h := mul_le_mul (hm E z hz) (mul_le_mul (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity))
      (hright _ (Or.inl hr)) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    apply h.trans
    change (M*N^18*T^k)*((6*T*(6*T))*Z) ≤ (K*N^18)*T^d
    dsimp only [K,d]
    rw [pow_add]
    have hp : 0 ≤ Z*N^18*T^k*T^2 := by positivity
    nlinarith only [hp]
  have hright₅ (z : ℂ) (hz : z.re = 5) : ‖B z‖ ≤ (K*N^18)*(1+|z.im|)^d := by
    rw [hBL (show 0 < z.re by linarith),norm_mul]
    have hnorm := norm_le_abs_re_add_abs_im z
    rw [hz] at hnorm
    have ha : ‖z‖ ≤ 6*(1+|z.im|) := by norm_num at hnorm; linarith [abs_nonneg z.im]
    have hconst : 6*Z ≤ K*N^18 := by
      have h : 6*Z ≤ K := by dsimp only [K]; nlinarith [mul_nonneg hM.le hZ.le]
      exact h.trans (le_mul_of_one_le_right hK.le (one_le_pow₀ hN₁))
    have ht : 1+|z.im| ≤ (1+|z.im|)^d := by
      simpa only [pow_one] using pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg z.im) : 1 ≤ 1+|z.im|)
        (show 1 ≤ d by dsimp only [d]; omega)
    exact (mul_le_mul ha (hright z (Or.inr hz)) (norm_nonneg _) (by positivity)).trans
      ((by ring : 6*(1+|z.im|)*Z = 6*Z*(1+|z.im|)).le.trans (mul_le_mul hconst ht (by positivity) (by positivity)))
  obtain ⟨C,T,hC,hT,hgr⟩ := Agrowth
  have hg : ∀ z : ℂ, z.re ∈ Icc (-(3/4:ℝ)) 5 → 1 ≤ |z.im| → ‖B z‖ ≤ C*Real.exp (T*|z.im|) := by
    intro z hz ht
    rw [hBne z (fun h => by norm_num [h] at ht),norm_div]
    exact (div_le_self (norm_nonneg _) (ht.trans (by simpa using abs_im_le_norm (z-1)))).trans (hgr z hz)
  refine ⟨B,hB,fun s hs => hBL hs,fun u hu => ?_⟩
  have hstrip := entire_strip_polynomial_bound hB (a := -(3/4)) (b := 5) (B := K*N^18) (by norm_num)
    (by positivity) d hleft hright₅ ⟨C,T,hC,hT,hg⟩ u hu
  rw [show (4:ℝ)*(|-(3/4:ℝ)|+|5|+1) = 27 by norm_num] at hstrip
  exact hstrip.trans_eq (by ring)

/-- A uniform bound on the entire strip used to shift the Watkins integral.
The conductor is the elliptic curve conductor and the family includes CM curves. -/
theorem incompleteAdjoint_strip_bound (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (E : RationalCurve) (u : ℂ),
      u.re ∈ Icc (1/2:ℝ) 5 → ‖F.incompleteAdjoint E u‖ ≤
        C*(curveAlgorithmicConductor E:ℝ)^18*(1+|u.im|)^k := by
  obtain ⟨C,hC,k,h⟩ := F.exists_mul_incompleteAdjoint_strip
  refine ⟨2*C,by positivity,k,fun E u hu => ?_⟩
  obtain ⟨B,_,he,hB⟩ := h E
  have hstrip := hB u ⟨by linarith [hu.1],hu.2⟩
  rw [he u (by linarith [hu.1]),norm_mul] at hstrip
  have hn := hu.1.trans (re_le_norm u)
  apply le_trans _ (mul_le_mul_of_nonneg_left hstrip (by norm_num : (0:ℝ) ≤ 2)) |>.trans_eq ?_
  · nlinarith [mul_le_mul_of_nonneg_right hn (norm_nonneg (F.incompleteAdjoint E u))]
  · ring

end TateLevelFrickeForms
end
end AbcLFunctions
