import AbcLFunctions.IncompleteAdjointConvexity
import AbcLFunctions.AdjointRightExplicit
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.Liouville

/-! Conductor-uniform bounds on a shrinking disc about one, before any zero exclusion. -/

namespace AbcLFunctions.TateLevelFrickeForms
open Complex Set Metric Complex.HadamardThreeLines
noncomputable section

/-- On the disc of radius 1/(4+log N) about one, the incomplete adjoint is
bounded by the cube of the logarithmic scale. This includes CM curves. -/
theorem incompleteAdjoint_one_disc (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (z : ℂ),
      let T := 4 + Real.log (curveAlgorithmicConductor E)
      ‖z-1‖ ≤ T⁻¹ → ‖F.incompleteAdjoint E z‖ ≤ C*T^3 := by
  obtain ⟨A,hA,k,hL⟩ := F.incompleteAdjoint_strip_bound
  let K : ℝ := 8 + A*2^k
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K*Real.exp 72*3^k,by positivity,fun E z hz => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  let T := 4+Real.log N
  let r := T⁻¹
  let u := 1+r
  let L := F.incompleteAdjoint E
  let g := fun w : ℂ => L w / (w+1)^k
  have hN : 1 ≤ N := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hlog := Real.log_nonneg hN
  have hT : 4 ≤ T := by dsimp [T]; linarith
  have hT₀ : 0 < T := by linarith
  have hr : 0 < r := inv_pos.mpr hT₀
  have hr₄ : r ≤ 1/4 := by simpa only [r,one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4) hT
  have hu : 1/2 < u := by dsimp [u]; linarith
  have hu' : u ≤ 5 := by dsimp [u]; linarith
  have hden (w : ℂ) (hw : 1/2 ≤ w.re) : 1 ≤ ‖w+1‖ :=
    (show 1 ≤ (w+1).re by simp; linarith).trans (re_le_norm _)
  have denpos (w : ℂ) (hw : 1/2 ≤ w.re) : 0 < ‖w+1‖^k :=
    pow_pos (zero_lt_one.trans_le (hden w hw)) _
  have hnorm (w : ℂ) : ‖g w‖ = ‖L w‖ / ‖w+1‖^k := by simp [g]
  have hbound (w : ℂ) (hw : w.re ∈ Icc (1/2:ℝ) u) :
      ‖g w‖ ≤ A*2^k*N^18 := by
    have hi : |w.im| ≤ ‖w+1‖ := by simpa using abs_im_le_norm (w+1)
    rw [hnorm,div_le_iff₀ (denpos w hw.1)]
    calc
      _ ≤ A*N^18*(1+|w.im|)^k := hL E w ⟨hw.1,hw.2.trans hu'⟩
      _ ≤ A*N^18*(2*‖w+1‖)^k := by gcongr; linarith [hden w hw.1]
      _ = _ := by rw [mul_pow]; ring
  have hg (w : ℂ) (hw : w.re ∈ Icc (1/2:ℝ) u) : DifferentiableAt ℂ g w :=
    (F.incompleteAdjoint_analytic E w (show 0 < w.re by linarith [hw.1])).differentiableAt.div
      ((differentiableAt_id.add_const _).pow k) (pow_ne_zero _ (norm_pos_iff.mp
        (zero_lt_one.trans_le (hden w hw.1))))
  have hd : DiffContOnCl ℂ g (verticalStrip (1/2) u) := by
    refine ⟨fun w hw => (hg w ⟨hw.1.le,hw.2.le⟩).differentiableWithinAt,fun w hw => ?_⟩
    rw [verticalStrip,Complex.closure_preimage_re,closure_Ioo hu.ne] at hw
    exact (hg w hw).continuousAt.continuousWithinAt
  have hglob : BddAbove ((norm ∘ g) '' verticalClosedStrip (1/2) u) := by
    refine ⟨A*2^k*N^18,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    exact hbound w hw
  let B := K*T^3
  have hB : 0 < B := by dsimp [B]; positivity
  have hTK : K ≤ B := le_mul_of_one_le_right hK.le (one_le_pow₀ (by linarith : 1 ≤ T))
  have leftB (w : ℂ) (hw : w.re = 1/2) : ‖g w‖ ≤ B*N^18 :=
    (hbound w ⟨hw.ge,hw.le.trans hu.le⟩).trans (mul_le_mul_of_nonneg_right
      ((show A*2^k ≤ K by dsimp [K]; linarith).trans hTK) (by positivity))
  have rightB (w : ℂ) (hw : w.re = u) : ‖g w‖ ≤ B := by
    let R : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
    have hw₁ : 1 < w.re := by rw [hw]; dsimp [u]; linarith
    rw [hnorm]
    apply (div_le_self (norm_nonneg _) (one_le_pow₀ (hden w (by linarith)))).trans
    apply (adjoint_norm_le_of_eulerProduct _ R.degree_le R.root_norm hw₁ (F.incompleteAdjoint_hasProd E hw₁)).trans
    rw [hw]
    have H := norm_real_zeta_add_one_le hr
    change ‖riemannZeta (u:ℂ)‖ ≤ 1+r⁻¹ at H
    have hrinv : r⁻¹ = T := inv_inv _
    rw [hrinv] at H
    calc
      _ ≤ (2*T)^3 := pow_le_pow_left₀ (norm_nonneg _) (H.trans (by linarith)) _
      _ = 8*T^3 := by ring
      _ ≤ B := mul_le_mul_of_nonneg_right (show 8 ≤ K from le_add_of_nonneg_right (by positivity)) (by positivity)
  change ‖z-1‖ ≤ r at hz
  have hzre := abs_le.mp ((abs_re_le_norm (z-1)).trans hz)
  simp only [sub_re,one_re] at hzre
  have hzr : z.re ∈ Icc (1/2:ℝ) u := ⟨by linarith [hzre.1],by dsimp [u]; linarith [hzre.2]⟩
  let x := (z.re-1/2)/(u-1/2)
  have hweight : 1-x ≤ 4*r := by
    have hid : 1-x = (u-z.re)/(u-1/2) := by
      rw [show u-z.re = (u-1/2)-(z.re-1/2) by ring,sub_div,div_self (sub_ne_zero.mpr hu.ne')]
    rw [hid,div_le_iff₀ (sub_pos.mpr hu)]
    dsimp only [u]; nlinarith [hzre.1,sq_nonneg r]
  have hNpow : N^(18*(1-x)) ≤ Real.exp 72 := by
    rw [Real.rpow_def_of_pos hN₀]
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hweight hlog
    have h₂ : Real.log N*r ≤ 1 := by
      rw [show Real.log N*r = Real.log N/T from (div_eq_mul_inv _ _).symm,div_le_one hT₀]
      dsimp [T]; linarith
    linarith
  have hi := norm_le_interp_of_mem_verticalClosedStrip' (f := g) (l := 1/2) (u := u) (z := z)
    hu hzr hd hglob leftB rightB
  change ‖g z‖ ≤ (B*N^18)^(1-x)*B^x at hi
  rw [Real.mul_rpow hB.le (by positivity),← Real.rpow_natCast_mul hN₀.le] at hi
  have he : B^(1-x)*B^x = B := by rw [← Real.rpow_add hB,sub_add_cancel,Real.rpow_one]
  have hg' : ‖g z‖ ≤ B*Real.exp 72 := hi.trans (by
    rw [mul_right_comm,he]
    exact mul_le_mul_of_nonneg_left hNpow hB.le)
  have hzden : ‖z+1‖ ≤ 3 := by
    have := norm_add_le (z-1) (2:ℂ)
    rw [show z-1+2=z+1 by ring] at this
    norm_num at this
    linarith
  rw [hnorm,div_le_iff₀ (denpos z hzr.1)] at hg'
  exact hg'.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hzden k)
    (mul_nonneg hB.le (Real.exp_pos _).le)).trans_eq (by dsimp only [B,T,N]; ring))

/-- A Cauchy estimate for the variation between one and a nearby point.
The same constant works on every elliptic curve. -/
theorem incompleteAdjoint_one_variation (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (z : ℂ),
      let T := 4 + Real.log (curveAlgorithmicConductor E)
      ‖z-1‖ ≤ (2*T)⁻¹ → ‖F.incompleteAdjoint E z - F.incompleteAdjoint E 1‖ ≤ C*T^4*‖z-1‖ := by
  obtain ⟨A,hA,hdisc⟩ := F.incompleteAdjoint_one_disc
  refine ⟨2*A,by positivity,fun E z hz => ?_⟩
  let T := 4+Real.log (curveAlgorithmicConductor E)
  let r := (2*T)⁻¹
  have hN : (1:ℝ) ≤ curveAlgorithmicConductor E :=
    Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E))
  have hT : 4 ≤ T := by dsimp [T]; linarith [Real.log_nonneg hN]
  have hT₀ : 0 < T := by linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hsum : r+r=T⁻¹ := by dsimp [r]; field_simp; ring
  have ht : T⁻¹ ≤ 1/4 := by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<4) hT
  have analytic (w : ℂ) (hw : dist w 1 ≤ T⁻¹) : DifferentiableAt ℂ (F.incompleteAdjoint E) w := by
    rw [dist_eq_norm] at hw
    have h := (abs_le.mp ((abs_re_le_norm (w-1)).trans hw)).1
    rw [sub_re,one_re] at h
    exact (F.incompleteAdjoint_analytic E w (show 0 < w.re by linarith)).differentiableAt
  have H (w : ℂ) (hw : w ∈ closedBall (1:ℂ) r) : ‖deriv (F.incompleteAdjoint E) w‖ ≤ 2*A*T^4 := by
    have inside (v : ℂ) (hv : dist v w ≤ r) : dist v 1 ≤ T⁻¹ :=
      (dist_triangle v w 1).trans ((add_le_add hv hw).trans_eq hsum)
    have hd : DiffContOnCl ℂ (F.incompleteAdjoint E) (ball w r) := by
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball w hr.ne']
      exact fun v hv => (analytic v (inside v hv)).differentiableWithinAt
    apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hd (fun v hv =>
      hdisc E v (by simpa only [dist_eq_norm,T] using inside v (mem_sphere.mp hv).le))).trans_eq
    dsimp only [r]
    field_simp
    ring
  exact (convex_closedBall (1:ℂ) r).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => analytic w ((show dist w 1 ≤ r from hw).trans (by linarith [hsum])))
    H (mem_closedBall_self hr.le) (show z ∈ closedBall (1:ℂ) r by rwa [mem_closedBall,dist_eq_norm])

end
end AbcLFunctions.TateLevelFrickeForms
