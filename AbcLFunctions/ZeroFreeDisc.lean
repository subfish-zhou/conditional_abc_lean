import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

namespace AbcLFunctions
open Complex Metric Set Filter Complex.HadamardThreeLines
open scoped Topology
noncomputable section

/-- A nonvanishing holomorphic function on a disk has a holomorphic logarithm
after division by its central value. This choice sets the logarithm to zero at the center. -/
theorem normalized_log_on_ball {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hn : ∀ z ∈ ball 0 R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 R) ∧ g 0 = 0 ∧
      ∀ z ∈ ball 0 R, exp (g z) = f z / f 0 := by
  let U : Set ℂ := ball 0 R
  have hz : (0:ℂ) ∈ U := mem_ball_self hR
  let : ContractibleSpace U := (convex_ball (0:ℂ) R).contractibleSpace ⟨0,hz⟩
  have hU : IsSimplyConnected U := inferInstanceAs (SimplyConnectedSpace U)
  obtain ⟨v,hc,he⟩ := exists_continuousOn_eqOn_exp_comp hU isOpen_ball hf.continuousOn
    (fun ⟨z,hz,he⟩ => hn z hz he)
  have hd : DifferentiableOn ℂ v U := by
    intro z hz
    have hb : U ∈ 𝓝 z := isOpen_ball.mem_nhds hz
    exact (HasDerivAt.of_comp_left (hc.continuousAt hb) (hasDerivAt_exp (v z))
      ((hf.differentiableAt hb).hasDerivAt) (exp_ne_zero _) (he.eventuallyEq_of_mem hb)).differentiableAt.differentiableWithinAt
  refine ⟨fun z => v z-v 0,hd.sub (differentiableOn_const _),sub_self _,fun z hz' => ?_⟩
  rw [exp_sub,show exp (v z) = f z from he hz',show exp (v 0) = f 0 from he hz]

/-- Interpolation on concentric circles, with logarithmic radii l, t, u. -/
theorem norm_le_three_circles {f : ℂ → ℂ} {l t u A B : ℝ} (hu : l < u)
    (hlt : l ≤ t) (htu : t ≤ u)
    (hf : DifferentiableOn ℂ f (closedBall 0 (Real.exp u)))
    (ha : ∀ z : ℂ, ‖z‖ = Real.exp l → ‖f z‖ ≤ A)
    (hb : ∀ z : ℂ, ‖z‖ = Real.exp u → ‖f z‖ ≤ B)
    (z : ℂ) (hz : ‖z‖ = Real.exp t) :
    ‖f z‖ ≤ A^(1-(t-l)/(u-l)) * B^((t-l)/(u-l)) := by
  let S := verticalClosedStrip l u
  have hmaps : MapsTo exp S (closedBall 0 (Real.exp u)) := fun w hw =>
    mem_closedBall_zero_iff.mpr ((norm_exp w).le.trans (Real.exp_le_exp.mpr hw.2))
  have hop : verticalStrip l u ⊆ S := fun _ hw => ⟨hw.1.le,hw.2.le⟩
  have hcl : closure (verticalStrip l u) ⊆ S :=
    closure_minimal hop (isClosed_Icc.preimage continuous_re)
  have hcomp := hf.comp differentiable_exp.differentiableOn hmaps
  have hd : DiffContOnCl ℂ (f ∘ exp) (verticalStrip l u) :=
    ⟨hcomp.mono hop,hcomp.continuousOn.mono hcl⟩
  have hc := (isCompact_closedBall (0:ℂ) (Real.exp u)).image_of_continuousOn hf.continuousOn.norm
  have hbounded : BddAbove ((norm ∘ (f ∘ exp)) '' S) :=
    hc.bddAbove.mono (by rintro _ ⟨w,hw,rfl⟩; exact ⟨exp w,hmaps hw,rfl⟩)
  have hne : z ≠ 0 := norm_ne_zero_iff.mp (hz.trans_ne (Real.exp_pos t).ne')
  have hr : (log z).re = t := by rw [log_re,hz,Real.log_exp]
  have h := norm_le_interp_of_mem_verticalClosedStrip' hu (z := log z)
    (show log z ∈ S from ⟨hr ▸ hlt,hr ▸ htu⟩) hd hbounded
    (fun w hw => ha (exp w) (by rw [norm_exp,show w.re=l from hw]))
    (fun w hw => hb (exp w) (by rw [norm_exp,show w.re=u from hw]))
  simpa only [Function.comp_apply,exp_log hne,hr] using h

/-- On each smaller disk Borel--Carathéodory bounds the normalized logarithm
by the logarithm of the uniform bound for the original function. -/
private theorem log_bound_on_smaller_circle {g : ℂ → ℂ} {r R M : ℝ}
    (hr : 0 < r) (hR : r < R) (hM : 0 < M)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hz : g 0 = 0)
    (hb : ∀ z ∈ ball 0 R, (g z).re ≤ M) {z : ℂ} (h : ‖z‖ = r) :
    ‖g z‖ ≤ (2*r/(R-r))*M := by
  have hh := borelCaratheodory_zero hM hg hb (hr.trans hR)
    (mem_ball_zero_iff.mpr (h.trans_lt hR)) hz
  rw [h] at hh
  exact hh.trans_eq (by ring)

/-- A polynomial bound for the original function and a constant bound near
the origin give a strictly sublinear bound in the logarithm of its size
on any fixed intermediate circle in the zero-free disk. Logarithmic radii
are used so the interpolation weight is independent of the function. -/
theorem zeroFree_inner_circle {l t : ℝ} (hl : l < t) (ht : t < 0) {A : ℝ} (hA : 0 < A) :
    ∃ K p : ℝ, 0 < K ∧ 0 < p ∧ p < 1 ∧
      ∀ (Y : ℝ), 0 < Y → ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → f 0 = 1 →
        (∀ z ∈ ball 0 1, f z ≠ 0) →
        (∀ z ∈ ball 0 1, ‖f z‖ ≤ Real.exp Y) →
        (∀ z ∈ ball 0 (Real.exp l), ‖f z‖ ≤ Real.exp A) →
        ∀ z, ‖z‖ = Real.exp t → ‖f z‖ ≤ Real.exp (K*Y^p) := by
  let u := t/2
  let v := l-1
  have hv : v < l := by dsimp [v]; linarith
  have hu : t < u := by dsimp [u]; linarith
  have hu' : u < 0 := by dsimp [u]; linarith
  let p := (t-v)/(u-v)
  have hden : 0 < u-v := by linarith
  have hp : 0 < p := div_pos (by linarith) hden
  have hp' : p < 1 := (div_lt_one₀ hden).mpr (by linarith)
  let a := (2*Real.exp v/(Real.exp l-Real.exp v))*A
  let b := 2*Real.exp u/(1-Real.exp u)
  have ha : 0 < a := mul_pos (div_pos (by positivity) (sub_pos.mpr (Real.exp_lt_exp.mpr hv))) hA
  have hu₁ : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hu'
  have hb : 0 < b := div_pos (by positivity) (sub_pos.mpr hu₁)
  refine ⟨a^(1-p)*b^p,p,by positivity,hp,hp',fun Y hY f hf h₀ hn hlarge hsmall z hz => ?_⟩
  obtain ⟨g,hg,hg₀,he⟩ := normalized_log_on_ball zero_lt_one hf hn
  have eqf (w : ℂ) (hw : w ∈ ball 0 1) : exp (g w) = f w := by simpa [h₀] using he w hw
  have hsub : ball (0:ℂ) (Real.exp l) ⊆ ball 0 1 :=
    ball_subset_ball ((Real.exp_lt_one_iff.mpr (hl.trans ht)).le)
  have hlog (w : ℂ) (hw : w ∈ ball 0 1) : Real.exp (g w).re = ‖f w‖ := by rw [← norm_exp,eqf w hw]
  have hinner (w : ℂ) (hw : ‖w‖ = Real.exp v) : ‖g w‖ ≤ a :=
    log_bound_on_smaller_circle (Real.exp_pos _) (Real.exp_lt_exp.mpr hv) hA (hg.mono hsub) hg₀
      (fun w hw => Real.exp_le_exp.mp ((hlog w (hsub hw)).trans_le (hsmall w hw))) hw
  have houter (w : ℂ) (hw : ‖w‖ = Real.exp u) : ‖g w‖ ≤ b*Y :=
    log_bound_on_smaller_circle (Real.exp_pos _) hu₁ hY hg hg₀
      (fun w hw => Real.exp_le_exp.mp ((hlog w hw).trans_le (hlarge w hw))) hw
  have hinter := norm_le_three_circles ((hv.trans hl).trans hu) (hv.trans hl).le hu.le
    (hg.mono (closedBall_subset_ball hu₁)) hinner houter z hz
  have hz' : z ∈ ball 0 1 := mem_ball_zero_iff.mpr (hz.trans_lt (Real.exp_lt_one_iff.mpr ht))
  rw [← hlog z hz']
  apply Real.exp_le_exp.mpr
  change ‖g z‖ ≤ a^(1-p)*(b*Y)^p at hinter
  rw [Real.mul_rpow hb.le hY.le] at hinter
  exact (re_le_norm _).trans (hinter.trans_eq (by ring))

private theorem sublinear_power_le_affine {p K η : ℝ} (hp : 0 < p) (hp' : p < 1)
    (hK : 0 < K) (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : ℝ, 0 < x → K*x^p ≤ D+η*x := by
  let Z := max 1 ((K/η)^(1/(1-p)))
  have hZ : 0 < Z := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨K*Z^p,by positivity,fun x hx => ?_⟩
  by_cases hz : x ≤ Z
  · exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hz hp.le) hK.le).trans
      (le_add_of_nonneg_right (by positivity))
  have hq : 0 < 1-p := sub_pos.mpr hp'
  have hlow := Real.rpow_le_rpow (by positivity : 0 ≤ (K/η)^(1/(1-p)))
    ((le_max_right ..).trans (le_of_not_ge hz)) hq.le
  rw [← Real.rpow_mul (by positivity),one_div_mul_cancel hq.ne',Real.rpow_one] at hlow
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ hη).mp hlow) (Real.rpow_nonneg hx.le p)
  have he : (x^(1-p)*η)*x^p = η*x := by
    calc
      _ = η*(x^(1-p)*x^p) := by ring
      _ = η*x := by rw [← Real.rpow_add hx,sub_add_cancel,Real.rpow_one]
  exact (h.trans_eq he).trans (le_add_of_nonneg_left (by positivity))

/-- Uniform subpower growth on the boundary of a zero-free disk. The functions
are normalized at the origin, bounded on one fixed small disk, and have at most
polynomial size on one fixed larger disk that contains the boundary. -/
theorem subpower_on_zeroFree_boundary {l b A : ℝ} (hl : l < 0) (hb : 0 < b) (hA : 0 < A)
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Y : ℝ), 0 < Y → ∀ f : ℂ → ℂ,
      DifferentiableOn ℂ f (closedBall 0 (Real.exp b)) → f 0 = 1 →
      (∀ z ∈ ball 0 1, f z ≠ 0) →
      (∀ z ∈ closedBall 0 (Real.exp b), ‖f z‖ ≤ Real.exp Y) →
      (∀ z ∈ ball 0 (Real.exp l), ‖f z‖ ≤ Real.exp A) →
      ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ Real.exp (D+η*Y) := by
  let d := min (-l/2) (b*η/2)
  have hd : 0 < d := lt_min (by linarith) (by positivity)
  have hdl : l < -d := by have := min_le_left (-l/2) (b*η/2); dsimp [d]; linarith
  obtain ⟨K,p,hK,hp,hp',hinner⟩ := zeroFree_inner_circle hdl (neg_lt_zero.mpr hd) hA
  obtain ⟨D,hD,hsmallPower⟩ := sublinear_power_le_affine hp hp' hK (half_pos hη)
  refine ⟨D,hD,fun Y hY f hf h₀ hn hlarge hsmall z hz => ?_⟩
  have hsub : ball (0:ℂ) 1 ⊆ closedBall 0 (Real.exp b) :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (Real.one_le_exp hb.le))
  let q := (0-(-d))/(b-(-d))
  have hq : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq' : q ≤ 1 := (div_le_one₀ (by linarith : 0 < b-(-d))).mpr (by linarith)
  have hqη : q ≤ η/2 := by
    apply (div_le_iff₀ (by linarith : 0 < b-(-d))).mpr
    have hmin := min_le_right (-l/2) (b*η/2)
    dsimp only [d] at *
    nlinarith [mul_nonneg hd.le hη.le]
  have hσ := hinner Y hY f (hf.mono hsub) h₀ hn (fun w hw => hlarge w (hsub hw)) hsmall
  have hθ := norm_le_three_circles (show -d < b by linarith) (show -d ≤ 0 by linarith)
    hb.le hf hσ (fun w hw => hlarge w (mem_closedBall_zero_iff.mpr hw.le)) z
    (by simpa only [Real.exp_zero] using hz)
  change ‖f z‖ ≤ (Real.exp (K*Y^p))^(1-q)*(Real.exp Y)^q at hθ
  rw [← Real.exp_mul,← Real.exp_mul,← Real.exp_add] at hθ
  apply hθ.trans (Real.exp_le_exp.mpr _)
  have h₁ := mul_le_mul_of_nonneg_right (hsmallPower Y hY) (sub_nonneg.mpr hq')
  have h₂ := mul_le_mul_of_nonneg_left hqη hY.le
  nlinarith [mul_nonneg hD hq,mul_nonneg (mul_nonneg (half_pos hη).le hY.le) hq]

/-- Family version at the arithmetic central point 1. A common polynomial bound
on one disk crossing that point and a fixed right-hand normalization suffice
to turn zero-freeness to its right into conductor subpower growth. -/
theorem central_subpower_of_zeroFree {ι : Type*} {N : ι → ℝ} {L : ι → ℂ → ℂ}
    {c R r C k : ℝ} (hc : 1 < c) (hR : c-1 < R) (hr : 0 < r) (hr' : r < c-1)
    (hN : ∀ i, 1 ≤ N i) (hC : 1 ≤ C) (hk : 0 ≤ k)
    (hd : ∀ i, Differentiable ℂ (L i))
    (hz : ∀ i s, 1 < s.re → L i s ≠ 0)
    (hg : ∀ i s, ‖s-(c:ℂ)‖ ≤ R → ‖L i s‖ ≤ C*(N i)^k)
    (hs : ∀ i s, ‖s-(c:ℂ)‖ ≤ r → ‖L i s-1‖ ≤ 1/2) :
    ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 < B ∧ ∀ i, ‖L i 1‖ ≤ B*(N i)^ε := by
  let v := c-1
  have hv : 0 < v := sub_pos.mpr hc
  let l := Real.log (r/v)
  let b := Real.log (R/v)
  have hl : l < 0 := Real.log_neg (div_pos hr hv) ((div_lt_one₀ hv).mpr hr')
  have hb : 0 < b := Real.log_pos ((one_lt_div hv).mpr hR)
  have hel : Real.exp l = r/v := Real.exp_log (div_pos hr hv)
  have heb : Real.exp b = R/v := Real.exp_log (div_pos (hv.trans hR) hv)
  intro ε hε
  let η := ε/(1+k)
  have hη : 0 < η := div_pos hε (by linarith)
  have hηk : η*k ≤ ε := by
    calc
      _ ≤ η*(1+k) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = ε := div_mul_cancel₀ _ (by linarith)
  obtain ⟨D,_,H⟩ := subpower_on_zeroFree_boundary hl hb (Real.log_pos (by norm_num : (1:ℝ)<4)) hη
  let A := 1+Real.log (2*C)
  have hCpos : 0 < C := by linarith
  have hA : 0 < A := by dsimp [A]; linarith [Real.log_nonneg (by linarith : 1 ≤ 2*C)]
  refine ⟨2*Real.exp (D+η*A),by positivity,fun i => ?_⟩
  have hn := hN i
  have hn' := zero_lt_one.trans_le hn
  let Y := A+k*Real.log (N i)
  have hY : 0 < Y := add_pos_of_pos_of_nonneg hA (mul_nonneg hk (Real.log_nonneg hn))
  let f := fun z : ℂ => L i ((c:ℂ)+(v:ℂ)*z) / L i (c:ℂ)
  have hcenter := hs i (c:ℂ) (by simpa only [sub_self,norm_zero] using hr.le)
  have hlower : 1/2 ≤ ‖L i (c:ℂ)‖ := by
    have h := norm_sub_norm_le (1:ℂ) (L i (c:ℂ))
    rw [norm_one,norm_sub_rev] at h
    linarith
  have hupper {s : ℂ} (h : ‖s-(c:ℂ)‖ ≤ r) : ‖L i s‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add (L i s) (1:ℂ)
    rw [norm_one] at ht
    linarith [hs i s h]
  have hnon := hz i c (by simpa using hc)
  have hdiff : Differentiable ℂ f := by dsimp [f]; fun_prop (disch := exact hd i)
  have hdist (z : ℂ) : ‖(c:ℂ)+(v:ℂ)*z-c‖ = v*‖z‖ := by
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.le]
  have hz' (z : ℂ) (h : z ∈ ball 0 1) : f z ≠ 0 := by
    apply div_ne_zero _ hnon
    apply hz
    have hlt := (abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp h)
    have hlow := (abs_lt.mp hlt).1
    simp only [add_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]
    have hv' : v=c-1 := rfl
    nlinarith [mul_pos hv (show 0 < z.re+1 by linarith)]
  have bound (z : ℂ) (h : z ∈ closedBall 0 (Real.exp b)) : ‖f z‖ ≤ Real.exp Y := by
    have hdist' := mem_closedBall_zero_iff.mp h
    rw [heb,le_div_iff₀ hv] at hdist'
    have hnum := hg i ((c:ℂ)+(v:ℂ)*z) (by rw [hdist,mul_comm]; exact hdist')
    change ‖L i _ / L i _‖ ≤ _
    rw [norm_div]
    apply (div_le_iff₀ (by linarith : 0 < ‖L i (c:ℂ)‖)).mpr
    have heY : 2*C*(N i)^k ≤ Real.exp Y := by
      rw [show Y=1+(Real.log (2*C)+Real.log (N i)*k) by dsimp [Y,A]; ring,
        Real.exp_add,Real.exp_add,Real.exp_log (by positivity),← Real.rpow_def_of_pos hn']
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp zero_le_one)
    nlinarith [mul_nonneg (Real.exp_pos Y).le (sub_nonneg.mpr hlower)]
  have small (z : ℂ) (h : z ∈ ball 0 (Real.exp l)) : ‖f z‖ ≤ Real.exp (Real.log 4) := by
    have ht := (mem_ball_zero_iff.mp h).le
    rw [hel,le_div_iff₀ hv] at ht
    have hn₂ := hupper (by rw [hdist,mul_comm]; exact ht)
    change ‖L i _ / L i _‖ ≤ _
    rw [Real.exp_log (by norm_num),norm_div,div_le_iff₀ (by linarith : 0 < ‖L i (c:ℂ)‖)]
    linarith
  have he := H Y hY f hdiff.differentiableOn (by simp [f,hnon]) hz' bound small (-1) (by simp)
  have harg : (c:ℂ)+(v:ℂ)*(-1)=1 := by dsimp [v]; push_cast; ring
  change ‖L i ((c:ℂ)+(v:ℂ)*(-1))/L i (c:ℂ)‖ ≤ _ at he
  rw [harg,norm_div,div_le_iff₀ (by linarith : 0 < ‖L i (c:ℂ)‖)] at he
  have h2 := hupper (s := c) (by simpa only [sub_self,norm_zero] using hr.le)
  calc
    _ ≤ Real.exp (D+η*Y)*2 := he.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
    _ = (2*Real.exp (D+η*A))*(N i)^(η*k) := by
      rw [show D+η*Y = (D+η*A)+Real.log (N i)*(η*k) by dsimp [Y]; ring,
        Real.exp_add,← Real.rpow_def_of_pos hn']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn hηk) (by positivity)

end
end AbcLFunctions

