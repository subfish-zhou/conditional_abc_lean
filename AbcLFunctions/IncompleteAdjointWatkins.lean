import AbcLFunctions.IncompleteAdjointConvexity
import AbcLFunctions.FreyResidueLower
import AbcLFunctions.WatkinsZeroFree

/-! Watkins's contour on the actual incomplete symmetric square.
The scale in the zero-free interval can be chosen independently of any
completed symmetric-power function or its conductor. -/

namespace AbcLFunctions
open Complex Set Filter
open scoped Topology
noncomputable section

namespace TateLevelFrickeForms

private theorem zeta_product_strip_bound (F : TateLevelFrickeForms) :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ (E : RationalCurve) (z : ℂ),
      z.re ∈ Icc (1/2:ℝ) 5 → 1/2 ≤ ‖z-1‖ →
      ‖riemannZeta z * F.incompleteAdjoint E z‖ ≤
        C*(curveAlgorithmicConductor E:ℝ)^18*(1+|z.im|)^k := by
  obtain ⟨A,hA,k,hL⟩ := F.incompleteAdjoint_strip_bound
  obtain ⟨Z,hZ,hζ⟩ := norm_riemannZeta₁_le_right_halfplane (δ := 1/2) (by norm_num)
  refine ⟨72*(Z+1)*A,by positivity,2+k,fun E z hz hd => ?_⟩
  have hn : z ≠ 1 := fun h => by norm_num [h] at hd
  have hnorm := norm_le_abs_re_add_abs_im z
  have hsize : 1+‖z‖ ≤ 6*(1+|z.im|) := by
    rw [abs_of_nonneg (by linarith [hz.1] : 0 ≤ z.re)] at hnorm
    linarith [hz.2,abs_nonneg z.im]
  have hinv : ‖z-1‖⁻¹ ≤ 2 := (inv_anti₀ (by norm_num : (0:ℝ)<1/2) hd).trans_eq (by norm_num)
  have hbound : ‖riemannZeta z‖ ≤ 2*((Z+1)*(6*(1+|z.im|))^2) := by
    rw [riemannZeta_eq_inv_sub_mul hn,norm_mul,norm_inv]
    apply mul_le_mul hinv _ (norm_nonneg _) (by norm_num)
    exact (hζ z hz.1).trans (mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hsize _)
      (by positivity) (by positivity))
  rw [norm_mul]
  exact (mul_le_mul hbound (hL E z hz) (norm_nonneg _) (by positivity)).trans_eq (by rw [pow_add]; ring)

/-- If the actual incomplete product has no real zero on the indicated interval,
its value at one is at least c/log Q. Q is any real scale above 142 and N². -/
theorem incompleteAdjoint_log_lower_of_no_real_zero (F : TateLevelFrickeForms) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : RationalCurve) {Q : ℝ}, 142 ≤ Q →
      (curveAlgorithmicConductor E:ℝ)^2 ≤ Q →
      (∀ x ∈ Ico (watkinsPoint Q) 1, F.incompleteAdjoint E (x:ℂ) ≠ 0) →
      c / Real.log Q ≤ (F.incompleteAdjoint E 1).re := by
  obtain ⟨C,hC,k,hstrip⟩ := F.zeta_product_strip_bound
  obtain ⟨c,hc,hlower⟩ := watkins_lower_of_polynomial_critical (k := k) hC.le (by norm_num : (0:ℝ) ≤ 9)
  refine ⟨c,hc,fun E Q hQ hN hzero => ?_⟩
  let N : ℝ := curveAlgorithmicConductor E
  let V := F.incompleteAdjoint E
  let L (z : ℂ) := riemannZeta z * V z
  let J (z : ℂ) := riemannZeta₁ z * V z
  let R : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [],fun _ _ _ => Or.inl rfl⟩
  let roots := actualAdjointRoots (I := F.bsdInvariants) E R.root
  let a := zetaSymmetricSquareCoefficient roots
  have hr (p : ℕ) (hp : p.Prime) (j : ℕ) :
      (PowerSeries.coeff j (zetaSymmetricSquareLocalSeries (roots p))).im = 0 := by
    rcases R.actual_cases p hp with h | ⟨y,hy,h⟩ | ⟨α,β,hab,hα,h⟩
    · rw [show roots p = [] from h,zetaSymmetricSquareLocalSeries_empty_coeff,one_im]
    · obtain ⟨v,_,hv⟩ := zetaSymmetricSquareLocalSeries_singleton_coeff y hy j
      rw [show roots p = _ from h,hv,ofReal_im]
    · rw [show roots p = _ from h,zetaSymmetricSquareLocalSeries_good_coeff α β hab hα,ofReal_im]
  have hseries (z : ℂ) (hz : 5 ≤ z.re) :
      L z = ∑' n : ℕ, (a (n+1):ℂ) * ((n+1:ℕ):ℂ)^(-z) :=
    zeta_mul_symmetricSquare_eq_series roots R.degree_le R.root_norm hr hz
      (F.incompleteAdjoint_hasProd E (by linarith))
  have hsum : Summable fun n : ℕ => |a (n+1)| * ((n+1:ℕ):ℝ)^(-(5:ℝ)) :=
    (summable_nat_add_iff 1).mpr (summable_zetaSymmetricSquareCoefficient roots R.degree_le R.root_norm le_rfl)
  have hJ : AnalyticOnNhd ℂ J {z : ℂ | 0 < z.re} :=
    fun z hz => (differentiable_riemannZeta₁.analyticAt z).mul (F.incompleteAdjoint_analytic E z hz)
  have hreg (z : ℂ) (hz : z ≠ 1) : J z = (z-1)*L z := by
    dsimp only [J,L]
    rw [riemannZeta_eq_inv_sub_mul hz]
    field_simp [sub_ne_zero.mpr hz]
  have hre (x : ℝ) (hx : 5 < x) : (J (x:ℂ)).im = 0 := by
    have he : L (x:ℂ) = ((∑' n : ℕ, a (n+1)*((n+1:ℕ):ℝ)^(-x)):ℝ) := by
      rw [hseries _ hx.le,Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      rw [ofReal_mul,Complex.ofReal_cpow (Nat.cast_nonneg _),ofReal_natCast,ofReal_neg]
    rw [hreg _ (by exact_mod_cast (show x ≠ 1 by linarith)),he,mul_im]
    simp
  have hIm : AnalyticOnNhd ℝ (fun x : ℝ => (J (x:ℂ)).im) (Ioi 0) :=
    fun x hx => (hJ (x:ℂ) hx).im_ofReal
  have hnear : (fun x : ℝ => (J (x:ℂ)).im) =ᶠ[𝓝 (6:ℝ)] (fun _ => (0:ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (5:ℝ) < 6)] with x hx
    exact hre x hx
  have hreal := hIm.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    isPreconnected_Ioi (show (6:ℝ) ∈ Ioi 0 by norm_num) hnear
  have hzero' (x : ℝ) (hx : x ∈ Ico (watkinsPoint Q) 1) : (L (x:ℂ)).re ≠ 0 := by
    have hpos : 0 < x := by linarith [(watkinsPoint_lower hQ).trans hx.1]
    have hi : (J (x:ℂ)).im = 0 := hreal hpos
    rw [hreg _ (by exact_mod_cast hx.2.ne),mul_im] at hi
    simp only [sub_re,ofReal_re,one_re,sub_im,ofReal_im,one_im,sub_zero,zero_mul,add_zero] at hi
    exact fun he => (mul_ne_zero (riemannZeta_ne_zero_on_watkins_interval hQ hx) (hzero x hx))
      (Complex.ext he ((mul_eq_zero.mp hi).resolve_left (sub_ne_zero.mpr hx.2.ne)))
  have hp : 0 < (V 1).re := incompleteAdjoint_one_pos F.paperDoubleDirichlet E (F.conductor_dvd_twice E)
    V (F.incompleteAdjoint_analytic E) (fun _ hz => F.incompleteAdjoint_hasProd E hz)
  have hJ₁ : J 1 = ((V 1).re:ℂ) := by
    simp only [J,riemannZeta₁_one,one_mul]
    exact Complex.ext rfl (F.incompleteAdjoint_real_at_one E)
  have hpoly : ∃ B : ℝ, 0 ≤ B ∧ ∃ m : ℕ, ∀ z : ℂ, z.re ∈ Icc (1/2:ℝ) 5 →
      1 ≤ |z.im| → ‖L z‖ ≤ B*|z.im|^m := by
    refine ⟨C*N^18*2^k,by dsimp only [N]; positivity,k,fun z hz ht => ?_⟩
    have hd : 1 ≤ ‖z-1‖ := ht.trans (by simpa using abs_im_le_norm (z-1))
    calc
      _ ≤ C*N^18*(1+|z.im|)^k := hstrip E z hz (by linarith)
      _ ≤ C*N^18*(2*|z.im|)^k := by gcongr; linarith
      _ = _ := by rw [mul_pow]; ring
  apply hlower (B := 5) hQ hp (by norm_num) a (zetaSymmetricSquareCoefficient_nonneg roots R.actual_cases)
    (zetaSymmetricSquareCoefficient_one roots) L J (fun z hz => hJ z (show 0 < z.re from lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hz.1)) hJ₁
    (fun z _ hz => hreg z hz) hsum (fun t => hseries ⟨5,t⟩ le_rfl) hpoly hzero'
  intro t
  let z : ℂ := ⟨1/2,t⟩
  have hd : 1/2 ≤ ‖z-1‖ := by
    have h := abs_re_le_norm (z-1)
    norm_num [z,sub_re] at h
    exact h
  have hpow : N^18 ≤ Q^(9:ℝ) := by
    rw [show (9:ℝ) = (9:ℕ) by norm_num,Real.rpow_natCast,show N^18=(N^2)^9 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) hN _
  apply (hstrip E z ⟨le_rfl,by norm_num [z]⟩ hd).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC.le) (by positivity)

/-- At the weaker subpower precision of (3.7), a small residue forces an actual
real zero at distance at most b N^(-ε) from one. The constants are uniform in E. -/
theorem residue_lower_or_nearby_real_zero (F : TateLevelFrickeForms) {ε b : ℝ}
    (hε : 0 < ε) (hb : 0 < b) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c*(curveAlgorithmicConductor E:ℝ)^(-(2*ε)) ≤ F.incompleteAdjointResidue E ∨
      ∃ x ∈ Ico (1-b*(curveAlgorithmicConductor E:ℝ)^(-ε)) 1, F.incompleteAdjoint E (x:ℂ) = 0 := by
  obtain ⟨a,ha,hlog⟩ := F.incompleteAdjoint_log_lower_of_no_real_zero
  obtain ⟨d,hd,hdel⟩ := primeFactorProduct_lower (b := 2) hε (by norm_num)
  let M := 142 + 2/ε + b⁻¹
  have hM : 0 < M := by dsimp only [M]; positivity
  refine ⟨(a/M)*(d*(2:ℝ)^(-ε)),by positivity,fun E => ?_⟩
  let N : ℕ := curveAlgorithmicConductor E
  have hn := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hn₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  have hN₁ : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  let X := M*(N:ℝ)^ε
  let Q := Real.exp X
  have hP : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hN₁ hε.le
  have hP₀ := zero_lt_one.trans_le hP
  have hX : M ≤ X := le_mul_of_one_le_right hM.le hP
  have hQ : 142 ≤ Q := by
    have h₁ := Real.add_one_le_exp X
    change 142 ≤ Real.exp X
    dsimp only [M] at hX
    linarith [div_pos (by norm_num : (0:ℝ)<2) hε,inv_pos.mpr hb]
  have hNQ : (N:ℝ)^2 ≤ Q := by
    rw [← Real.log_le_log_iff (sq_pos_of_pos hn₀) (Real.exp_pos X),Real.log_exp,Real.log_pow]
    have h := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hn₀.le hε) (by norm_num : (0:ℝ) ≤ 2)
    change (2:ℝ)*Real.log N ≤ M*(N:ℝ)^ε
    exact h.trans ((by ring : 2*((N:ℝ)^ε/ε)=(2/ε)*(N:ℝ)^ε).le.trans
      (mul_le_mul_of_nonneg_right (by dsimp only [M]; linarith [inv_pos.mpr hb]) hP₀.le))
  have hlen : 1/(25*X) ≤ b*(N:ℝ)^(-ε) := by
    rw [Real.rpow_neg hn₀.le,div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<25) (hM.trans_le hX))]
    calc
      1 = b*b⁻¹ := (mul_inv_cancel₀ hb.ne').symm
      _ ≤ b*M := mul_le_mul_of_nonneg_left (by dsimp only [M]; linarith [div_pos (by norm_num : (0:ℝ)<2) hε]) hb.le
      _ ≤ 25*(b*M) := by linarith [mul_pos hb hM]
      _ = _ := by dsimp only [X]; field_simp [hP₀.ne']
  by_cases hz : ∃ x ∈ Ico (1-b*(N:ℝ)^(-ε)) 1, F.incompleteAdjoint E (x:ℂ) = 0
  · exact Or.inr hz
  left
  have hv := hlog E hQ hNQ (fun x hx he => hz ⟨x,⟨by
    have hb₀ := hx.1
    rw [watkinsPoint,show Real.log Q = X from Real.log_exp X] at hb₀
    linarith, hx.2⟩,he⟩)
  rw [show Real.log Q = X from Real.log_exp X] at hv
  have he := hdel (2*N) (Nat.mul_pos (by decide) hn) (2*N).primeFactors (fun _ h => h)
    (fun p => 1-(p:ℝ)⁻¹) (fun p hp => by
      have h₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hi := inv_anti₀ (by norm_num : (0:ℝ)<2) h₂
      linarith)
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) hn₀.le] at he
  change _ ≤ (F.incompleteAdjoint E 1).re * ∏ p ∈ (2*N).primeFactors, (1-(p:ℝ)⁻¹)
  apply le_of_eq_of_le _ (mul_le_mul hv he (by positivity) (F.incompleteAdjoint_nonneg_at_one E))
  rw [show -(2*ε) = -ε + -ε by ring,Real.rpow_add hn₀,Real.rpow_neg hn₀.le]
  simp only [X,div_eq_mul_inv,mul_inv_rev]
  ring

/-- A Siegel-type separation of real zeros for the incomplete function suffices
for Lemma 3.3 on all rational elliptic curves, including quadratic twists and CM. -/
theorem residue_lower_of_real_zero_separation (F : TateLevelFrickeForms)
    (hzero : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, 0 < b ∧ ∀ (E : RationalCurve) (x : ℝ),
      x ∈ Ico (1-b*(curveAlgorithmicConductor E:ℝ)^(-ε)) 1 → F.incompleteAdjoint E (x:ℂ) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  obtain ⟨b,hb,h⟩ := hzero (δ/2) (by positivity)
  obtain ⟨c,hc,H⟩ := F.residue_lower_or_nearby_real_zero (ε := δ/2) (by positivity) hb
  refine ⟨c,hc,fun E => ?_⟩
  rcases H E with hn | ⟨x,hx,hz⟩
  · simpa only [show 2*(δ/2)=δ by ring] using hn
  · exact (h E x hx hz).elim

end TateLevelFrickeForms
end
end AbcLFunctions
