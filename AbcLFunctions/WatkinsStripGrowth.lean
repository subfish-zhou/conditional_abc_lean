import AbcLFunctions.WatkinsActualFourthRoots
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Growth of the Watkins completion from the Euler products and a fixed vertical strip. -/
namespace AbcLFunctions
open Complex Set MeasureTheory
noncomputable section

private def RightDiskBound (f : ℂ → ℂ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, 1/2 ≤ z.re → ‖z‖ ≤ r →
    ‖f z‖ ≤ Real.exp (A*r*Real.log (r+2))

private theorem one_le_radius_log {r : ℝ} (hr : 1 ≤ r) : 1 ≤ Real.log (r+2) :=
  (Real.le_log_iff_exp_le (by linarith)).mpr (Real.exp_one_lt_three.le.trans (by linarith))

private theorem RightDiskBound.mul {f g : ℂ → ℂ} (hf : RightDiskBound f) (hg : RightDiskBound g) :
    RightDiskBound (fun z => f z * g z) := by
  obtain ⟨A,hA,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨A+B,add_pos hA hB,fun r hr z hz hn => ?_⟩
  rw [norm_mul,add_mul,add_mul,Real.exp_add]
  exact mul_le_mul (hf _ hr _ hz hn) (hg _ hr _ hz hn) (norm_nonneg _) (Real.exp_pos _).le

private theorem RightDiskBound.pow {f : ℂ → ℂ} (hf : RightDiskBound f) {n : ℕ} (hn : 0 < n) :
    RightDiskBound (fun z => f z ^ n) := by
  obtain ⟨A,hA,hf⟩ := hf
  refine ⟨(n:ℝ)*A,by positivity,fun r hr z hz hnor => ?_⟩
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (hf _ hr _ hz hnor) n).trans_eq
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- A fixed exponential bound on a half-plane is absorbed by the disk majorant. -/
private theorem rightDiskBound_of_exponential {f : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ z : ℂ, 1/2 ≤ z.re → ‖f z‖ ≤ Real.exp (K*(1+‖z‖))) : RightDiskBound f := by
  refine ⟨2*K+1,by positivity,fun r hr z hz hn => (hf z hz).trans (Real.exp_le_exp.mpr ?_)⟩
  calc
    K*(1+‖z‖) ≤ (2*K+1)*r := by nlinarith [mul_nonneg hK (sub_nonneg.mpr hn),mul_nonneg hK (sub_nonneg.mpr hr)]
    _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_radius_log hr)

private theorem gamma_norm_le_real {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Complex.GammaIntegral, Real.Gamma_eq_integral hz]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

/-- All four Gamma factors have real part between a quarter and the radius plus two.
Compare the real Gamma value to a factorial after the minimum of Gamma. -/
private theorem rightDiskBound_gamma (g : ℂ → ℂ)
    (hg : ∀ z : ℂ, 1/2 ≤ z.re → 1/4 ≤ (g z).re ∧ (g z).re ≤ ‖z‖+2) :
    RightDiskBound (fun z => Gamma (g z)) := by
  have hc := Real.differentiableOn_Gamma_Ioi.continuousOn.mono
    (show Icc (1/4:ℝ) 2 ⊆ Ioi 0 from fun x hx => by have := hx.1; exact show 0 < x by linarith)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hc
  let A := max 3 (max 1 C)
  have hA : 3 ≤ A := le_max_left _ _
  refine ⟨A,by linarith,fun r hr z hz hn => ?_⟩
  obtain ⟨hl,hu⟩ := hg z hz
  apply (gamma_norm_le_real (by linarith : 0 < (g z).re)).trans
  by_cases hb : (g z).re ≤ 2
  · apply (hC ⟨(g z).re,⟨hl,hb⟩,rfl⟩).trans
    have hCA : C ≤ A := (le_max_right _ _).trans (le_max_right _ _)
    apply hCA.trans
    apply (le_mul_of_one_le_right (by linarith : 0 ≤ A) hr).trans
    apply (le_mul_of_one_le_right (by positivity : 0 ≤ A*r) (one_le_radius_log hr)).trans
    linarith [Real.add_one_le_exp (A*r*Real.log (r+2))]
  · let n : ℕ := ⌊r+2⌋₊
    have hnlo : r+2 < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hnhi : (n:ℝ) ≤ r+2 := Nat.floor_le (by linarith : 0 ≤ r+2)
    have hmon := Real.Gamma_strictMonoOn_Ici.monotoneOn (a := (g z).re)
      (b := (n:ℝ)+1) (show 2 ≤ (g z).re by linarith)
      (show 2 ≤ (n:ℝ)+1 by linarith) (by linarith : (g z).re ≤ (n:ℝ)+1)
    rw [Real.Gamma_nat_eq_factorial] at hmon
    have hfac : (n.factorial : ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    apply (hmon.trans hfac).trans
    apply (pow_le_pow_left₀ (by positivity) hnhi n).trans
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < r+2)]
    apply Real.exp_le_exp.mpr
    calc
      Real.log (r+2) * (n:ℝ) ≤ Real.log (r+2) * (A*r) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ r by linarith)]) (by linarith [one_le_radius_log hr])
      _ = _ := mul_comm _ _

/-- A fixed bound to the right of two for any bounded-degree unitary Euler product. -/
theorem boundedEulerProduct_right {R : ℕ → List ℂ} {d : ℕ}
    (hd : ∀ p, p.Prime → (R p).length ≤ d)
    (hn : ∀ p, p.Prime → ∀ a ∈ R p, ‖a‖ ≤ 1) {s v : ℂ} (hs : 2 ≤ s.re)
    (hp : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p s) v) :
    ‖v‖ ≤ ‖riemannZeta 2‖^d := by
  have hl (p : Nat.Primes) : ‖symmetricSquareEulerFactor R p s‖ ≤ ‖(1 - (p:ℂ)^(-(2:ℂ)))⁻¹‖^d := by
    let u : ℝ := (p:ℝ)^(-(2:ℝ))
    have hbase : 1 < (p:ℝ) := by exact_mod_cast p.property.one_lt
    have hu : 0 ≤ u := Real.rpow_nonneg (by positivity) _
    have hu' : u < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbase (by norm_num)
    have hn' : ‖(p:ℂ)^(-s)‖ ≤ u := by
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos,Complex.neg_re]
      exact Real.rpow_le_rpow_of_exponent_le hbase.le (neg_le_neg hs)
    have hreal : ‖(1 - (p:ℂ)^(-(2:ℂ)))⁻¹‖ = (1-u)⁻¹ := by
      change ‖(1 - (p:ℂ)^(-((2:ℝ):ℂ)))⁻¹‖ = _
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
        ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv,Complex.norm_of_nonneg (by exact inv_nonneg.mpr (sub_nonneg.mpr hu'.le))]
    have hfactor (a : ℂ) (ha : a ∈ R p) : ‖(1-a*(p:ℂ)^(-s))⁻¹‖ ≤ (1-u)⁻¹ := by
      rw [norm_inv]
      apply inv_anti₀ (sub_pos.mpr hu')
      calc
        _ ≤ ‖(1:ℂ)‖ - ‖a*(p:ℂ)^(-s)‖ := by
          rw [norm_one,norm_mul]
          exact sub_le_sub_left ((mul_le_of_le_one_left (norm_nonneg _) (hn p p.property a ha)).trans hn') _
        _ ≤ _ := norm_sub_norm_le _ _
    rw [hreal]
    unfold symmetricSquareEulerFactor
    rw [show ‖((R p).map fun a => (1-a*(p:ℂ)^(-s))⁻¹).prod‖ = ((R p).map fun a => ‖(1-a*(p:ℂ)^(-s))⁻¹‖).prod by simp]
    calc
      _ ≤ ((R p).map fun _ => (1-u)⁻¹).prod := List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) hfactor
      _ = (1-u)⁻¹^(R p).length := by simp
      _ ≤ _ := pow_le_pow_right₀ (one_le_inv_iff₀.mpr ⟨sub_pos.mpr hu',by linarith⟩) (hd p p.property)
  have hz := Filter.Tendsto.pow (Filter.Tendsto.norm (riemannZeta_eulerProduct_hasProd (s := (2:ℂ)) (by norm_num))) d
  refine le_of_tendsto_of_tendsto' (Filter.Tendsto.norm hp) hz ?_
  intro S
  simp only [norm_prod,← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => hl p)

/-- Fixed exponential type on the bounded-width part of the positive half-plane. -/
def WatkinsStripBound (f : ℂ → ℂ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ z : ℂ, z.re ∈ Icc (1/2 : ℝ) 2 →
    ‖f z‖ ≤ Real.exp (K*(1+|z.im|))

private theorem rightDiskBound_from_strip {f : ℂ → ℂ} (hs : WatkinsStripBound f)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ z : ℂ, 2 ≤ z.re → ‖f z‖ ≤ C) : RightDiskBound f := by
  obtain ⟨K,hK,h⟩ := hs
  apply rightDiskBound_of_exponential (K := max K C) (hK.trans (le_max_left _ _))
  intro z hz
  by_cases h' : z.re ≤ 2
  · apply (h z ⟨hz,h'⟩).trans
    exact Real.exp_le_exp.mpr (mul_le_mul (le_max_left ..) (add_le_add_right (Complex.abs_im_le_norm z) 1)
      (by positivity) (hK.trans (le_max_left ..)))
  · apply (hf z (le_of_not_ge h')).trans
    apply (le_max_right K C).trans
    apply (le_mul_of_one_le_right (hc.trans (le_max_right ..)) (by linarith [norm_nonneg z] : 1 ≤ 1+‖z‖)).trans
    linarith [Real.add_one_le_exp (max K C*(1+‖z‖))]

private theorem stripBound_of_eventual {f : ℂ → ℂ}
    (hcont : ContinuousOn f {z : ℂ | z.re ∈ Icc (1/2:ℝ) 2})
    {C T : ℝ} (hC : 0 ≤ C)
    (h : ∀ z : ℂ, z.re ∈ Icc (1/2:ℝ) 2 → 1 ≤ |z.im| → ‖f z‖ ≤ C*Real.exp (T*|z.im|)) :
    WatkinsStripBound f := by
  let S : Set ℂ := (Complex.re ⁻¹' Icc (1/2:ℝ) 2) ∩ (Complex.im ⁻¹' Icc (-1:ℝ) 1)
  have hcompact : IsCompact S := by
    exact isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M,hM⟩ := hcompact.bddAbove_image (hcont.norm.mono (show S ⊆ _ from fun _ hz => hz.1))
  let K := max (max C T) (max M 0)
  have hCK : C ≤ K := (le_max_left ..).trans (le_max_left ..)
  have hTK : T ≤ K := (le_max_right ..).trans (le_max_left ..)
  have hMK : M ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hK : 0 ≤ K := hC.trans hCK
  refine ⟨K,hK,fun z hz => ?_⟩
  by_cases hb : 1 ≤ |z.im|
  · apply (h z hz hb).trans
    have hCE : C ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
    apply (mul_le_mul hCE (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hTK (abs_nonneg _)))
      (Real.exp_pos _).le (Real.exp_pos _).le).trans_eq
    rw [← Real.exp_add]; congr 1; ring
  · have hl := le_of_not_ge hb
    have hm := hM ⟨z,⟨hz,abs_le.mp hl⟩,rfl⟩
    have he := le_mul_of_one_le_right hK (by linarith [abs_nonneg z.im] : 1 ≤ 1+|z.im|)
    linarith [Real.add_one_le_exp (K*(1+|z.im|))]


private theorem rightDiskBound_of_polynomial {f : ℂ → ℂ} {C : ℝ} (hc : 0 ≤ C) (k : ℕ)
    (h : ∀ z : ℂ, 1/2 ≤ z.re → ‖f z‖ ≤ C*(1+‖z‖)^k) : RightDiskBound f := by
  apply rightDiskBound_of_exponential (K := C+k) (by positivity)
  intro z hz
  apply (h z hz).trans
  have hC : C ≤ Real.exp C := by linarith [Real.add_one_le_exp C]
  have hz' : 1+‖z‖ ≤ Real.exp ‖z‖ := by linarith [Real.add_one_le_exp ‖z‖]
  apply (mul_le_mul hC (pow_le_pow_left₀ (by positivity) hz' k) (by positivity) (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc (norm_nonneg z),Nat.cast_nonneg (α := ℝ) k])

/-- Fourth-power Euler convergence controls the whole region Re(s) ≥ 2.
Only exponential type in the fixed strip [1/2,2] is needed for the disk estimate. -/
theorem watkins_growth_of_fourth_strip {Q V Q₄ : ℝ} (D : AdjointLData Q V)
    {L₄ : ℂ → ℂ} {R : ℕ → List ℂ}
    (hd : ∀ p, p.Prime → (R p).length ≤ 5)
    (hn : ∀ p, p.Prime → ∀ a ∈ R p, ‖a‖ ≤ 1)
    (he : ∀ z : ℂ, 1 < z.re → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p z) (L₄ z))
    (h₄ : WatkinsStripBound L₄) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, 1/2 ≤ z.re → ‖z‖ ≤ r →
      ‖watkinsRegularizedRight Q Q₄ D.L L₄ z‖ ≤ Real.exp (A*r*Real.log (r+2)) := by
  have hId : RightDiskBound (fun z => z) :=
    rightDiskBound_of_polynomial (C := 1) (by norm_num) 1 (fun z _ => by simp)
  let κ := watkinsConductorLog Q Q₄
  have hExp : RightDiskBound (fun z : ℂ => Complex.exp (z*(κ:ℂ))) := by
    apply rightDiskBound_of_exponential (abs_nonneg κ)
    intro z hz
    simp only [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    apply Real.exp_le_exp.mpr
    calc
      z.re * κ ≤ z.re * |κ| := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)
      _ ≤ (1+‖z‖) * |κ| := mul_le_mul_of_nonneg_right ((Complex.re_le_norm z).trans (by linarith)) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hg₀ := rightDiskBound_gamma (fun z => z/2) (fun z hz => by
    simp only [div_ofNat_re]; constructor <;> linarith [Complex.re_le_norm z,norm_nonneg z])
  have hg₁ := rightDiskBound_gamma (fun z => z+1) (fun z hz => by
    simp only [add_re,one_re]; constructor <;> linarith [Complex.re_le_norm z])
  have hg₂ := rightDiskBound_gamma (fun z => (z+1)/2) (fun z hz => by
    simp only [div_ofNat_re,add_re,one_re]; constructor <;> linarith [Complex.re_le_norm z,norm_nonneg z])
  have hg₃ := rightDiskBound_gamma (fun z => z+2) (fun z hz => by
    change 1/4 ≤ z.re+2 ∧ z.re+2 ≤ ‖z‖+2; constructor <;> linarith [Complex.re_le_norm z])
  obtain ⟨Z,hZ,hzeta⟩ := norm_riemannZeta₁_le_right_halfplane (δ := 1/2) (by norm_num)
  have hz' : RightDiskBound riemannZeta₁ := rightDiskBound_of_polynomial hZ 2 hzeta
  obtain ⟨C,T,hC,_,h⟩ := D.strip_exponential 2
  have hD : RightDiskBound D.L := rightDiskBound_from_strip
    (stripBound_of_eventual D.entire.continuous.continuousOn hC
      (fun z hz => h z ⟨(by norm_num : (-1/2:ℝ) ≤ 1/2).trans hz.1,hz.2⟩))
    (C := ‖riemannZeta 2‖^3) (by positivity)
    (fun z hz => boundedEulerProduct_right D.local_degree D.local_root_norm hz (D.eulerProduct z (by linarith)))
  have hL₄ : RightDiskBound L₄ := rightDiskBound_from_strip h₄ (C := ‖riemannZeta 2‖^5) (by positivity)
    (fun z hz => boundedEulerProduct_right hd hn hz (he z (by linarith)))
  exact ((((((((hId.pow (by norm_num : 0 < 2)).mul hExp).mul (hg₀.pow (by norm_num : 0 < 3))).mul
    (hg₁.pow (by norm_num : 0 < 4))).mul (hg₂.pow (by norm_num : 0 < 3))).mul hg₃).mul
    (hz'.pow (by norm_num : 0 < 2))).mul (hD.pow (by norm_num : 0 < 3))).mul hL₄

/-- Constructor for the Frey fourth-power branch with a strip bound on the uncompleted L-function. -/
def CurveWatkinsRightInput.ofFourthStrip {F : TateLevelFrickeForms}
    {S : ActualSectorContinuations F.bsdInvariants} {E : RationalCurve}
    (A : CurveSymmetricSquareInput F S E) {Q₄ : ℕ} (hQ₄ : 0 < Q₄)
    (bad : ℕ → List ℂ)
    (hbad : ∀ p, Nat.Prime p → ¬p.Coprime (2 * F.bsdInvariants.conductor E) →
      (bad p).length ≤ 5 ∧ (∀ a ∈ bad p, ‖a‖ ≤ 1) ∧
      WatkinsAuxiliaryLocalData (A.adjointData.root p) (bad p))
    (fourth : ℂ → ℂ) (han : AnalyticOnNhd ℂ fourth {z : ℂ | 0 < z.re})
    (hagrees : ∃ B : ℝ, ∀ z : ℂ, B < z.re → fourth z = ∏' p : Nat.Primes,
      symmetricSquareEulerFactor (actualFourthPowerRoots F.bsdInvariants E bad) p z)
    (hreflect : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      watkinsRegularizedRight A.artin.conductor Q₄ A.adjointData.L fourth z =
      watkinsRegularizedRight A.artin.conductor Q₄ A.adjointData.L fourth (1-z))
    (hstrip : WatkinsStripBound fourth) : CurveWatkinsRightInput A Q₄ := by
  refine ⟨hQ₄,bad,hbad,fourth,han,hagrees,hreflect,?_⟩
  let h := actualFourthPowerRoots_spec A bad hbad
  obtain ⟨B, hB⟩ := hagrees
  have hp := fourthPower_hasProd_of_farRight (fun p hp => (h p hp).1)
    (fun p hp => (h p hp).2.1) han hB
  exact watkins_growth_of_fourth_strip A.adjointData (fun p hp => (h p hp).1)
    (fun p hp => (h p hp).2.1) hp hstrip

end
end AbcLFunctions
