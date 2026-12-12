import SquarefreeJacobiChar
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

namespace AbcLFunctions
open Finset Filter Asymptotics DirichletSide
open scoped FourierTransform SchwartzMap

private theorem schwartz_sum_int (f : 𝓢(ℝ,ℂ)) : Summable (fun n : ℤ => f n) :=
  summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

private theorem residue_phase {q : ℕ} [NeZero q] (h : ℤ) (a : Fin q) :
    fourier h (((a:ℝ)/q:ℝ) : UnitAddCircle) =
      ZMod.stdAddChar (((a:ℕ):ZMod q)*(h:ZMod q)) := by
  rw [fourier_coe_apply, ← Int.cast_natCast (R := ZMod q), ← Int.cast_mul,
    ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

private theorem fin_zmod_sum {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ a : Fin q, f ((a:ℕ):ZMod q) = ∑ a : ZMod q, f a := by
  cases q with
  | zero => exact False.elim ((NeZero.ne 0) rfl)
  | succ b =>
    refine Fintype.sum_equiv (ZMod.finEquiv (b+1)).toEquiv _ _ (fun a => ?_)
    apply congrArg f
    exact Fin.ext (Nat.mod_eq_of_lt a.isLt)

/-- Poisson summation with any periodic coefficient. The positive-exponential
phase in each residue class evaluates the discrete transform at -h. -/
theorem periodic_poisson {q : ℕ} [NeZero q] (c : ZMod q → ℂ) (f : 𝓢(ℝ,ℂ)) :
    ∑' m : ℤ, c (m:ZMod q)*f ((m:ℝ)/q) =
      ∑' h : ℤ, (𝓕 f) h * ZMod.dft c (-(h:ZMod q)) := by
  let x (a : Fin q) : ℝ := (a:ℝ)/q
  let C (a : Fin q) := c ((a:ℕ):ZMod q)
  let S (i : Fin q × ℤ) := C i.1 * f (x i.1 + i.2)
  let e := (Equiv.prodComm (Fin q) ℤ).trans (Int.divModEquiv q).symm
  have hre (i : Fin q × ℤ) : c ((e i:ℤ):ZMod q)*f ((e i:ℝ)/q) = S i := by
    obtain ⟨a,k⟩ := i
    change c (((k*(q:ℤ)+(a:ℕ):ℤ):ZMod q))*f (((k*(q:ℤ)+(a:ℕ):ℤ):ℝ)/q) =
      c ((a:ℕ):ZMod q)*f ((a:ℝ)/q+k)
    push_cast
    simp only [ZMod.natCast_self,mul_zero,zero_add]
    congr 2
    field_simp [(Nat.cast_ne_zero.mpr (NeZero.ne q) : (q:ℝ) ≠ 0)]
    ring
  have hs (a : Fin q) : Summable (fun k : ℤ => S (a,k)) := by
    have h := (schwartz_sum_int (f.compSubConstCLM ℂ (-x a))).mul_left (C a)
    simpa only [S,SchwartzMap.compSubConstCLM_apply,sub_neg_eq_add,add_comm] using h
  have hsprod : Summable S := by
    apply Summable.of_norm
    exact (summable_prod_of_nonneg (fun i => norm_nonneg (S i))).mpr
      ⟨fun a => (hs a).norm, Summable.of_finite⟩
  let T (a : Fin q) (h : ℤ) := C a*((𝓕 f) h * fourier h ((x a:ℝ):UnitAddCircle))
  have ht (a : Fin q) : Summable (T a) := by
    apply Summable.of_norm
    simpa only [T,norm_mul,fourier_apply,Circle.norm_coe,mul_one] using
      (schwartz_sum_int (𝓕 f)).norm.mul_left ‖C a‖
  calc
    _ = ∑' i : Fin q × ℤ, S i :=
      (e.tsum_eq (fun m : ℤ => c (m:ZMod q)*f ((m:ℝ)/q))).symm.trans (tsum_congr hre)
    _ = ∑ a : Fin q, C a*(∑' k : ℤ, f (x a+k)) := by
      rw [hsprod.tsum_prod,tsum_fintype]
      simp only [S,tsum_mul_left]
    _ = ∑ a : Fin q, ∑' h : ℤ, T a h := by
      apply sum_congr rfl
      intro a _
      rw [f.tsum_eq_tsum_fourier]
      exact (tsum_mul_left (a:=C a)).symm
    _ = ∑' h : ℤ, ∑ a : Fin q,T a h := (Summable.tsum_finsetSum (fun a _ => ht a)).symm
    _ = _ := by
      apply tsum_congr
      intro h
      rw [ZMod.dft_apply,← fin_zmod_sum,Finset.mul_sum]
      apply sum_congr rfl
      intro a _
      simp only [T,C,x,residue_phase,mul_neg,neg_neg,smul_eq_mul]
      ring

/-- For a primitive odd-squarefree Jacobi character the finite Fourier
coefficient is precisely the Jacobi symbol times its Gauss sum. -/
theorem jacobi_poisson_unit_scale {q : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (f : 𝓢(ℝ,ℂ)) :
    ∑' m : ℤ, (jacobiSym m q:ℂ)*f ((m:ℝ)/q) =
      gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
        ∑' h : ℤ, (jacobiSym h q:ℂ)*(𝓕 f) h := by
  have h := periodic_poisson (squarefreeJacobiChar q) f
  simp only [squarefreeJacobiChar_intCast hq] at h
  rw [h,← tsum_mul_left]
  apply tsum_congr
  intro h
  rw [(squarefreeJacobiChar_isPrimitive hq ho).fourierTransform_eq_inv_mul_gaussSum,
    neg_neg,(squarefreeJacobiChar_quadratic q).inv,squarefreeJacobiChar_intCast hq]
  ring

private noncomputable def dilate (f : 𝓢(ℝ,ℂ)) {a : ℝ} (ha : 0 < a) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 a ha.ne')) f

private theorem dilate_apply (f : 𝓢(ℝ,ℂ)) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    dilate f ha t = f (t*a) := rfl

/-- Absolute summability of a Schwartz weight sampled on a rescaled integer lattice. -/
theorem schwartz_summable_scaled_lattice (W : 𝓢(ℝ,ℂ)) {X : ℝ} (hX : 0 < X) :
    Summable (fun n : ℤ => W ((n:ℝ)/X)) := by
  simpa only [dilate_apply,div_eq_mul_inv] using schwartz_sum_int (dilate W (inv_pos.mpr hX))

private theorem fourier_dilate (f : 𝓢(ℝ,ℂ)) {a : ℝ} (ha : 0 < a) (h : ℝ) :
    (𝓕 (dilate f ha)) h = ((a⁻¹:ℝ):ℂ)*(𝓕 f) (h/a) := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul,
    SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  let g (y : ℝ) := Complex.exp (↑(-2*Real.pi*y*(h/a))*Complex.I) • f y
  calc
    _ = ∫ t : ℝ, g (t*a) := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with t
      dsimp only [g]
      rw [dilate_apply]
      congr 4
      field_simp
    _ = _ := by
      rw [MeasureTheory.Measure.integral_comp_mul_right, abs_of_pos (inv_pos.mpr ha)]
      rfl

/-- Poisson summation at positive length M for every periodic coefficient.
The discrete Fourier sum on the right also applies at imprimitive moduli. -/
theorem periodic_poisson_scaled {q : ℕ} [NeZero q] (c : ZMod q → ℂ)
    (W : 𝓢(ℝ,ℂ)) {M : ℝ} (hM : 0 < M) :
    ∑' m : ℤ, c (m:ZMod q)*W ((m:ℝ)/M) =
      ((M/q:ℝ):ℂ)*∑' h : ℤ, (𝓕 W) ((h:ℝ)*M/q) * ZMod.dft c (-(h:ZMod q)) := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have ha := div_pos hq hM
  have h := periodic_poisson c (dilate W ha)
  have hl (m : ℤ) : dilate W ha ((m:ℝ)/q) = W ((m:ℝ)/M) := by
    rw [dilate_apply]
    congr 1
    field_simp
  simp only [hl] at h
  rw [h,← tsum_mul_left]
  apply tsum_congr
  intro h
  rw [fourier_dilate,inv_div]
  rw [show (h:ℝ)/((q:ℝ)/M) = (h:ℝ)*M/q by field_simp]
  ring

/-- The finite Fourier kernel for any positive Jacobi modulus, including
imprimitive cases. The formula retains the phase e(ah/q) at every frequency. -/
theorem jacobi_poisson_any_modulus {q : ℕ} [NeZero q] (W : 𝓢(ℝ,ℂ)) {M : ℝ}
    (hM : 0 < M) :
    ∑' m : ℤ, (jacobiSym m q:ℂ)*W ((m:ℝ)/M) =
      ((M/q:ℝ):ℂ)*∑' h : ℤ, (𝓕 W) ((h:ℝ)*M/q) *
        ∑ a : ZMod q, ZMod.stdAddChar (a*(h:ZMod q))*(jacobiSym a.val q:ℂ) := by
  have h := periodic_poisson_scaled (q:=q) (fun a => (jacobiSym a.val q:ℂ)) W hM
  simpa only [ZMod.val_intCast,←jacobiSym.mod_left,ZMod.dft_apply,mul_neg,neg_neg,smul_eq_mul] using h

/-- Heath-Brown (1995), Lemma 11, with the Fourier transform defined using
the negative exponential. The integer sum permits arbitrary Schwartz weights;
for a positive-supported weight only the positive integers contribute. -/
theorem heathBrown_jacobi_poisson {q : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (W : 𝓢(ℝ,ℂ)) {M : ℝ} (hM : 0 < M) :
    ∑' m : ℤ, (jacobiSym m q:ℂ)*W ((m:ℝ)/M) =
      ((M/q:ℝ):ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
        ∑' h : ℤ, (𝓕 W) ((h:ℝ)*M/q)*(jacobiSym h q:ℂ) := by
  have hh := periodic_poisson_scaled (squarefreeJacobiChar q) W hM
  simp only [squarefreeJacobiChar_intCast hq] at hh
  rw [hh,mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  apply tsum_congr
  intro h
  rw [(squarefreeJacobiChar_isPrimitive hq ho).fourierTransform_eq_inv_mul_gaussSum,
    neg_neg,(squarefreeJacobiChar_quadratic q).inv,squarefreeJacobiChar_intCast hq]
  ring

/-- Exact sign on a negative Fourier frequency. In particular the sign
at an odd character is retained when the positive and negative halves are combined. -/
theorem jacobi_poisson_negative_frequency {q : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (h : ℤ) :
    ZMod.dft (squarefreeJacobiChar q) (h:ZMod q) =
      (jacobiSym (-1) q:ℂ)*(jacobiSym h q:ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar := by
  rw [(squarefreeJacobiChar_isPrimitive hq ho).fourierTransform_eq_inv_mul_gaussSum,
    (squarefreeJacobiChar_quadratic q).inv,← Int.cast_neg,squarefreeJacobiChar_intCast hq,
    ← neg_one_mul h,jacobiSym.mul_left,Int.cast_mul]

/-- Sum over nonnegative integers for the positive-supported weight of Lemma 11;
W(0)=0 also removes the zero term at q=1. -/
theorem heathBrown_jacobi_poisson_positive {q : ℕ} [NeZero q] (hq : Squarefree q) (ho : Odd q)
    (W : 𝓢(ℝ,ℂ)) (hsupp : ∀ x : ℝ, x ≤ 0 → W x = 0) {M : ℝ} (hM : 0 < M) :
    ∑' m : ℕ, (jacobiSym m q:ℂ)*W ((m:ℝ)/M) =
      ((M/q:ℝ):ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
        ∑' h : ℤ,(𝓕 W) ((h:ℝ)*M/q)*(jacobiSym h q:ℂ) := by
  rw [← heathBrown_jacobi_poisson hq ho W hM]
  let F (m : ℤ) := (jacobiSym m q:ℂ)*W ((m:ℝ)/M)
  have hF : Summable F := by
    apply Summable.of_norm
    have h := (schwartz_sum_int (dilate W (inv_pos.mpr hM))).norm
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro m
    simp only [F,norm_mul,dilate_apply,← div_eq_mul_inv]
    have hj : ‖(jacobiSym m q:ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy m q with e|e|e <;> rw [e] <;> norm_num
    exact mul_le_of_le_one_left (norm_nonneg _) hj
  have hneg (n : ℕ) : F (-(n+1)) = 0 := by
    dsimp only [F]
    rw [hsupp _ (div_nonpos_of_nonpos_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]) hM.le),mul_zero]
  simpa only [hneg,add_zero,F,Int.cast_natCast] using tsum_nat_add_neg_add_one hF

end AbcLFunctions
