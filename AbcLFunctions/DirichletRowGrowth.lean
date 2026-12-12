import AbcLFunctions.DirichletRearrangement
import AbcLFunctions.DirichletReflectionGrowth
import AbcLFunctions.InitialTube
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Majorants for the two local correction series

The estimates use absolute coefficients of power series. In particular they
do not use analytic continuation of the two-variable Dirichlet series.
-/

open scoped BigOperators
open Finset PowerSeries

namespace AbcLFunctions

noncomputable section

private def CoeffBound (f : PowerSeries ℂ) (C R : ℝ) : Prop :=
  ∀ j : ℕ, ‖PowerSeries.coeff j f‖ ≤ C * R ^ j

private theorem CoeffBound.mono {f : PowerSeries ℂ} {C C' R R' : ℝ}
    (hf : CoeffBound f C R) (hC : 0 ≤ C) (hR : 0 ≤ R) (hCC : C ≤ C') (hRR : R ≤ R') :
    CoeffBound f C' R' := by
  intro j
  exact (hf j).trans (mul_le_mul hCC (pow_le_pow_left₀ hR hRR _) (pow_nonneg hR _)
    (hC.trans hCC))

private theorem CoeffBound.add {f g : PowerSeries ℂ} {C D R : ℝ}
    (hf : CoeffBound f C R) (hg : CoeffBound g D R) : CoeffBound (f + g) (C + D) R := by
  intro j
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf j) (hg j))

private theorem CoeffBound.sub {f g : PowerSeries ℂ} {C D R : ℝ}
    (hf : CoeffBound f C R) (hg : CoeffBound g D R) : CoeffBound (f - g) (C + D) R := by
  intro j
  rw [map_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf j) (hg j))

private theorem CoeffBound.mul {f g : PowerSeries ℂ} {C D R : ℝ}
    (hf : CoeffBound f C R) (hg : CoeffBound g D R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : 0 ≤ R) : CoeffBound (f * g) (C * D) (2 * R) := by
  intro j
  rw [PowerSeries.coeff_mul]
  calc
    _ ≤ ∑ z ∈ Finset.antidiagonal j, ‖PowerSeries.coeff z.1 f * PowerSeries.coeff z.2 g‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _z ∈ Finset.antidiagonal j, (C * D) * R ^ j := by
      apply sum_le_sum
      intro z hz
      rw [norm_mul]
      calc
        _ ≤ (C * R ^ z.1) * (D * R ^ z.2) :=
          mul_le_mul (hf _) (hg _) (norm_nonneg _) (mul_nonneg hC (pow_nonneg hR _))
        _ = (C * D) * R ^ j := by
          rw [← Finset.mem_antidiagonal.mp hz, pow_add]
          ring
    _ = (C * D) * ((j : ℝ) + 1) * R ^ j := by
      rw [sum_const, Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_succ]
      ring
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc]
      gcongr
      exact_mod_cast (Nat.succ_le_of_lt j.lt_two_pow_self)

private theorem coeffBound_constant {a : ℂ} {C R : ℝ} (ha : ‖a‖ ≤ C) (hR : 0 ≤ R) :
    CoeffBound (PowerSeries.C a) C R := by
  intro j
  have hC := (norm_nonneg a).trans ha
  cases j with
  | zero => simpa using ha
  | succ j => simpa only [PowerSeries.coeff_succ_C, norm_zero] using mul_nonneg hC (pow_nonneg hR _)

private theorem coeffBound_one {R : ℝ} (hR : 0 ≤ R) :
    CoeffBound (1 : PowerSeries ℂ) 1 R := by
  simpa only [map_one] using coeffBound_constant (a := 1) (C := 1) (by simp) hR

private theorem coeffBound_linear {a : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hR : 0 ≤ R) :
    CoeffBound (PowerSeries.C a * PowerSeries.X) 1 R := by
  intro j
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  by_cases hj : j = 1
  · simpa [hj] using ha
  · simpa [hj] using pow_nonneg hR j

private theorem coeffBound_geometric {a : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) :
    CoeffBound (PowerSeries.mk fun k => a ^ k) 1 R := by
  intro j
  simpa only [PowerSeries.coeff_mk, norm_pow, one_mul] using
    pow_le_pow_left₀ (norm_nonneg a) ha j

private theorem coeffBound_geometricSquare {a : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hR : 1 ≤ R) :
    CoeffBound (PowerSeries.mk fun k => if 2 ∣ k then a ^ (k / 2) else 0) 1 R := by
  intro j
  simp only [PowerSeries.coeff_mk, one_mul]
  split_ifs
  · rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg a) ha _).trans
      (pow_le_pow_right₀ hR (Nat.div_le_self j 2))
  · simpa only [norm_zero] using pow_nonneg (by linarith) j

private theorem CoeffBound.mul_keep_base_left {f g : PowerSeries ℂ} {C D R Q : ℝ}
    (hf : CoeffBound f C R) (hg : CoeffBound g D Q) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hRQ : R ≤ Q) : CoeffBound (f * g) (C * D) (2 * Q) :=
  (hf.mono hC hR le_rfl hRQ).mul hg hC hD (hR.trans hRQ)

private theorem CoeffBound.mul_keep_base_right {f g : PowerSeries ℂ} {C D R Q : ℝ}
    (hf : CoeffBound f C Q) (hg : CoeffBound g D R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : 0 ≤ R) (hRQ : R ≤ Q) : CoeffBound (f * g) (C * D) (2 * Q) :=
  hf.mul (hg.mono hD hR le_rfl hRQ) hC hD (hR.trans hRQ)

private theorem uSeries_bounds (p α β y : ℂ) (Z : ℝ)
    (hZ : 1 ≤ Z) (hp : ‖p‖ ≤ Z) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hy : ‖y‖ ≤ Z) :
    CoeffBound (LocalFactors.uEvenSeries p α β y) 10 (128 * Z ^ 4) ∧
    CoeffBound (LocalFactors.uOddSeries p α β y) 10 (128 * Z ^ 4) := by
  let R := 4 * Z ^ 4
  have hR : 1 ≤ R := by
    dsimp [R]
    have h := one_le_pow₀ hZ (n := 4)
    linarith
  have hRp : 0 ≤ R := by linarith
  have hZ4 : Z ≤ Z ^ 4 := by
    simpa using pow_le_pow_right₀ hZ (show (1 : ℕ) ≤ 4 by decide)
  have hZ3 : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by decide)
  have hZ2 : Z ^ 2 ≤ Z ^ 4 := pow_le_pow_right₀ hZ (by decide)
  have hpy : ‖p * y ^ 2‖ ≤ R := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ Z * Z ^ 2 := by gcongr
      _ = Z ^ 3 := by ring
      _ ≤ R := hZ3.trans (by dsimp [R]; linarith [pow_nonneg (show 0 ≤ Z by linarith) 4])
  have hy' : ‖y‖ ≤ R := hy.trans (hZ4.trans (by dsimp [R]; linarith))
  have hpy' : ‖p * y‖ ≤ R := by
    rw [norm_mul]
    calc
      _ ≤ Z ^ 2 := by rw [pow_two]; gcongr
      _ ≤ R := hZ2.trans (by dsimp [R]; linarith [pow_nonneg (show 0 ≤ Z by linarith) 4])
  have htrace : ‖α + β‖ ≤ 2 := (norm_add_le α β).trans (by linarith)
  have htraceY : ‖(α + β) ^ 2 * y‖ ≤ R := by
    rw [norm_mul, norm_pow]
    calc
      _ ≤ 2 ^ 2 * Z := by gcongr
      _ ≤ R := by dsimp [R]; linarith
  have hα' : ‖α ^ 2‖ ≤ 1  := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg α) hα
  have hβ' : ‖β ^ 2‖ ≤ 1  := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg β) hβ
  have hsq : ‖p ^ 2 * y ^ 2‖ ≤ R := by
    rw [norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ Z ^ 2 * Z ^ 2 := by gcongr
      _ ≤ R := by dsimp [R]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ Z by linarith) 4]
  have hαpy : ‖α ^ 2 * (p * y ^ 2)‖ ≤ R := by
    rw [norm_mul]
    simpa using mul_le_mul hα' hpy (norm_nonneg _) zero_le_one
  have hβpy : ‖β ^ 2 * (p * y ^ 2)‖ ≤ R := by
    rw [norm_mul]
    simpa using mul_le_mul hβ' hpy (norm_nonneg _) zero_le_one
  have onePlus {a : ℂ} (ha : ‖a‖ ≤ R) :
      CoeffBound (1 + PowerSeries.C a * PowerSeries.X) 2 R := by
    simpa only [one_add_one_eq_two] using (coeffBound_one hRp).add (coeffBound_linear ha hRp)
  have hnum1 := (onePlus (a := 1) (by simpa using hR)).mul (onePlus hpy)
    (by norm_num) (by norm_num) hRp
  have hnum2 := hnum1.mul_keep_base_right (onePlus hy') (by norm_num) (by norm_num)
    hRp (by linarith)
  have hnum3 := (coeffBound_linear htraceY hRp).mul (onePlus hpy') zero_le_one (by norm_num) hRp
  have hnum4 := hnum2.sub (hnum3.mono (by norm_num) (by positivity) le_rfl (by linarith))
  have hden1 := (coeffBound_geometricSquare hsq hR).mul (coeffBound_geometric (hα'.trans hR))
    zero_le_one zero_le_one hRp
  have hden2 := hden1.mul_keep_base_right (coeffBound_geometric (hβ'.trans hR))
    (by norm_num) zero_le_one hRp (by linarith)
  have hden3 := hden2.mul_keep_base_right (coeffBound_geometric hαpy)
    (by norm_num) zero_le_one hRp (by linarith)
  have hden4 := hden3.mul_keep_base_right (coeffBound_geometric hβpy)
    (by norm_num) zero_le_one hRp (by linarith)
  have resultEven := hnum4.mul_keep_base_left hden4 (by norm_num) (by norm_num)
    (by positivity) (by linarith)
  have hlin1 := coeffBound_linear (a := 1) (by simpa using hR) hRp
  have hliny := coeffBound_linear hpy hRp
  have hod1 := hlin1.mul hliny zero_le_one zero_le_one hRp
  have hod2 := ((coeffBound_one hRp).mono zero_le_one hRp le_rfl (by linarith)).sub hod1
  have hod3 := (coeffBound_constant htrace hRp).mul_keep_base_left hod2
    (by norm_num) (by norm_num) hRp (by linarith)
  have resultOdd := hod3.mul_keep_base_left hden4 (by norm_num) (by norm_num)
    (by positivity) (by linarith)
  have hbase : 2 * (2 * (2 * (2 * (2 * R)))) = 128 * Z ^ 4 := by
    dsimp [R]
    ring
  rw [← hbase]
  constructor
  · rw [show ((2 : ℝ) * 2 * 2 + 1 * 2) * (1 * 1 * 1 * 1 * 1) = 10 by norm_num] at resultEven
    exact resultEven
  · exact resultOdd.mono (by norm_num) (by positivity) (by norm_num) le_rfl

/-- An exponential-in-prime-exponent majorant for the actual polynomials
from (2.10), valid also when the second Euler variable has modulus above one. -/
theorem norm_uCoeff_le (p α β y : ℂ) {Z : ℝ}
    (hZ : 1 ≤ Z) (hp : ‖p‖ ≤ Z) (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (hy : ‖y‖ ≤ Z)
    (k : ℕ) : ‖LocalFactors.uCoeff p α β y k‖ ≤ 10 * (128 * Z ^ 4) ^ (k / 2) := by
  obtain ⟨he, ho⟩ := uSeries_bounds p α β y Z hZ hp hα hβ hy
  unfold LocalFactors.uCoeff
  split_ifs with h
  · exact he _
  · exact ho _

/-- A uniform bound for the actual local correction along a horizontal range
of real parts. The deliberately loose exponent suffices for a right tube. -/
theorem norm_uCoeff_cpow_le {p : ℕ} (hp : p.Prime) {α β e w : ℂ}
    (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) (he : ‖e‖ ≤ 1)
    {A : ℝ} (hA : 0 ≤ A) (hw : -A ≤ w.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖LocalFactors.uCoeff (p : ℂ) α β (e * (p : ℂ) ^ (-w)) k‖ ≤
      (p : ℝ) ^ ((4 * A + 15) * (k : ℝ)) := by
  let P : ℝ := p
  have hP2 : 2 ≤ P := by dsimp [P]; exact_mod_cast hp.two_le
  have hP : 1 ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  let Z : ℝ := P ^ (A + 1)
  have hZP : P ≤ Z := by
    conv_lhs => rw [← Real.rpow_one P]
    exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
  have hy : ‖e * (p : ℂ) ^ (-w)‖ ≤ Z := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hPpos,
      Complex.neg_re]
    exact (mul_le_of_le_one_left (Real.rpow_nonneg hPpos.le _) he).trans
      (Real.rpow_le_rpow_of_exponent_le hP (by linarith))
  have hp' : ‖(p : ℂ)‖ ≤ Z := by simpa using hZP
  have hbase : 128 * Z ^ 4 ≤ P ^ (4 * A + 11) := by
    have hh : (128 : ℝ) ≤ P ^ (7 : ℕ) := by
      convert pow_le_pow_left₀ (show (0 : ℝ) ≤ 2 by norm_num) hP2 7 using 1
      norm_num
    calc
      _ ≤ P ^ (7 : ℕ) * Z ^ 4 := mul_le_mul_of_nonneg_right hh (by positivity)
      _ = _ := by
        rw [show Z ^ (4 : ℕ) = P ^ ((A + 1) * 4) by
          simpa [Z] using (Real.rpow_mul_natCast hPpos.le (A + 1) 4).symm,
          ← Real.rpow_natCast, ← Real.rpow_add hPpos]
        congr 1
        push_cast
        ring
  have hconst : (10 : ℝ) ≤ P ^ (4 : ℝ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (show (10 : ℝ) ≤ 2 ^ (4 : ℕ) by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hP2 _)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkd : ((k / 2 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.div_le_self k 2
  calc
    _ ≤ 10 * (128 * Z ^ 4) ^ (k / 2) :=
      norm_uCoeff_le _ _ _ _ (hP.trans hZP) hp' hα hβ hy _
    _ ≤ P ^ (4 : ℝ) * (P ^ (4 * A + 11)) ^ (k / 2) := by gcongr
    _ = P ^ (4 + (4 * A + 11) * ((k / 2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le, ← Real.rpow_add hPpos]
    _ ≤ _ := by
      apply Real.rpow_le_rpow_of_exponent_le hP
      nlinarith [mul_nonneg (show 0 ≤ 4 * A + 11 by linarith) (sub_nonneg.mpr hkd)]


private theorem prod_rpow_nonneg {ι : Type*} (T : Finset ι) (F : ι → ℝ)
    (hF : ∀ i, 0 ≤ F i) (b : ℝ) :
    (∏ i ∈ T, F i ^ b) = (∏ i ∈ T, F i) ^ b := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ih,
      Real.mul_rpow (hF i) (Finset.prod_nonneg (fun j _ => hF j))]

private theorem net_exponent_product {n : ℕ} (hn : n ≠ 0) (b : ℝ) :
    (∏ p ∈ n.primeFactors, (p : ℝ) ^ (b * (n.factorization p : ℝ))) = (n : ℝ) ^ b := by
  calc
    _ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ b := by
      apply Finset.prod_congr rfl
      intro p _
      rw [mul_comm b, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    _ = _ := by
      rw [prod_rpow_nonneg _ _ (fun _ => by positivity)]
      congr 1
      have hnat : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
        rw [← Nat.prod_factorization_eq_prod_primeFactors]
        exact Nat.prod_factorization_pow_eq_self hn
      exact_mod_cast hnat


/-- The genuine correction product (2.3) has a polynomial majorant on
every strip in s. Its left half follows from the proved reflection. -/
theorem correction_norm_le_of_re_lower {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {A : ℝ} (hA : 0 ≤ A) {s : ℂ} (hs : -A ≤ s.re)
    {i : ℤ × ℕ} (hi : SeriesIndex (I.conductor E) i) :
    ‖P.correction E i.1 i.2 s‖ ≤ (i.2 : ℝ) ^ (10 + 4 * A) := by
  have hm1 : (1 : ℝ) ≤ i.2 := by exact_mod_cast (show 1 ≤ i.2 from hi.2.1)
  have hm : (0 : ℝ) < i.2 := zero_lt_one.trans_le hm1
  have hr (z : ℂ) (hz : 1 / 2 ≤ z.re) :
      ‖P.correction E i.1 i.2 z‖ ≤ (i.2 : ℝ) ^ (8 : ℝ) := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact correction_norm_le_of_oneHalf_le P E z hz hi
  by_cases hs' : (1 / 2 : ℝ) ≤ s.re
  · exact (hr s hs').trans (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
  have hreflect : (1 / 2 : ℝ) ≤ (1 - s).re := by
    rw [Complex.sub_re, Complex.one_re]
    linarith
  rw [P.correction_functionalEquation E i.1 (Nat.ne_of_gt hi.2.1), norm_mul,
    ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm]
  have hexp : (2 * (1 - 2 * s) : ℂ).re = 2 - 4 * s.re := by
    simp [Complex.mul_re, Complex.sub_re]
    ring
  rw [hexp]
  calc
    _ ≤ (i.2 : ℝ) ^ (2 - 4 * s.re) * (i.2 : ℝ) ^ (8 : ℝ) :=
      mul_le_mul_of_nonneg_left (hr _ hreflect) (Real.rpow_nonneg hm.le _)
    _ = (i.2 : ℝ) ^ (2 - 4 * s.re + 8) := (Real.rpow_add hm _ _).symm
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)

/-- The normal-convergence majorant for the s-first expansion on a bounded
real-part strip, reduced to compact bounds for the incomplete elliptic twists. -/
theorem initialSeries_normalConvergence_of_re_lower {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {U : Set ℂ} {A C ρ σ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hU : ∀ s ∈ U, -A ≤ s.re)
    (hL : ∀ s ∈ U, ∀ d, TwistAdmissible (I.conductor E) d →
      ‖P.incompleteL E d s‖ ≤ C * (d.natAbs : ℝ) ^ ρ)
    (hσ : 6 + 2 * A ≤ σ) (hρ : ρ + 1 < σ) :
    ∃ F : ℤ × ℕ → ℝ, Summable F ∧ ∀ i s, s ∈ U → ∀ w : ℂ, σ ≤ w.re →
      ‖P.term E s w i‖ ≤ F i := by
  classical
  let b : ℤ → ℝ := fun d => C * (d.natAbs : ℝ) ^ (ρ - σ)
  let c : ℕ → ℝ := fun m => 1 / (m : ℝ) ^ (2 : ℕ)
  have hcast (d : ℤ) : (d.natAbs : ℝ) = |(d : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb : Summable b := by
    have h := (Real.summable_abs_int_rpow (b := σ - ρ) (by linarith)).mul_left C
    simpa only [b, hcast, neg_sub] using h
  have hc : Summable c := Real.summable_one_div_nat_pow.mpr (by decide)
  refine ⟨fun i => b i.1 * c i.2, hb.mul_of_nonneg hc (fun _ => by dsimp [b]; positivity)
    (fun _ => by dsimp [c]; positivity), fun i s hs w hw => ?_⟩
  by_cases hi : SeriesIndex (I.conductor E) i
  · let d : ℝ := i.1.natAbs
    let m : ℝ := i.2
    have hd1 : 1 ≤ d := by
      dsimp [d]
      exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hi.1.1)
    have hm1 : 1 ≤ m := by
      dsimp [m]
      exact_mod_cast (show 1 ≤ i.2 from hi.2.1)
    have hd : 0 < d := zero_lt_one.trans_le hd1
    have hm : 0 < m := zero_lt_one.trans_le hm1
    have hM : m ^ (10 + 4 * A) * m ^ (2 : ℕ) ≤ (m ^ (2 : ℕ)) ^ w.re := by
      have hpow : (m ^ (2 : ℕ)) ^ w.re = m ^ (2 * w.re) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_mul hm.le,
          Real.rpow_natCast]
      rw [hpow, ← Real.rpow_natCast, ← Real.rpow_add hm]
      exact Real.rpow_le_rpow_of_exponent_le hm1 (by push_cast; linarith)
    have hd_pow := Real.rpow_le_rpow_of_exponent_le hd1 hw
    have hP := correction_norm_le_of_re_lower P E hA (hU s hs) hi
    unfold DirichletInputs.term
    rw [ite_eq_left hi, norm_div, norm_mul]
    have hbase : ((i.1.natAbs * i.2 ^ (2 : ℕ) : ℕ) : ℂ) =
        ((d * m ^ (2 : ℕ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hbase, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Real.mul_rpow hd.le (by positivity)]
    calc
      _ ≤ (C * d ^ ρ * m ^ (10 + 4 * A)) / (d ^ w.re * (m ^ (2 : ℕ)) ^ w.re) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (hL s hs _ hi.1) hP (norm_nonneg _) (by positivity))
          (by positivity)
      _ ≤ (C * d ^ ρ * m ^ (10 + 4 * A)) /
          (d ^ σ * (m ^ (10 + 4 * A) * m ^ (2 : ℕ))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul hd_pow hM (by positivity) (by positivity))
      _ = _ := by
        change _ = (C * d ^ (ρ - σ)) * (1 / m ^ (2 : ℕ))
        rw [Real.rpow_sub hd]
        field_simp [ne_of_gt hm, ne_of_gt (Real.rpow_pos_of_pos hd σ),
          ne_of_gt (Real.rpow_pos_of_pos hm (10 + 4 * A))]
  · simp only [DirichletInputs.term, ite_eq_right hi, norm_zero]
    dsimp [b, c]
    positivity

namespace DirichletSide

/-- The actual product of the correction polynomials has polynomial growth
in the Dirichlet index on every vertical strip in its argument. -/
theorem norm_wCorrection_le {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) {A : ℝ} (hA : 0 ≤ A) {n : ℕ} (hn : n ≠ 0)
    (hα : ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1) (hβ : ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {w : ℂ} (hw : -A ≤ w.re) :
    ‖wCorrection α β ψ n w‖ ≤ (n : ℝ) ^ (4 * A + 15) := by
  unfold wCorrection
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_).trans_eq
    (net_exponent_product hn _)
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have he : ‖sectorSign ψ n p‖ ≤ 1 := by
    unfold sectorSign
    rw [norm_mul]
    have hJ : ‖(jacobiSym (p : ℤ) (n / p ^ n.factorization p) : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (p : ℤ) (n / p ^ n.factorization p) with h | h | h <;>
        rw [h] <;> norm_num
    exact (mul_le_mul (ψ.norm_le_one _) hJ (norm_nonneg _) zero_le_one).trans_eq (by norm_num)
  exact norm_uCoeff_cpow_le hprime (hα p hp) (hβ p hp) he hA hw
    (hprime.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp))

/-- The correction product is entire, using its finite polynomial realization. -/
theorem wCorrection_entire {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (n : ℕ) :
    Differentiable ℂ (wCorrection α β ψ n) := by
  unfold wCorrection
  simp_rw [← eval_uPolynomial]
  apply Differentiable.fun_finsetProd
  intro p hp
  have hd : Differentiable ℂ (fun w : ℂ => sectorSign ψ n p * (p : ℂ) ^ (-w)) := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
    exact (differentiable_neg.const_cpow (Or.inl hp')).const_mul _
  let P := uPolynomial (p : ℂ) (α p) (β p) (n.factorization p)
  change Differentiable ℂ (fun w => P.eval (sectorSign ψ n p * (p : ℂ) ^ (-w)))
  exact (Polynomial.differentiable P).comp hd

/-- The pole-cleared summand in the expansion (2.10), vanishing at index zero. -/
def regularizedWRow {m q : ℕ} [NeZero q] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (c : ℂ) (n : ℕ) (s w : ℂ) : ℂ :=
  if n = 0 then 0 else c * regularizedIncompleteL χ S w * wCorrection α β ψ n w * (n : ℂ) ^ (-s)

theorem regularizedWRow_eq {m q : ℕ} [NeZero q] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (c : ℂ) {n : ℕ} (hn : n ≠ 0) (s : ℂ) {w : ℂ} (hw : w ≠ 1) :
    regularizedWRow α β ψ χ S c n s w = (w - 1) * wSectorTerm α β ψ χ S c n s w := by
  simp only [regularizedWRow, ite_eq_right hn, regularizedIncompleteL_apply_of_ne_one _ _ hw,
    wSectorTerm]
  ring

theorem regularizedWRow_entire {m q : ℕ} [NeZero m] [NeZero q] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (χ : DirichletCharacter ℂ q) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (c : ℂ) (n : ℕ) (s : ℂ) :
    Differentiable ℂ (regularizedWRow α β ψ χ S c n s) := by
  unfold regularizedWRow
  by_cases hn : n = 0
  · simp only [hn, ite_true]
    fun_prop
  · simp only [ite_eq_right hn]
    exact (((regularizedIncompleteL_entire χ S hS).const_mul c).mul
      (wCorrection_entire α β ψ n)).mul_const _

/-- Summable majorant for the pole-cleared (2.10) on a right tube, given only
the compact conductor bound for the one-variable Dirichlet L-functions.
The correction polynomial majorant is proved above. Cuts on the outer
index are allowed through the coefficient c, which may be zero. -/
theorem regularizedWRow_normalConvergence_of_support {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n)) (S : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {A C ρ B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : ρ + (4 * A + 15) + 2 ≤ B)
    (K : Set ℂ) (hK : ∀ w ∈ K, -A ≤ w.re)
    (hL : ∀ n, n ≠ 0 → c n ≠ 0 → ∀ w ∈ K,
      ‖@regularizedIncompleteL (q n) (hq n) (χ n) S w‖ ≤ C * (n : ℝ) ^ ρ) :
    ∃ majorant : ℕ → ℝ, Summable majorant ∧ ∀ n (s w : ℂ), B ≤ s.re → w ∈ K →
      ‖@regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w‖ ≤ majorant n := by
  let F : ℕ → ℝ := fun n => C * (1 / (n : ℝ) ^ (2 : ℕ))
  have hF : Summable F := (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left C
  refine ⟨F, hF, fun n s w hs hw => ?_⟩
  by_cases hn : n = 0
  · simp [regularizedWRow, hn, F]
  by_cases hcn : c n = 0
  · simp only [regularizedWRow, ite_eq_right hn, hcn, zero_mul, norm_zero, F]
    positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hnpos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  simp only [regularizedWRow, ite_eq_right hn, norm_mul]
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.neg_re]
  have hC' := norm_wCorrection_le α β ψ hA hn (hα n hcn) (hβ n hcn) (hK w hw)
  calc
    _ ≤ (C * (n : ℝ) ^ ρ * (n : ℝ) ^ (4 * A + 15)) * (n : ℝ) ^ (-s.re) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      refine mul_le_mul ?_ hC' (norm_nonneg _) (by positivity)
      exact (mul_le_mul (hc n) (hL n hn hcn w hw) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    _ = C * (n : ℝ) ^ (ρ + (4 * A + 15) - s.re) := by
      rw [mul_assoc C, mul_assoc C, ← Real.rpow_add hnpos, ← Real.rpow_add hnpos, sub_eq_add_neg]
    _ ≤ F n := by
      dsimp [F]
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hnpos.le]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)) hC

theorem regularizedWRow_normalConvergence {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n)) (S : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {A C ρ B : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hB : ρ + (4 * A + 15) + 2 ≤ B)
    (K : Set ℂ) (hK : ∀ w ∈ K, -A ≤ w.re)
    (hL : ∀ n, n ≠ 0 → ∀ w ∈ K,
      ‖@regularizedIncompleteL (q n) (hq n) (χ n) S w‖ ≤ C * (n : ℝ) ^ ρ) :
    ∃ majorant : ℕ → ℝ, Summable majorant ∧ ∀ n (s w : ℂ), B ≤ s.re → w ∈ K →
      ‖@regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w‖ ≤ majorant n :=
  regularizedWRow_normalConvergence_of_support α β ψ q hq χ S c hc hα hβ hA hC hB K hK
    (fun n hn _ => hL n hn)

/-- On an open patch of a bounded real-part strip where the compact arithmetic
bound is available, the pole-cleared (2.10) really is holomorphic in w. -/
theorem regularizedWRow_tsum_differentiableOn {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n)) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {A C ρ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    {U : Set ℂ} (hU : IsOpen U) (hK : ∀ w ∈ U, -A ≤ w.re)
    (hL : ∀ n, n ≠ 0 → ∀ w ∈ U,
      ‖@regularizedIncompleteL (q n) (hq n) (χ n) S w‖ ≤ C * (n : ℝ) ^ ρ)
    {s : ℂ} (hs : ρ + (4 * A + 15) + 2 ≤ s.re) :
    DifferentiableOn ℂ (fun w => ∑' n : ℕ,
      @regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w) U := by
  obtain ⟨F, hF, hb⟩ := regularizedWRow_normalConvergence α β ψ q hq χ S c hc hα hβ
    hA hC hs U hK hL
  exact Complex.differentiableOn_tsum_of_summable_norm hF
    (fun n => (@regularizedWRow_entire m (q n) _ (hq n) α β ψ (χ n) S hS (c n) n s).differentiableOn)
    hU (fun n w hw => hb n s w le_rfl hw)


/-- An actual incomplete Dirichlet L-function is bounded on the whole
half-plane Re(w) ≥ 2, independently of the character and its level. -/
theorem norm_incompleteL_le_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {w : ℂ} (hw : 2 ≤ w.re) :
    ‖incompleteL χ S w‖ ≤ (∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℕ)) * (2 : ℝ) ^ S.card := by
  let F : ℕ → ℝ := fun n => 1 / (n : ℝ) ^ (2 : ℕ)
  have hF : Summable F := Real.summable_one_div_nat_pow.mpr (by decide)
  have hterm (n : ℕ) : ‖LSeries.term (fun n : ℕ => χ (n : ZMod q)) w n‖ ≤ F n := by
    apply (LSeries.norm_term_le_of_re_le_re _ (s := (2 : ℂ)) (by simpa using hw) n).trans
    by_cases hn : n = 0
    · subst n
      simp [F]
    rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.re_ofNat,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hF
  have hL : ‖DirichletCharacter.LFunction χ w‖ ≤ ∑' n, F n := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by linarith), LSeries]
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hF)
  have hE : ‖omittedEuler χ S w‖ ≤ (2 : ℝ) ^ S.card := by
    unfold omittedEuler
    rw [norm_prod, ← Finset.prod_const]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro p hp
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
    have hpow : ‖(p : ℂ) ^ (-w)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp'), Complex.neg_re,
        ← Real.rpow_zero (p : ℝ)]
      apply Real.rpow_le_rpow_of_exponent_le hp'
      linarith
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖χ (p : ZMod q) * (p : ℂ) ^ (-w)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [norm_one, norm_mul]
        have hm : ‖χ (p : ZMod q)‖ * ‖(p : ℂ) ^ (-w)‖ ≤ 1 := by
          exact (mul_le_mul (χ.norm_le_one _) hpow (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
        linarith
  unfold incompleteL
  rw [norm_mul]
  exact mul_le_mul hL hE (norm_nonneg _) (tsum_nonneg fun _ => by positivity)

/-- Genuine normal convergence on any bounded portion of Re(w) ≥ 2. No
analytic assumption on the individual character family is needed here. -/
theorem regularizedWRow_normalConvergence_right {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n)) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ F : ℕ → ℝ, Summable F ∧ ∀ n (s w : ℂ), 17 ≤ s.re → 2 ≤ w.re → ‖w‖ ≤ T →
      ‖@regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w‖ ≤ F n := by
  let C := (T + 1) * ((∑' n : ℕ, 1 / (n : ℝ) ^ (2 : ℕ)) * (2 : ℝ) ^ S.card)
  let K : Set ℂ := {w | 2 ≤ w.re ∧ ‖w‖ ≤ T}
  have hC : 0 ≤ C := by positivity
  have hlocal (n : ℕ) (w : ℂ) (hw : w ∈ K) :
      ‖@regularizedIncompleteL (q n) (hq n) (χ n) S w‖ ≤ C := by
    let _ := hq n
    have hw1 : w ≠ 1 := by
      intro h
      have := hw.1
      norm_num [h] at this
    rw [regularizedIncompleteL_apply_of_ne_one _ _ hw1, norm_mul]
    exact mul_le_mul ((norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add hw.2 le_rfl))
      (norm_incompleteL_le_right (χ n) S hS hw.1) (norm_nonneg _) (by positivity)
  obtain ⟨F, hF, hmain⟩ := regularizedWRow_normalConvergence α β ψ q hq χ S c hc hα hβ
    (A := 0) (C := C) (ρ := 0) (B := 17) (le_refl _) hC (by norm_num) K
    (fun w hw => by have := hw.1; linarith)
    (fun n _ w hw => by simpa only [Real.rpow_zero, mul_one] using hlocal n w hw)
  exact ⟨F, hF, fun n s w hs hw hwt => hmain n s w hs ⟨hw, hwt⟩⟩

open Complex Filter Set HurwitzZeta
open scoped Topology

private def hurwitzTail (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  (((n : ℝ) + 1 + a : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)

private theorem norm_hurwitzTail_le {a δ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (n : ℕ) {s : ℂ} (hs : δ ≤ s.re) :
    ‖hurwitzTail a n s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-(1 + δ)) := by
  let x : ℝ := (n : ℝ) + 1
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs; linarith
  have hneg : -s ≠ 0 := neg_ne_zero.mpr hs0
  let f : ℝ → ℂ := fun y => (y : ℂ) ^ (-s)
  have hd (y : ℝ) (hy : y ∈ Icc x (x + a)) :
      HasDerivWithinAt f ((-s) * (y : ℂ) ^ (-s - 1)) (Icc x (x + a)) y :=
    (hasDerivAt_ofReal_cpow_const
      (ne_of_gt (zero_lt_one.trans_le (hx.trans hy.1))) hneg).hasDerivWithinAt
  have hnorm (y : ℝ) (hy : y ∈ Ico x (x + a)) :
      ‖(-s) * (y : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * x ^ (-(1 + δ)) := by
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le (hx.trans hy.1)),
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    exact (Real.rpow_le_rpow_of_exponent_le (hx.trans hy.1) (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hy.1 (by linarith))
  have hb := norm_image_sub_le_of_norm_deriv_le_segment' hd hnorm (x + a)
    (right_mem_Icc.mpr (le_add_of_nonneg_right ha.1))
  have hxa : x + a - x = a := by ring
  rw [hxa] at hb
  exact hb.trans (mul_le_of_le_one_right (by positivity) ha.2)

private theorem summable_hurwitzMajorant (T δ : ℝ) (hδ : 0 < δ) :
    Summable (fun n : ℕ => T * ((n : ℝ) + 1) ^ (-(1 + δ))) := by
  have h := ((Real.summable_one_div_nat_rpow (p := 1 + δ)).mpr (by linarith)).mul_left T
  have hshift := (summable_nat_add_iff 1).2 h
  refine hshift.congr (fun n => ?_)
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]

private theorem differentiableOn_hurwitzTail_tsum {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun s => ∑' n, hurwitzTail a n s) {z | 0 < z.re} := by
  intro s hs
  let δ := s.re / 2
  let T := ‖s‖ + 1
  let U : Set ℂ := {z | δ < z.re ∧ ‖z‖ < T}
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos hs
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := by
    change s.re / 2 < s.re ∧ ‖s‖ < ‖s‖ + 1
    exact ⟨half_lt_self hs, by linarith⟩
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableOn.differentiableAt _ (hU.mem_nhds hsU)
  refine Complex.differentiableOn_tsum_of_summable_norm (summable_hurwitzMajorant T δ hδ) ?_ hU ?_
  · intro n
    apply Differentiable.differentiableOn
    have hn1 : 0 < (n : ℝ) + 1 := by positivity
    have hn2 : 0 < (n : ℝ) + 1 + a := by linarith [ha.1]
    unfold hurwitzTail
    exact (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hn2.ne'))).sub
      (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hn1.ne')))
  · intro n z hz
    exact (norm_hurwitzTail_le ha hδ n hz.1.le).trans
      (mul_le_mul_of_nonneg_right hz.2.le (by positivity))

private theorem hurwitzDifference_eq {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha0 : a ≠ 0)
    {s : ℂ} (hs : 0 < s.re) :
    hurwitzZeta a s - hurwitzZeta 0 s = (a : ℂ) ^ (-s) + ∑' n, hurwitzTail a n s := by
  let U : Set ℂ := {z | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUC : Convex ℝ U := by
    change Convex ℝ (Complex.re ⁻¹' Ioi 0)
    exact (convex_Ioi (0 : ℝ)).linear_preimage Complex.reCLM.toLinearMap
  have href (z : ℂ) (hz : 1 < z.re) :
      hurwitzZeta a z - hurwitzZeta 0 z = (a : ℂ) ^ (-z) + ∑' n, hurwitzTail a n z := by
    have h0 : HasSum (fun n : ℕ => 1 / (n : ℂ) ^ z) (hurwitzZeta 0 z) := by
      simpa using (hasSum_hurwitzZeta_of_one_lt_re (a := 0) (by simp) hz)
    have hA := (hasSum_hurwitzZeta_of_one_lt_re ha hz)
    have htailA := (summable_nat_add_iff 1).2 hA.summable
    have htail0 := (summable_nat_add_iff 1).2 h0.summable
    have ht : (∑' n, hurwitzTail a n z) =
        (∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) + (a : ℂ)) ^ z) -
          (∑' n : ℕ, 1 / ((n + 1 : ℕ) : ℂ) ^ z) := by
      rw [← htailA.tsum_sub (by simpa using htail0)]
      congr 1
      ext n
      simp [hurwitzTail, cpow_neg, one_div]
    rw [← hA.tsum_eq, ← h0.tsum_eq, hA.summable.tsum_eq_zero_add, h0.summable.tsum_eq_zero_add, ht]
    have hz0 : z ≠ 0 := by intro h; norm_num [h] at hz
    simp [cpow_neg, one_div, hz0]
    ring
  have hleft : AnalyticOnNhd ℂ (fun z => hurwitzZeta a z - hurwitzZeta 0 z) U :=
    (differentiable_hurwitzZeta_sub_hurwitzZeta (a : UnitAddCircle) 0).differentiableOn.analyticOnNhd hU
  have hright : AnalyticOnNhd ℂ (fun z => (a : ℂ) ^ (-z) + ∑' n, hurwitzTail a n z) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ha0))).differentiableOn.add
      (differentiableOn_hurwitzTail_tsum ha)
  have htwo : (2 : ℂ) ∈ U := by norm_num [U]
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hleft hright hUC.isPreconnected htwo ?_ hs
  have hneighborhood : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  exact eventually_of_mem hneighborhood (fun z hz => href z hz)

private theorem norm_hurwitzDifference {a δ : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (ha0 : a ≠ 0)
    (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) :
    ‖hurwitzZeta a s - hurwitzZeta 0 s‖ ≤
      a ^ (-s.re) + ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + δ)) := by
  rw [hurwitzDifference_eq ha ha0 (hδ.trans_le hs)]
  have ha' : 0 < a := lt_of_le_of_ne ha.1 ha0.symm
  have hT := summable_hurwitzMajorant ‖s‖ δ hδ
  have hm := fun n => norm_hurwitzTail_le ha hδ n hs
  have hsum := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hm hT
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos ha', Complex.neg_re]
  · exact ((norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hm hT)).trans_eq
      tsum_mul_left


/-- For nontrivial characters the zero average cancels the shared Hurwitz pole.
The remainder is bounded polynomially in the level on a compact right patch. -/
theorem norm_dirichletL_le_rightCompact {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {δ T V : ℝ} (hδ : 0 < δ) (hT : 0 ≤ T) (hV : 0 ≤ V)
    {s : ℂ} (hs : δ ≤ s.re) (hsT : ‖s‖ ≤ T) (hsV : s.re ≤ V) :
    ‖DirichletCharacter.LFunction χ s‖ ≤
      (1 + T * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + δ))) * (q : ℝ) ^ (V + 1) := by
  let B := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + δ))
  have hB : 0 ≤ B := by positivity
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hqT : 1 ≤ (q : ℝ) ^ V := Real.one_le_rpow hq1 hV
  have hterm (j : ZMod q) :
      ‖χ j * (hurwitzZeta (ZMod.toAddCircle j) s - hurwitzZeta 0 s)‖ ≤
        (1 + T * B) * (q : ℝ) ^ V := by
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one j)).trans
    rw [ZMod.toAddCircle_apply]
    let a := (j.val : ℝ) / q
    by_cases ha0 : a = 0
    · change ‖hurwitzZeta (a : UnitAddCircle) s - hurwitzZeta 0 s‖ ≤ _
      rw [show (a : UnitAddCircle) = 0 by simpa only [ha0] using (AddCircle.coe_zero (p := (1 : ℝ))), sub_self, norm_zero]
      positivity
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨by positivity,
      (div_le_one hq).2 (by exact_mod_cast (ZMod.val_lt j).le)⟩
    have hj : (j.val : ℝ) ≠ 0 := by
      intro h
      exact ha0 (by simp [a, h])
    have ha : 1 / (q : ℝ) ≤ a := by
      apply div_le_div_of_nonneg_right _ hq.le
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hj)
    have hpow : a ^ (-s.re) ≤ (q : ℝ) ^ V := by
      calc
        _ ≤ (1 / (q : ℝ)) ^ (-s.re) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) ha (by linarith)
        _ = (q : ℝ) ^ s.re := by rw [one_div, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, neg_neg]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1
          hsV
    calc
      _ ≤ a ^ (-s.re) + ‖s‖ * B := norm_hurwitzDifference ha1 ha0 hδ hs
      _ ≤ (q : ℝ) ^ V + T * B := add_le_add hpow (mul_le_mul_of_nonneg_right hsT hB)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hT hB) (sub_nonneg.mpr hqT)]
  have hsum :
      (∑ j : ZMod q, χ j * hurwitzZeta (ZMod.toAddCircle j) s) =
        ∑ j : ZMod q, χ j * (hurwitzZeta (ZMod.toAddCircle j) s - hurwitzZeta 0 s) := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, χ.sum_eq_zero_of_ne_one hχ, zero_mul, sub_zero]
  have hlevel : ‖(q : ℂ) ^ (-s)‖ ≤ 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re,
      ← Real.rpow_zero (q : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  rw [DirichletCharacter.LFunction, ZMod.LFunction, hsum, norm_mul]
  calc
    _ ≤ ‖∑ j : ZMod q, χ j * (hurwitzZeta (ZMod.toAddCircle j) s - hurwitzZeta 0 s)‖ :=
      mul_le_of_le_one_left (norm_nonneg _) hlevel
    _ ≤ ∑ j : ZMod q, (1 + T * B) * (q : ℝ) ^ V :=
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => hterm j)
    _ = _ := by
      simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul, Real.rpow_add hq, Real.rpow_one]
      ring


private theorem differentiableAt_gammaReal_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Gammaℝ z := by
  unfold Gammaℝ
  refine ((differentiableAt_id.neg.div_const _).const_cpow (Or.inl ?_)).mul ?_
  · exact ofReal_ne_zero.mpr Real.pi_ne_zero
  · have hp : 0 < (z / 2).re := by rw [div_ofNat_re]; positivity
    refine (differentiableAt_Gamma _ fun n h => ?_).comp z (differentiableAt_id.div_const _)
    have heq := congrArg Complex.re h
    rw [neg_re, natCast_re] at heq
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem exists_gammaRatio_bound (T : ℝ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (s : ℂ),
      ‖s‖ ≤ T → s.re ≤ 1 / 2 → ‖gammaRatio χ s‖ ≤ G := by
  let K : Set ℂ := Metric.closedBall 0 T ∩ Complex.re ⁻¹' Iic (1 / 2)
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_Iic.preimage Complex.continuous_re)
  let f := fun (a : ℂ) (s : ℂ) => Gammaℝ (1 - s + a) * (Gammaℝ (s + a))⁻¹
  have hc (a : ℂ) (ha : 0 ≤ a.re) : ContinuousOn (fun s => ‖f a s‖) K := by
    apply ContinuousOn.norm
    intro s hs
    have hreal : 0 < (1 - s + a).re := by
      have hs' : s.re ≤ 1 / 2 := hs.2
      simp only [add_re, sub_re, one_re]
      linarith
    have href : DifferentiableAt ℂ (fun z : ℂ => 1 - z + a) s :=
      ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).add_const _
    have hi : DifferentiableAt ℂ (fun z : ℂ => (Gammaℝ (z + a))⁻¹) s :=
      (differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)) s
    have hgFrom : DifferentiableAt ℂ Gammaℝ (1 - s + a) :=
      differentiableAt_gammaReal_of_re_pos hreal
    have hg := hgFrom.comp s href
    have hd : DifferentiableAt ℂ (f a) s := by
      simpa only [f, Function.comp_apply] using hg.fun_mul hi
    exact hd.continuousAt.continuousWithinAt
  obtain ⟨G₀, hG₀⟩ := hK.bddAbove_image (hc 0 (by simp))
  obtain ⟨G₁, hG₁⟩ := hK.bddAbove_image (hc 1 (by simp))
  refine ⟨max 1 (max G₀ G₁), le_max_left _ _, fun q χ s hs hre => ?_⟩
  have hsK : s ∈ K := ⟨by simpa [Metric.mem_closedBall] using hs, hre⟩
  rcases χ.even_or_odd with h | h
  · have hgs : ‖f 0 s‖ ≤ G₀ := hG₀ ⟨s, hsK, rfl⟩
    exact (show ‖gammaRatio χ s‖ ≤ G₀ by
      simpa [gammaRatio, h.gammaFactor_def, f, div_eq_mul_inv] using hgs).trans
        ((le_max_left G₀ G₁).trans (le_max_right _ _))
  · have hgs : ‖f 1 s‖ ≤ G₁ := hG₁ ⟨s, hsK, rfl⟩
    exact (show ‖gammaRatio χ s‖ ≤ G₁ by
      simpa [gammaRatio, h.gammaFactor_def, f, div_eq_mul_inv] using hgs).trans
        ((le_max_right G₀ G₁).trans (le_max_right _ _))

private theorem dirichletL_reflect_left {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) (hquad : χ.IsQuadratic) (hnon : χ ≠ 1) {s : ℂ}
    (hs : s.re ≤ 1 / 2) :
    DirichletCharacter.LFunction χ s =
      (q : ℂ) ^ ((1 / 2 : ℂ) - s) * DirichletCharacter.rootNumber χ *
        gammaRatio χ s * DirichletCharacter.LFunction χ (1 - s) := by
  have hq : q ≠ 1 := fun h => hnon (DirichletCharacter.level_one' χ h)
  have hdual : χ⁻¹ = χ := inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hquad.sq_eq_one)
  have hpos : 0 < (1 - s).re := by rw [sub_re, one_re]; linarith
  have hgamma := gammaFactor_ne_zero_of_re_pos χ hpos
  have hdone : DirichletCharacter.completedLFunction χ (1 - s) =
      DirichletCharacter.LFunction χ (1 - s) * DirichletCharacter.gammaFactor χ (1 - s) :=
    ((eq_div_iff hgamma).mp
      (DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (Or.inr hq))).symm
  have hFE := hχ.completedLFunction_one_sub (1 - s)
  rw [sub_sub_cancel, hdual, hdone, show 1 - s - 1 / 2 = (1 / 2 : ℂ) - s by ring] at hFE
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ _ (Or.inr hq), hFE, gammaRatio]
  ring

/-- Primitive nontrivial quadratic Dirichlet L-functions have polynomial
level growth on all compact pieces of a vertical strip. The exponent is
independent of the imaginary extent of the compact piece. -/
theorem norm_dirichletL_le_compactStrip {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 → ∀ (s : ℂ), ‖s‖ ≤ T → |s.re| ≤ A →
      ‖DirichletCharacter.LFunction χ s‖ ≤ C * (q : ℝ) ^ (2 * A + 3) := by
  obtain ⟨G, hG, hgamma⟩ := exists_gammaRatio_bound T
  let D := 1 + (T + 1) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + (1 / 2 : ℝ)))
  have hD : 0 ≤ D := by positivity
  refine ⟨G * D, by positivity, fun q inst χ hprim hquad hnon s hs habs => ?_⟩
  let _ := inst
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hrep (z : ℂ) (hre : 1 / 2 ≤ z.re) (hz : ‖z‖ ≤ T + 1) (hzb : z.re ≤ A + 1) :
      ‖DirichletCharacter.LFunction χ z‖ ≤ D * (q : ℝ) ^ (A + 2) := by
    have h := norm_dirichletL_le_rightCompact χ hnon (δ := 1 / 2) (T := T + 1)
      (V := A + 1) (by norm_num) (by positivity) (by positivity) hre hz hzb
    simpa only [D, show A + 1 + 1 = A + 2 by ring] using h
  obtain ⟨hslow, hsupper⟩ := abs_le.mp habs
  by_cases h : (1 / 2 : ℝ) ≤ s.re
  · calc
      _ ≤ D * (q : ℝ) ^ (A + 2) := hrep s h (by linarith) (by linarith)
      _ ≤ G * D * (q : ℝ) ^ (2 * A + 3) := by
        exact mul_le_mul (by nlinarith) (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
          (by positivity) (by positivity)
  have hl : s.re ≤ 1 / 2 := (le_of_not_ge h)
  have hre : 1 / 2 ≤ (1 - s).re := by rw [sub_re, one_re]; linarith
  have hnorm : ‖1 - s‖ ≤ T + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hzb : (1 - s).re ≤ A + 1 := by rw [sub_re, one_re]; linarith
  have hexp : ‖(q : ℂ) ^ ((1 / 2 : ℂ) - s)‖ ≤ (q : ℝ) ^ (A + 1) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq, sub_re]
    apply Real.rpow_le_rpow_of_exponent_le hq1
    norm_num [Complex.div_ofNat_re]
    linarith
  rw [dirichletL_reflect_left χ hprim hquad hnon hl, norm_mul, norm_mul, norm_mul,
    DirichletCharacter.norm_rootNumber hprim, mul_one]
  calc
    _ ≤ ((q : ℝ) ^ (A + 1) * G) * (D * (q : ℝ) ^ (A + 2)) := by
      exact mul_le_mul (mul_le_mul hexp (hgamma q χ s hs hl) (norm_nonneg _) (by positivity))
        (hrep _ hre hnorm hzb) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show 2 * A + 3 = (A + 1) + (A + 2) by ring, Real.rpow_add hq (A + 1) (A + 2)]
      ring


private theorem norm_omittedEuler_le_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {A : ℝ} {s : ℂ} (hs : -A ≤ s.re) :
    ‖omittedEuler χ S s‖ ≤ ∏ p ∈ S, (1 + (p : ℝ) ^ A) := by
  unfold omittedEuler
  rw [norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
  have hpow : ‖(p : ℂ) ^ (-s)‖ ≤ (p : ℝ) ^ A := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le hp1), neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖χ (p : ZMod q) * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [norm_one, norm_mul]
      apply add_le_add le_rfl
      exact (mul_le_mul (χ.norm_le_one _) hpow (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- Uniform polynomial conductor growth of the actual pole-cleared,
Euler-truncated primitive quadratic Dirichlet L-functions on compact
portions of vertical strips. -/
theorem regularizedIncompleteL_compactStrip (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {A T : ℝ} (hA : 0 ≤ A) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → ∀ (s : ℂ), ‖s‖ ≤ T → |s.re| ≤ A →
      ‖regularizedIncompleteL χ S s‖ ≤ C * (q : ℝ) ^ (2 * A + 3) := by
  obtain ⟨C, hC, hbound⟩ := norm_dirichletL_le_compactStrip hA hT
  let K : Set ℂ := Metric.closedBall 0 T
  have hK : IsCompact K := isCompact_closedBall _ _
  have hc : Continuous (fun s => ‖regularizedIncompleteL (1 : DirichletCharacter ℂ 1) S s‖) :=
    (regularizedIncompleteL_entire _ _ hS).continuous.norm
  obtain ⟨J, hJ⟩ := hK.bddAbove_image hc.continuousOn
  let P := ∏ p ∈ S, (1 + (p : ℝ) ^ A)
  have hP : 0 ≤ P := by positivity
  refine ⟨max 0 J + (T + 1) * C * P, by positivity,
    fun q inst χ hprim hquad s hs habs => ?_⟩
  let _ := inst
  by_cases hχ : χ = 1
  · have he : q = 1 := hprim.symm.trans ((χ.eq_one_iff_conductor_eq_one).mp hχ)
    subst q
    rw [hχ, Nat.cast_one, Real.one_rpow, mul_one]
    have hsK : s ∈ K := by simpa [K, Metric.mem_closedBall] using hs
    have hprod : 0 ≤ (T + 1) * C * P := by positivity
    exact (hJ ⟨s, hsK, rfl⟩).trans ((le_max_right (0 : ℝ) J).trans
      (le_add_of_nonneg_right hprod))
  have hfactor : ‖s - 1‖ ≤ T + 1 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  simp only [regularizedIncompleteL, ite_eq_right hχ, norm_mul]
  calc
    _ ≤ (T + 1) * (C * (q : ℝ) ^ (2 * A + 3)) * P := by
      exact mul_le_mul (mul_le_mul hfactor (hbound q χ hprim hquad hχ s hs habs)
        (norm_nonneg _) (by positivity))
        (norm_omittedEuler_le_strip χ S hS (abs_le.mp habs).1) (norm_nonneg _) (by positivity)
    _ = ((T + 1) * C * P) * (q : ℝ) ^ (2 * A + 3) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_add_of_nonneg_left (le_max_left _ _)

/-- Lemma 2.1's n-summands converge normally on compact sets of w in a
right tube. For q(n)=Q times the squarefree part, the hypothesis on q follows
from divisibility. The right boundary depends only on A. -/
theorem regularizedWRow_normalConvergence_compactStrip_of_support {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hprim : ∀ n, n ≠ 0 → c n ≠ 0 → (χ n).IsPrimitive)
    (hquad : ∀ n, n ≠ 0 → c n ≠ 0 → (χ n).IsQuadratic)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {Q A T : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hlevel : ∀ n, n ≠ 0 → (q n : ℝ) ≤ Q * (n : ℝ)) :
    ∃ F : ℕ → ℝ, Summable F ∧ ∀ n (s w : ℂ), 6 * A + 20 ≤ s.re → ‖w‖ ≤ T → |w.re| ≤ A →
      ‖@regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w‖ ≤ F n := by
  obtain ⟨C, hC, hL⟩ := regularizedIncompleteL_compactStrip S hS hA hT
  let B := 2 * A + 3
  let K : Set ℂ := {w | ‖w‖ ≤ T ∧ |w.re| ≤ A}
  have hlocal (n : ℕ) (hn : n ≠ 0) (hcn : c n ≠ 0) (w : ℂ) (hw : w ∈ K) :
      ‖@regularizedIncompleteL (q n) (hq n) (χ n) S w‖ ≤ (C * Q ^ B) * (n : ℝ) ^ B := by
    let _ := hq n
    have hB : 0 ≤ B := by dsimp [B]; linarith
    refine (hL (q n) (χ n) (hprim n hn hcn) (hquad n hn hcn) w hw.1 hw.2).trans ?_
    calc
      C * (q n : ℝ) ^ B ≤ C * (Q * (n : ℝ)) ^ B :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (hlevel n hn) hB) hC
      _ = _ := by rw [Real.mul_rpow hQ (by positivity), mul_assoc]
  obtain ⟨F, hF, hb⟩ := regularizedWRow_normalConvergence_of_support α β ψ q hq χ S c hc hα hβ
    hA (C := C * Q ^ B) (ρ := B) (B := 6 * A + 20) (by positivity)
    (by dsimp [B]; linarith) K (fun _ hw => (abs_le.mp hw.2).1) hlocal
  exact ⟨F, hF, fun n s w hs hnorm habs => hb n s w hs ⟨hnorm, habs⟩⟩

theorem regularizedWRow_normalConvergence_compactStrip {m : ℕ} [NeZero m] (α β : ℕ → ℂ)
    (ψ : DirichletCharacter ℂ m) (q : ℕ → ℕ) (hq : ∀ n, NeZero (q n))
    (χ : ∀ n, DirichletCharacter ℂ (q n))
    (hprim : ∀ n, (χ n).IsPrimitive) (hquad : ∀ n, (χ n).IsQuadratic)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℂ) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hα : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n, c n ≠ 0 → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    {Q A T : ℝ} (hQ : 0 ≤ Q) (hA : 0 ≤ A) (hT : 0 ≤ T)
    (hlevel : ∀ n, n ≠ 0 → (q n : ℝ) ≤ Q * (n : ℝ)) :
    ∃ F : ℕ → ℝ, Summable F ∧ ∀ n (s w : ℂ), 6 * A + 20 ≤ s.re → ‖w‖ ≤ T → |w.re| ≤ A →
      ‖@regularizedWRow m (q n) (hq n) α β ψ (χ n) S (c n) n s w‖ ≤ F n :=
  regularizedWRow_normalConvergence_compactStrip_of_support α β ψ q hq χ S hS c hc
    (fun n _ _ => hprim n) (fun n _ _ => hquad n) hα hβ hQ hA hT hlevel

/-- A single polynomial controls the whole vertical strip uniformly over
nontrivial primitive quadratic characters. -/
theorem norm_dirichletL_le_verticalStrip {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 → ∀ s : ℂ, |s.re| ≤ A →
      ‖DirichletCharacter.LFunction χ s‖ ≤ C * (q : ℝ) ^ (2 * A + 3) * (1 + ‖s‖) ^ k := by
  obtain ⟨G, hG, k, hgamma⟩ := gammaRatio_uniform_strip_bound (-A) (by norm_num : (1 / 2 : ℝ) < 1)
  let B := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(1 + (1 / 2 : ℝ)))
  let D := 1 + B
  have hB : 0 ≤ B := by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨G * D, by positivity, k + 1, fun q inst χ hprim hquad hnon s hs => ?_⟩
  let _ := inst
  have hq : 0 < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hrep (z : ℂ) (hre : 1 / 2 ≤ z.re) (hz : ‖z‖ ≤ ‖s‖ + 1) (hzb : z.re ≤ A + 1) :
      ‖DirichletCharacter.LFunction χ z‖ ≤ D * (1 + ‖s‖) * (q : ℝ) ^ (A + 2) := by
    have h := norm_dirichletL_le_rightCompact χ hnon (δ := 1 / 2) (T := ‖s‖ + 1)
      (V := A + 1) (by norm_num) (by positivity) (by positivity) hre hz hzb
    rw [show A + 1 + 1 = A + 2 by ring] at h
    change ‖DirichletCharacter.LFunction χ z‖ ≤ (1 + (‖s‖ + 1) * B) * (q : ℝ) ^ (A + 2) at h
    apply h.trans (mul_le_mul_of_nonneg_right _ (by positivity))
    dsimp [D]
    nlinarith [norm_nonneg s]
  obtain ⟨hsLower, hsUpper⟩ := abs_le.mp hs
  by_cases hr : (1 / 2 : ℝ) ≤ s.re
  · refine (hrep s hr (by linarith) (by linarith)).trans ?_
    have hpow : (1 + ‖s‖) ≤ (1 + ‖s‖) ^ (k + 1) := calc
      _ = (1 + ‖s‖) ^ (1 : ℕ) := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega)
    have hlevel : (q : ℝ) ^ (A + 2) ≤ (q : ℝ) ^ (2 * A + 3) :=
      Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
    calc
      _ = D * (q : ℝ) ^ (A + 2) * (1 + ‖s‖) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul (le_mul_of_one_le_left hD hG) hlevel
        (by positivity) (by positivity)) hpow (by positivity) (by positivity)
  have hleft : s.re ≤ 1 / 2 := le_of_not_ge hr
  have hreal : 1 / 2 ≤ (1 - s).re := by rw [sub_re, one_re]; linarith
  have hnorm : ‖1 - s‖ ≤ ‖s‖ + 1 := (norm_sub_le _ _).trans (by rw [norm_one, add_comm])
  have hrealUpper : (1 - s).re ≤ A + 1 := by rw [sub_re, one_re]; linarith
  have hlevel : ‖(q : ℂ) ^ ((1 / 2 : ℂ) - s)‖ ≤ (q : ℝ) ^ (A + 1) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hq, sub_re, div_ofNat_re, one_re]
    exact Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)
  rw [dirichletL_reflect_left χ hprim hquad hnon hleft, norm_mul, norm_mul, norm_mul,
    DirichletCharacter.norm_rootNumber hprim, mul_one]
  calc
    _ ≤ ((q : ℝ) ^ (A + 1) * (G * (1 + ‖s‖) ^ k)) *
          (D * (1 + ‖s‖) * (q : ℝ) ^ (A + 2)) := by
      exact mul_le_mul (mul_le_mul hlevel (hgamma q χ s ⟨hsLower, hleft⟩) (norm_nonneg _) (by positivity))
        (hrep _ hreal hnorm hrealUpper) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [show 2 * A + 3 = (A + 1) + (A + 2) by ring, Real.rpow_add hq (A + 1) (A + 2), pow_succ]
      ring

/-- The pole-cleared incomplete nonprincipal terms retain the polynomial
bound on the full vertical strip. -/
theorem regularizedIncompleteL_verticalStrip_nonprincipal (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ.IsQuadratic → χ ≠ 1 → ∀ s : ℂ, |s.re| ≤ A →
      ‖regularizedIncompleteL χ S s‖ ≤ C * (q : ℝ) ^ (2 * A + 3) * (1 + ‖s‖) ^ k := by
  obtain ⟨C, hC, k, hbound⟩ := norm_dirichletL_le_verticalStrip hA
  let P := ∏ p ∈ S, (1 + (p : ℝ) ^ A)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  refine ⟨C * P, by positivity, k + 1, fun q inst χ hprim hquad hχ s hs => ?_⟩
  let _ := inst
  have hfactor : ‖s - 1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s (1 : ℂ)
  simp only [regularizedIncompleteL, ite_eq_right hχ, norm_mul]
  calc
    _ ≤ (1 + ‖s‖) * (C * (q : ℝ) ^ (2 * A + 3) * (1 + ‖s‖) ^ k) * P :=
      mul_le_mul (mul_le_mul hfactor (hbound q χ hprim hquad hχ s hs) (norm_nonneg _) (by positivity))
        (norm_omittedEuler_le_strip χ S hS (abs_le.mp hs).1) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_succ]; ring

end DirichletSide

end

end AbcLFunctions
