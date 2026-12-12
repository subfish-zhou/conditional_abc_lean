import AbcLFunctions.QuadraticSieveMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Real.Pi.Bounds

namespace AbcLFunctions
open Finset Set MeasureTheory Filter
noncomputable section

def sieveTerm (E : RationalCurve) (n d : ℕ) : ℂ :=
  rationalUnitaryCoeff E n / (Real.sqrt n : ℝ) * (jacobiSym n d : ℂ)

private theorem exponential_partial_summation (c : ℕ → ℂ) (s : Finset ℕ)
    {q : ℝ} (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => (Real.exp (-q*t) : ℂ) *
      ∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) < t), c n) (Ioi 0) ∧
    (∑ n ∈ s, (Real.exp (-q*n) : ℂ)*c n) = (q:ℂ) *
      ∫ t : ℝ in Ioi 0, (Real.exp (-q*t) : ℂ) * ∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) < t), c n := by
  let f (n : ℕ) := (Ioi (n:ℝ)).indicator (fun t : ℝ => (Real.exp (-q*t) : ℂ) * c n)
  have hf (n : ℕ) : Integrable (f n) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hq) n).ofReal).mul_const _)
  have he (t : ℝ) : (Real.exp (-q*t) : ℂ)* ∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) < t), c n =
      ∑ n ∈ s, f n t := by
    simp only [sum_filter,mul_sum,f,Set.indicator,Set.mem_Ioi]
    apply sum_congr rfl
    intro n _
    split_ifs <;> simp
  simp_rw [he]
  refine ⟨(integrable_finsetSum s fun n _ => hf n).integrableOn, ?_⟩
  rw [integral_finsetSum s (fun n _ => (hf n).integrableOn), mul_sum]
  apply sum_congr rfl
  intro n hn
  have hincl : Ioi (n:ℝ) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (Nat.cast_nonneg n)
  rw [show (∫ t in Ioi (0:ℝ), f n t) =
      ∫ t in Ioi (n:ℝ), (Real.exp (-q*t) : ℂ) * c n by
        dsimp only [f]; rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr hincl]]
  rw [integral_mul_const, integral_complex_ofReal, integral_exp_mul_Ioi (neg_lt_zero.mpr hq)]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hq.ne']

private theorem scaled_sieve_majorant {e D H t : ℝ} (he : 0 < e) (he' : e ≤ 1)
    (hD : 0 < D) (hH : 0 < H) (ht : 0 < t) :
    Real.exp (-(1/H)*t) * ((D*t)^e * Real.sqrt (D*(D+t))) ≤
      16*((D*H)^e * Real.sqrt (D*(D+H))) * Real.exp (-(1/(2*H))*t) := by
  let y := t/H
  have hy : 0 < y := div_pos ht hH
  have hty : t = H*y := by dsimp [y]; field_simp
  have hye : y^e ≤ 1+y := by
    rcases le_total y 1 with h|h
    · linarith [Real.rpow_le_one hy.le h he.le]
    · exact (Real.rpow_le_rpow_of_exponent_le h he').trans (by rw [Real.rpow_one]; linarith)
  have hrt : Real.sqrt (D*(D+t)) ≤ Real.sqrt (D*(D+H)) * (1+y) := by
    have h₁ : D+t ≤ (D+H)*(1+y) := by rw [hty]; nlinarith [mul_nonneg hD.le hy.le]
    have h₂ : 1+y ≤ (1+y)^2 := by nlinarith [sq_nonneg y]
    rw [← Real.sqrt_sq (show 0 ≤ 1+y by linarith), ← Real.sqrt_mul (by positivity : 0 ≤ D*(D+H))]
    apply Real.sqrt_le_sqrt
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity))) hD.le
  have hp : (D*t)^e = (D*H)^e*y^e := by rw [hty,← mul_assoc,Real.mul_rpow (by positivity) hy.le]
  have hexp : 1+y ≤ 4*Real.exp (y/4) := by linarith [Real.add_one_le_exp (y/4)]
  have hdec : Real.exp (-(1/H)*t) * ((1+y)*(1+y)) ≤ 16*Real.exp (-(1/(2*H))*t) := by
    calc
      _ ≤ Real.exp (-(1/H)*t) * ((4*Real.exp (y/4))*(4*Real.exp (y/4))) := by gcongr
      _ = _ := by
        rw [show Real.exp (-(1/H)*t)*((4*Real.exp (y/4))*(4*Real.exp (y/4))) =
            16*(Real.exp (-(1/H)*t) * Real.exp (y/4) * Real.exp (y/4)) by ring,
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        dsimp [y]
        ring
  rw [hp]
  calc
    _ ≤ Real.exp (-(1/H)*t) * (((D*H)^e*(1+y))*(Real.sqrt (D*(D+H))*(1+y))) := by gcongr
    _ = ((D*H)^e * Real.sqrt (D*(D+H))) * (Real.exp (-(1/H)*t)*((1+y)*(1+y))) := by ring
    _ ≤ _ := by
      convert mul_le_mul_of_nonneg_left hdec (show 0 ≤ (D*H)^e * Real.sqrt (D*(D+H)) by positivity) using 1
      ring

/-- Abel summation uniformly for a family of exponential rates. The rows
are permitted to have different denominators, as in the dyadic interval for d. -/
theorem elliptic_jacobi_smoothed_finite_on {region : ℝ → ℝ → Prop} (HB : QuadraticLargeSieveOn region)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D H : ℝ) (rows s : Finset ℕ) (q : ℕ → ℝ),
      1 ≤ D → 1 ≤ H → (∀ x, H ≤ x → region D x) →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ n ∈ s, n ≠ 0) → (∀ d ∈ rows, 1/H ≤ q d ∧ q d ≤ 8/H) →
      ∑ d ∈ rows, ‖∑ n ∈ s, (Real.exp (-(q d)*n):ℂ)*sieveTerm E n d‖ ≤
        C*(D*H)^ε * Real.sqrt (D*(D+H)) := by
  obtain ⟨K,hK,hpartial⟩ := elliptic_jacobi_partial_sum_on HB hε
  refine ⟨256*K,by positivity,?_⟩
  intro E D H rows s q hD hH hregion hr hs hq
  have hDp := zero_lt_one.trans_le hD
  have hHp := zero_lt_one.trans_le hH
  let P (d : ℕ) (t : ℝ) := ∑ n ∈ s.filter (fun n : ℕ => (n:ℝ) < t), sieveTerm E n d
  let G (d : ℕ) (t : ℝ) : ℂ := (Real.exp (-(q d)*t) : ℂ)*P d t
  let k := K * ((D*H)^ε * Real.sqrt (D*(D+H)))
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hrate (d : ℕ) (hd : d ∈ rows) : 0 < q d := (one_div_pos.mpr hHp).trans_le (hq d hd).1
  have hInt (d : ℕ) (hd : d ∈ rows) : IntegrableOn (G d) (Ioi 0) :=
    (exponential_partial_summation (fun n => sieveTerm E n d) s (hrate d hd)).1
  let B (t : ℝ) := (8/H)*(16*k)*Real.exp (-(1/(2*H))*t)
  have hB : IntegrableOn B (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < 1/(2*H))) 0).const_mul _
  have hpt (t : ℝ) (ht : 0 < t) : ∑ d ∈ rows, q d * ‖G d t‖ ≤ B t := by
    have env (d : ℕ) (hd : d ∈ rows) : q d * ‖G d t‖ ≤ ((8/H)*Real.exp (-(1/H)*t))*‖P d t‖ := by
      dsimp only [G]
      rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hq d hd).2
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hq d hd).1) ht.le))
        (Real.exp_pos _).le (by positivity)) (norm_nonneg _)
    let x := max H t
    have hx : H ≤ x := le_max_left _ _
    have hpart := hpartial E D x rows (s.filter (fun n : ℕ => (n:ℝ) < t))
      hD (hH.trans hx) (hregion x hx) hr (fun n hn => by
        obtain ⟨hn,hnt⟩ := mem_filter.mp hn
        exact ⟨Nat.pos_of_ne_zero (hs n hn), hnt.le.trans (le_max_right _ _)⟩)
    change ∑ d ∈ rows, ‖P d t‖ ≤ _ at hpart
    have hmajor : Real.exp (-(1/H)*t)*((D*x)^ε * Real.sqrt (D*(D+x))) ≤
        16*((D*H)^ε * Real.sqrt (D*(D+H))) * Real.exp (-(1/(2*H))*t) := by
      rcases le_total H t with h|h
      · simpa only [x,max_eq_right h] using scaled_sieve_majorant hε hε' hDp hHp ht
      · rw [show x = H from max_eq_left h]
        have hqle : 1/(2*H) ≤ 1/H := one_div_le_one_div_of_le hHp (by linarith)
        have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hqle) ht.le)
        calc
          _ ≤ ((D*H)^ε * Real.sqrt (D*(D+H))) * Real.exp (-(1/(2*H))*t) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left he (by positivity)
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            exact le_mul_of_one_le_left (by positivity) (by norm_num)
    calc
      _ ≤ ∑ d ∈ rows, ((8/H)*Real.exp (-(1/H)*t))*‖P d t‖ := sum_le_sum env
      _ ≤ ((8/H)*Real.exp (-(1/H)*t))*(K*(D*x)^ε*Real.sqrt (D*(D+x))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hpart (by positivity)
      _ ≤ _ := by
        dsimp only [B,k]
        convert mul_le_mul_of_nonneg_left hmajor (by positivity : 0 ≤ (8/H)*K) using 1 <;> ring
  calc
    _ ≤ ∑ d ∈ rows, ∫ t in Ioi (0:ℝ), q d * ‖G d t‖ := by
      apply sum_le_sum
      intro d hd
      rw [(exponential_partial_summation (fun n => sieveTerm E n d) s (hrate d hd)).2,
        norm_mul,Complex.norm_of_nonneg (hrate d hd).le,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (hrate d hd).le
    _ = ∫ t in Ioi (0:ℝ), ∑ d ∈ rows, q d * ‖G d t‖ :=
      (integral_finsetSum rows (fun d hd => (hInt d hd).norm.const_mul _)).symm
    _ ≤ ∫ t in Ioi (0:ℝ), B t := by
      apply integral_mono_ae (integrable_finsetSum rows (fun d hd => (hInt d hd).norm.const_mul _)) hB
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht using hpt t ht
    _ = _ := by
      dsimp [B]
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)), mul_zero, Real.exp_zero]
      dsimp [k]
      field_simp
      ring

/-- Abel summation uniformly for a family of exponential rates. The rows
are permitted to have different denominators, as in the dyadic interval for d. -/
theorem elliptic_jacobi_smoothed_finite (HB : HeathBrownQuadraticLargeSieve)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D H : ℝ) (rows s : Finset ℕ) (q : ℕ → ℝ),
      1 ≤ D → 1 ≤ H →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ n ∈ s, n ≠ 0) → (∀ d ∈ rows, 1/H ≤ q d ∧ q d ≤ 8/H) →
      ∑ d ∈ rows, ‖∑ n ∈ s, (Real.exp (-(q d)*n):ℂ)*sieveTerm E n d‖ ≤
        C*(D*H)^ε * Real.sqrt (D*(D+H)) := by
  obtain ⟨C,hC,h⟩ := elliptic_jacobi_smoothed_finite_on (quadraticLargeSieveOn_univ HB) hε hε'
  exact ⟨C,hC,fun E D H rows s q hD hH => h E D H rows s q hD hH (fun _ _ => trivial)⟩

private theorem summable_sieve_terms (E : RationalCurve) (d : ℕ) {q : ℝ} (hq : 0 < q) :
    Summable (fun n : ℕ => (Real.exp (-q*n) : ℂ) * sieveTerm E n d) := by
  apply Summable.of_norm
  apply (Real.summable_pow_mul_exp_neg_nat_mul 2 hq).of_nonneg_of_le (fun n => norm_nonneg _)
  intro n
  by_cases hz : n = 0
  · simp [hz,sieveTerm,rationalUnitaryCoeff]
  have hn := Nat.pos_of_ne_zero hz
  have hnp : (0:ℝ) < n := by exact_mod_cast hn
  have hj : ‖(jacobiSym n d:ℂ)‖ ≤ 1 := by
    rcases jacobiSym.trichotomy n d with h|h|h <;> rw [h] <;> norm_num
  have hcoef : ‖sieveTerm E n d‖ ≤ (n:ℝ)^2 := by
    simp only [sieveTerm,rationalUnitaryCoeff, norm_mul,norm_div,Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    apply (mul_le_of_le_one_right (by positivity) hj).trans
    rw [div_div,← sq,Real.sq_sqrt hnp.le,div_le_iff₀ hnp]
    simpa only [pow_succ] using norm_rationalLFunction_le_cube E hn.ne'
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
  exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le

/-- The smoothed infinite Jacobi series with the parameter from (4.4). -/
theorem elliptic_jacobi_smoothed_dyadic_on {region : ℝ → ℝ → Prop} (HB : QuadraticLargeSieveOn region)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D Q : ℝ) (rows : Finset ℕ), 1 ≤ D → 1 ≤ Q →
      (∀ x, D * Real.sqrt Q ≤ x → region D x) →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖∑' n : ℕ, (Real.exp (-(2*Real.pi/((d:ℝ)*Real.sqrt Q))*n):ℂ) *
        sieveTerm E n d‖ ≤ C * Q^(1/4+ν) * D^(1+ν) := by
  let e := min (ν/2) 1
  have he : 0 < e := lt_min (by positivity) zero_lt_one
  obtain ⟨K,hK,hfinite⟩ := elliptic_jacobi_smoothed_finite_on HB he (min_le_right _ _)
  refine ⟨2*K,by positivity,?_⟩
  intro E D Q rows hD hQ hregion hr
  let H := D * Real.sqrt Q
  let q (d : ℕ) := 2*Real.pi/((d:ℝ)*Real.sqrt Q)
  have hDp := zero_lt_one.trans_le hD
  have hroot := Real.one_le_sqrt.mpr hQ
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le hD hroot
  have hrp := zero_lt_one.trans_le hroot
  have hHp := zero_lt_one.trans_le hH
  have hrate (d : ℕ) (hd : d ∈ rows) : 1/H ≤ q d ∧ q d ≤ 8/H := by
    have hd₁ := (hr d hd).2.2.1
    have hd₂ := (hr d hd).2.2.2.le
    have hp : 0 < (d:ℝ)*Real.sqrt Q := mul_pos (hDp.trans_le hd₁) hrp
    dsimp [q]
    constructor
    · apply (div_le_div_iff₀ hHp hp).mpr
      dsimp [H]
      calc
        _ ≤ 2*D*Real.sqrt Q := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hd₂ hrp.le
        _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ 2*Real.pi-2 by linarith [Real.pi_gt_three]) (mul_nonneg hDp.le hrp.le)]
    · apply (div_le_div_iff₀ hp hHp).mpr
      dsimp [H]
      have := mul_le_mul_of_nonneg_right hd₁ hrp.le
      nlinarith [mul_nonneg (show 0 ≤ 8-2*Real.pi by linarith [Real.pi_lt_four]) (mul_nonneg hDp.le hrp.le)]
  let u (d n : ℕ) := (Real.exp (-(q d)*n):ℂ) * sieveTerm E n d
  have hbound (m : ℕ) : ∑ d ∈ rows, ‖∑ n ∈ range m, u d n‖ ≤ K*(D*H)^e*Real.sqrt (D*(D+H)) := by
    have h := hfinite E D H rows ((range m).erase 0) q hD hH hregion hr
      (fun _ hn => (mem_erase.mp hn).1) hrate
    have hh (d : ℕ) : ∑ n ∈ (range m).erase 0, u d n = ∑ n ∈ range m, u d n := by
      apply sum_erase
      simp [u,sieveTerm,rationalUnitaryCoeff]
    simpa only [← hh, u] using h
  have hlim := tendsto_finsetSum rows (fun d hd =>
    (summable_sieve_terms E d ((one_div_pos.mpr hHp).trans_le (hrate d hd).1)).hasSum.tendsto_sum_nat.norm)
  have hfinal := le_of_tendsto_of_tendsto' hlim tendsto_const_nhds hbound
  have hrad : Real.sqrt (D*(D+H)) ≤ 2*D*Q^(1/4:ℝ) := by
    have hroot' : (Q^(1/4:ℝ))^2 = Real.sqrt Q := by
      rw [← Real.rpow_mul_natCast (by positivity), Real.sqrt_eq_rpow]
      norm_num
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,hroot']
    dsimp [H]
    nlinarith [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hroot)]
  have hpow : (D*H)^e ≤ D^ν * Q^ν := by
    dsimp [H]
    rw [← mul_assoc, ← sq,Real.mul_rpow (by positivity) hrp.le,Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast D 2, ← Real.rpow_mul hDp.le]
    have heν : e ≤ ν/2 := min_le_left _ _
    apply mul_le_mul (Real.rpow_le_rpow_of_exponent_le hD _) (Real.rpow_le_rpow_of_exponent_le hQ _) (by positivity) (by positivity)
    · norm_num
      linarith
    · linarith
  calc
    _ ≤ _ := hfinal
    _ ≤ K*(D^ν*Q^ν)*(2*D*Q^(1/4:ℝ)) := by gcongr
    _ = _ := by rw [Real.rpow_add (zero_lt_one.trans_le hQ),Real.rpow_add hDp,Real.rpow_one]; ring

/-- The smoothed infinite Jacobi series with the parameter from (4.4). -/
theorem elliptic_jacobi_smoothed_dyadic (HB : HeathBrownQuadraticLargeSieve)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D Q : ℝ) (rows : Finset ℕ), 1 ≤ D → 1 ≤ Q →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖∑' n : ℕ, (Real.exp (-(2*Real.pi/((d:ℝ)*Real.sqrt Q))*n):ℂ) *
        sieveTerm E n d‖ ≤ C * Q^(1/4+ν) * D^(1+ν) := by
  obtain ⟨K,hK,h⟩ := elliptic_jacobi_smoothed_dyadic_on (quadraticLargeSieveOn_univ HB) hν
  exact ⟨K,hK,fun E D Q rows hD hQ => h E D Q rows hD hQ (fun _ _ => trivial)⟩

/-- The smoothed series in (4.4) needs only the primitive-character large
sieve when the dyadic twist scale satisfies D ≤ √Q. -/
theorem elliptic_jacobi_smoothed_dyadic_of_le_sqrt
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D Q : ℝ) (rows : Finset ℕ), 1 ≤ D → 1 ≤ Q → D ≤ Real.sqrt Q →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      ∑ d ∈ rows, ‖∑' n : ℕ, (Real.exp (-(2*Real.pi/((d:ℝ)*Real.sqrt Q))*n):ℂ) *
        sieveTerm E n d‖ ≤ C * Q^(1/4+ν) * D^(1+ν) := by
  obtain ⟨K,hK,h⟩ := elliptic_jacobi_smoothed_dyadic_on
    (region := fun D x => D^2 ≤ x ∨ x^2 ≤ D) (fun _ he => heathBrown_of_square_separation he) hν
  refine ⟨K,hK,?_⟩
  intro E D Q rows hD hQ hDQ
  apply h E D Q rows hD hQ
  intro x hx
  exact Or.inl ((by simpa [sq] using mul_le_mul_of_nonneg_left hDQ (by linarith : 0 ≤ D) :
    D^2 ≤ D*Real.sqrt Q).trans hx)

end
end AbcLFunctions
