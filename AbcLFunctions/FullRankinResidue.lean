import AbcLFunctions.FullRankinLocal

/-! Restoration of the full Rankin series for the residue in Lemma 3.3. -/

namespace AbcLFunctions
open Complex Set Filter RankinSelberg
open scoped Topology
noncomputable section

private def rankinTerm (E : RationalCurve) (M : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  (rankinSquareCoeff E M n:ℂ)*(n:ℂ)^(-(z+1))

private theorem hasProd_rankinTerm (F : TateLevelFrickeForms) (E : RationalCurve) (M : ℕ)
    {z : ℂ} (hz : 1 < z.re) :
    Summable (‖rankinTerm E M z ·‖) ∧
    HasProd (fun p : Nat.Primes => ∑' j : ℕ, rankinTerm E M z (p^j))
      (LSeries (fun n => (rankinSquareCoeff E M n:ℂ)) (z+1)) := by
  let f := rankinTerm E M z
  let a (n : ℕ) : ℂ := rankinSquareCoeff E M n
  have ha₀ : a 0 = 0 := by simp [a,rankinSquareCoeff]
  have hf₀ : f 0 = 0 := by change a 0 * _ = _; rw [ha₀,zero_mul]
  have hf₁ : f 1 = 1 := by
    simp [f,rankinTerm,rankinSquareCoeff,(rationalLFunction_isMultiplicative E).map_one]
  have hmul {m n : ℕ} (h : m.Coprime n) : f (m*n) = f m*f n := by
    simp only [f,rankinTerm,rankinSquareCoeff,Nat.coprime_mul_iff_left,
      (rationalLFunction_isMultiplicative E).2 h,Int.cast_mul,norm_mul,mul_pow,Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    split_ifs <;> push_cast <;> simp_all; ring
  have hsum := F.rankinSquare_summable E M (s := z+1) (by simp; linarith)
  change LSeriesSummable a (z+1) at hsum
  have he : LSeries.term a (z+1) = f := funext fun n => LSeries.term_def₀ ha₀ _ n
  have hnorm : Summable (‖f ·‖) := by rw [← he]; exact summable_norm_iff.mpr hsum
  refine ⟨hnorm,?_⟩
  change HasProd _ (∑' n, LSeries.term a (z+1) n)
  rw [he]
  exact EulerProduct.eulerProduct_hasProd hf₁ hmul hnorm hf₀

private theorem rankinTerm_prime_power (E : RationalCurve) (p j : ℕ) (z : ℂ) :
    rankinTerm E 1 z (p^j) = (E.val.LFunction (p^j):ℂ)^2*((p:ℂ)^(-(z+1)))^j := by
  have hsq (t : ℤ) : ((‖(t:ℂ)‖^2:ℝ):ℂ) = (t:ℂ)^2 := by
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,sq_abs,ofReal_pow]
  simp only [rankinTerm,rankinSquareCoeff,ite_eq_left (Nat.coprime_one_right _),hsq,Nat.cast_pow]
  rw [← Complex.natCast_cpow_natCast_mul,Complex.cpow_nat_mul]

private theorem rankin_prime_sum (F : TateLevelFrickeForms) (E : RationalCurve) {p : ℕ} (hp : p.Prime)
    {z : ℂ} (hz : 1 < z.re) : rankinLocalFactor E p ((p:ℂ)^(-(z+1))) =
      ∑' j : ℕ, rankinTerm E 1 z (p^j) := by
  have hs := (hasProd_rankinTerm F E 1 hz).1
  have hs' := summable_norm_iff.mp (hs.comp_injective (Nat.pow_right_injective hp.one_lt))
  rw [show (fun j => rankinTerm E 1 z (p^j)) = _ from funext fun j => rankinTerm_prime_power E p j z] at *
  apply (tsum_sq_prime_eq_rankinLocalFactor E hp _ hs').symm
  rw [norm_mul,Complex.norm_natCast,Complex.norm_natCast_cpow_of_pos hp.pos,neg_re,add_re,one_re,
    mul_comm,← Real.rpow_add_one (Nat.cast_pos.mpr hp.pos).ne']
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by linarith)

/-- Restore precisely the primes dividing 2N before taking the residue.
Both Dirichlet series have their classical coefficients at the argument z+1. -/
theorem TateLevelFrickeForms.fullRankin_eq_restore (F : TateLevelFrickeForms) (E : RationalCurve)
    {z : ℂ} (hz : 1 < z.re) :
    let M := 2*curveAlgorithmicConductor E
    LSeries (fun n => (rankinSquareCoeff E 1 n:ℂ)) (z+1) =
      LSeries (fun n => (rankinSquareCoeff E M n:ℂ)) (z+1) *
      ∏ p ∈ M.primeFactors, rankinLocalFactor E p ((p:ℂ)^(-(z+1))) := by
  classical
  let M := 2*curveAlgorithmicConductor E
  have hM : M ≠ 0 := mul_ne_zero (by decide) (curveAlgorithmicConductor_ne_zero E)
  let T : Finset Nat.Primes := M.primeFactors.subtype Nat.Prime
  let L (p : ℕ) := rankinLocalFactor E p ((p:ℂ)^(-(z+1)))
  let d (p : Nat.Primes) := if p ∈ T then L p else 1
  have hd : HasProd d (∏ p ∈ T, d p) := hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right hp)
  have he : (∏ p ∈ T, d p) = ∏ p ∈ M.primeFactors, L p := by
    calc
      _ = ∏ p ∈ T, L p := Finset.prod_congr rfl (fun p hp => ite_eq_left hp)
      _ = _ := Finset.prod_subtype_of_mem L (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rw [he] at hd
  have hf := (hasProd_rankinTerm F E 1 hz).2.congr_fun (fun p => rankin_prime_sum F E p.property hz)
  have hg := (hasProd_rankinTerm F E M hz).2.mul hd
  apply hf.unique (hg.congr_fun ?_)
  intro p
  have hmem : p ∈ T ↔ (p:ℕ) ∣ M :=
    Finset.mem_subtype.trans (by simp [Nat.mem_primeFactors,p.property,hM])
  by_cases hc : (p:ℕ).Coprime M
  · have ht : p ∉ T := fun h => p.property.coprime_iff_not_dvd.mp hc (hmem.mp h)
    change L p = _ * (if p ∈ T then L p else 1)
    rw [ite_eq_right ht,mul_one]
    have eq (j : ℕ) : rankinTerm E M z (p^j) = rankinTerm E 1 z (p^j) := by
      simp only [rankinTerm,rankinSquareCoeff,ite_eq_left (hc.pow_left j),ite_eq_left (Nat.coprime_one_right _)]
    simp_rw [eq]
    exact rankin_prime_sum F E p.property hz
  · have ht := hmem.mpr (not_not.mp (fun h => hc (p.property.coprime_iff_not_dvd.mpr h)))
    change L p = _ * (if p ∈ T then L p else 1)
    have hsum : (∑' j : ℕ, rankinTerm E M z (p^j)) = 1 := by
      rw [tsum_eq_single 0]
      · simp [rankinTerm,rankinSquareCoeff,(rationalLFunction_isMultiplicative E).map_one]
      · intro j hj
        have hn : ¬ ((p:ℕ)^j).Coprime M := fun h => hc ((Nat.coprime_pow_left_iff (Nat.pos_of_ne_zero hj) ..).mp h)
        simp [rankinTerm,rankinSquareCoeff,hn]
    rw [ite_eq_left ht,hsum,one_mul]

/-- The residue of the series with all squared Fourier coefficients and no
local deletions, with the shift chosen for weight two. -/
def TateLevelFrickeForms.fullRankinResidue (F : TateLevelFrickeForms) (E : RationalCurve) : ℝ :=
  let M := 2*curveAlgorithmicConductor E
  F.incompleteAdjointResidue E / (incompleteZeta M 2).re * ∏ p ∈ M.primeFactors, rankinCentralFactor E p

set_option maxHeartbeats 500000 in
/-- In the half-plane of convergence the full rank-one pole has this
right-hand residue, also at nonsquarefree levels and at odd levels. -/
theorem TateLevelFrickeForms.tendsto_fullRankinResidue (F : TateLevelFrickeForms) (E : RationalCurve) :
    Tendsto (fun z : ℂ => (z-1) * LSeries (fun n => (rankinSquareCoeff E 1 n:ℂ)) (z+1))
      (𝓝[{z : ℂ | 1 < z.re}] 1) (𝓝 (F.fullRankinResidue E : ℂ)) := by
  let M := 2*curveAlgorithmicConductor E
  let G (z : ℂ) := regularizedZeta M (z/2) * F.incompleteAdjoint E z * (2*z-1) / regularizedZeta M z
  let P (z : ℂ) := ∏ p ∈ M.primeFactors, rankinLocalFactor E p ((p:ℂ)^(-(z+1)))
  have hz₁ : regularizedZeta M 1 = incompleteZeta M 2 := by
    rw [regularizedZeta_eq M (by norm_num : 2*(1:ℂ) ≠ 1)]; norm_num
  have hζreal : ((incompleteZeta M 2).re:ℂ) = incompleteZeta M 2 := by
    have he : incompleteZeta M 2 =
        (((∏ p ∈ M.primeFactors, (1-((p:ℝ)^2)⁻¹)) * (Real.pi^2/6):ℝ):ℂ) := by
      simp [incompleteZeta,zetaDeletion,riemannZeta_two,Complex.cpow_neg]
    rw [he,ofReal_re]
  have hA : ((F.incompleteAdjoint E 1).re:ℂ) = F.incompleteAdjoint E 1 :=
    Complex.ext rfl (F.incompleteAdjoint_real_at_one E).symm
  have hcenter : G 1 * P 1 = (F.fullRankinResidue E:ℂ) := by
    have hp : P 1 = ((∏ p ∈ M.primeFactors, rankinCentralFactor E p : ℝ):ℂ) := by
      rw [ofReal_prod]
      apply Finset.prod_congr rfl
      intro p hp
      rw [show (p:ℂ)^(-(1+1:ℂ)) = ((p:ℂ)^2)⁻¹ by norm_num [Complex.cpow_neg]]
      exact rankinLocalFactor_at_center E (Nat.prime_of_mem_primeFactors hp)
    rw [hp]
    change G 1 * _ = (((F.incompleteAdjoint E 1).re *
      (∏ p ∈ M.primeFactors, (1-(p:ℝ)⁻¹)) / (incompleteZeta M 2).re *
      (∏ p ∈ M.primeFactors, rankinCentralFactor E p):ℝ):ℂ)
    simp only [G,regularizedZeta_center,hz₁,ofReal_mul,ofReal_div,ofReal_prod,ofReal_sub,
      ofReal_one,ofReal_inv,ofReal_natCast,hA,hζreal]
    ring
  have hG : ContinuousAt G 1 :=
    ((((regularizedZeta_differentiable M).continuous.continuousAt.comp (by fun_prop :
      ContinuousAt (fun z : ℂ => z/2) 1)).mul ((F.incompleteAdjoint_analytic E 1 (by norm_num)).continuousAt)).mul
      (by fun_prop : ContinuousAt (fun z : ℂ => 2*z-1) 1)).div
        (regularizedZeta_differentiable M).continuous.continuousAt (regularizedZeta_ne_zero M (by norm_num))
  have hP : ContinuousAt P 1 := tendsto_finsetProd
    (f := fun (p : ℕ) (z : ℂ) => rankinLocalFactor E p ((p:ℂ)^(-(z+1))))
    M.primeFactors (fun p hp => rankinLocalFactor_continuousAt_one E (Nat.prime_of_mem_primeFactors hp))
  rw [← hcenter]
  refine (hG.mul hP).continuousWithinAt.tendsto.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin (a := (1:ℂ)) (s := {z : ℂ | 1 < z.re})] with z hz'
  have hz : 1 < z.re := hz'
  change G z * P z = (z-1) * _
  rw [F.fullRankin_eq_restore E hz,← mul_assoc]
  apply congrArg (· * P z)
  have h₁ : z ≠ 1 := fun he => by simp [he] at hz
  have h₂ : 2*z ≠ 1 := fun he => by
    have := congrArg Complex.re he; simp [Complex.mul_re] at this; linarith
  have he := rankinSquare_global F E (F.conductor_dvd_twice E) hz
  dsimp only at he
  rw [(F.incompleteAdjoint_hasProd E hz).tprod_eq] at he
  change incompleteZeta M (2*z)*LSeries (fun n => (rankinSquareCoeff E (2*curveAlgorithmicConductor E) n:ℂ))
    (z+1) = incompleteZeta M z*F.incompleteAdjoint E z at he
  have hh : 2*(z/2) = z := by ring
  unfold G
  rw [regularizedZeta_eq M (by rw [hh]; exact h₁),hh,regularizedZeta_eq M h₂,
    div_eq_iff (mul_ne_zero (sub_ne_zero.mpr h₂) (incompleteZeta_ne_zero M (by simp [Complex.mul_re]; linarith)))]
  linear_combination -(z-1)*(2*z-1)*he

private theorem central_factor_bounds (E : RationalCurve) {p : ℕ}
    (hp : p ∈ (2*curveAlgorithmicConductor E).primeFactors) :
    1 ≤ rankinCentralFactor E p ∧ rankinCentralFactor E p ≤
      (if p = 2 then (9/5:ℝ) else 1) * (1-((p:ℝ)^2)⁻¹)⁻¹ := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hq : 1 < (p:ℝ) := by exact_mod_cast hpr.one_lt
  have hden : 0 < 1-((p:ℝ)^2)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))
  have hD : 1 ≤ (1-((p:ℝ)^2)⁻¹)⁻¹ := (one_le_inv₀ hden).mpr (sub_le_self _ (by positivity))
  by_cases hd : p ∣ curveAlgorithmicConductor E
  · have hcut : (1:ℝ) ≤ (if p = 2 then 9/5 else 1) := by split <;> norm_num
    have he : rankinCentralFactor E p = 1 ∨ rankinCentralFactor E p = (1-((p:ℝ)^2)⁻¹)⁻¹ := by
      rcases bad_prime_trace_cases E hpr hd with ha|ha|ha <;> simp [rankinCentralFactor,hd,ha]
    rcases he with h | h <;> rw [h]
    · exact ⟨le_rfl,one_le_mul_of_one_le_of_one_le hcut hD⟩
    · exact ⟨hD,le_mul_of_one_le_left (zero_le_one.trans hD) hcut⟩
  · have h₂ := (hpr.dvd_mul.mp (Nat.dvd_of_mem_primeFactors hp)).resolve_right hd
    obtain rfl : p = 2 := (Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp h₂
    norm_num
    exact rankinCentralFactor_two_good_bounds E hd

/-- The full squared-coefficient residue and the paper's κ are within absolute
constant factors for all curves, independently of the number of bad primes. -/
theorem TateLevelFrickeForms.fullRankinResidue_bounds (F : TateLevelFrickeForms) (E : RationalCurve) :
    F.incompleteAdjointResidue E / (Real.pi^2/6) ≤ F.fullRankinResidue E ∧
    F.fullRankinResidue E ≤ (9/5)*(Real.pi^2/6)*F.incompleteAdjointResidue E := by
  let M := 2*curveAlgorithmicConductor E
  let S := M.primeFactors
  let K := Real.pi^2/6
  let Z := (incompleteZeta M 2).re
  let κ := F.incompleteAdjointResidue E
  let b := rankinCentralFactor E
  let d (p : ℕ) : ℝ := (1-((p:ℝ)^2)⁻¹)⁻¹
  have hM : M ≠ 0 := mul_ne_zero (by decide) (curveAlgorithmicConductor_ne_zero E)
  let : NeZero M := ⟨hM⟩
  obtain ⟨hZ,hZK⟩ := incompleteZeta_two_bounds M
  have hκ : 0 ≤ κ := (F.incompleteAdjointResidue_pos E).le
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  have h₁ (p : ℕ) (hp : p ∈ S) := central_factor_bounds E hp
  have hd (p : ℕ) (hp : p ∈ S) : 0 < 1-((p:ℝ)^2)⁻¹ := by
    have hq : 1 < (p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by nlinarith))
  have hD : 0 < ∏ p ∈ S, (1-((p:ℝ)^2)⁻¹) := Finset.prod_pos hd
  have he : Z = (∏ p ∈ S, (1-((p:ℝ)^2)⁻¹)) * K := by
    have he : incompleteZeta M 2 = ((((∏ p ∈ S, (1-((p:ℝ)^2)⁻¹))*K):ℝ):ℂ) := by
      simp [incompleteZeta,zetaDeletion,riemannZeta_two,Complex.cpow_neg,S,K]
    exact congrArg Complex.re he
  have hD' : (∏ p ∈ S, d p) ≤ K := by
    have H : Z*(∏ p ∈ S, d p) = K := by
      simp only [d,Finset.prod_inv_distrib,he]
      rw [mul_right_comm,mul_inv_cancel₀ hD.ne',one_mul]
    rw [← H]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun p hp => (inv_pos.mpr (hd p hp)).le) hZ
  have hB₁ : 1 ≤ ∏ p ∈ S, b p := Finset.one_le_prod₀ fun p hp => (h₁ p hp).1
  have hB₂ : (∏ p ∈ S, b p) ≤ (9/5)*K := by
    have ht : 2 ∈ S := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_right 2 _,hM⟩
    calc
      _ ≤ ∏ p ∈ S, (if p = 2 then (9/5:ℝ) else 1) * d p :=
        Finset.prod_le_prod₀ (fun p hp => zero_le_one.trans (h₁ p hp).1) (fun p hp => (h₁ p hp).2)
      _ = (9/5)*(∏ p ∈ S, d p) := by rw [Finset.prod_mul_distrib]; simp [ht]
      _ ≤ _ := mul_le_mul_of_nonneg_left hD' (by norm_num)
  change κ/K ≤ κ/Z*(∏ p ∈ S, b p) ∧ κ/Z*(∏ p ∈ S, b p) ≤ (9/5)*K*κ
  constructor
  · exact (div_le_div_of_nonneg_left hκ hZ₀ hZK).trans
      (le_mul_of_one_le_right (div_nonneg hκ hZ₀.le) hB₁)
  · rw [mul_comm ((9/5)*K)]
    exact mul_le_mul (div_le_self hκ hZ) hB₂ (zero_le_one.trans hB₁) hκ

end
end AbcLFunctions
