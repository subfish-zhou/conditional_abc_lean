import AbcLFunctions.AdjointAxisAssembly
import AbcLFunctions.SectorContinuationAssembly
import AbcLFunctions.PrimitiveResidueOverlap

/-! Polynomial growth of the actual adjoint L-function on right half-strips,
obtained by restricting the cleared double series to its residue axis. -/
namespace AbcLFunctions
open Complex Set Filter Continuation DirichletSide
open scoped Topology
noncomputable section

private theorem actual_adjoint_cleared_axis {I : CurveInvariants} (S : ActualSectorContinuations I)
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2*I.conductor E) (E : RationalCurve)
    (L : ℂ → ℂ) (hL : Differentiable ℂ L) (R : ℕ → List ℂ)
    (hn : ∀ p, p.Prime → ∀ z ∈ R p, ‖z‖ ≤ 1)
    (hr : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → R p =
      [1,I.dirichletInputs.alpha E p^2,I.dirichletInputs.beta E p^2])
    {T : ℝ} (hm : ∀ z : ℂ, T < z.re →
      HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p z) (L z)) (s : ℂ) :
    S.clearedAverage E (s,1) =
      -(2*s)*(1-2*s)*symmetricSquareResidueAxis (I.conductor E) L R s := by
  obtain ⟨b,hb⟩ := DoubleDirichlet_right_axis_residue (S.doubleDirichlet hN) E (hN E)
  let a := max (max b T) 17
  have hnear : ∀ᶠ z : ℂ in 𝓝 ((a+1:ℝ):ℂ), a < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by change a < a+1; linarith)
  have he := hnear.mono fun z hz => by
    have h₀ : b < z.re := ((le_max_left b T).trans (le_max_left ..)).trans_lt hz
    have h₁ : T < z.re := ((le_max_right b T).trans (le_max_left ..)).trans_lt hz
    have h₂ : (17 : ℝ) < z.re := (le_max_right ..).trans_lt hz
    have hg := adjoint_axis_eq_actual_series_of_hasProd E L R hn hr (by linarith : 16 ≤ z.re)
      (hm _ (by norm_num [mul_re]; linarith))
    exact (regularized_axis_eq_residue (S.clearedAverage_entire E) (S.clearedAverage_eq E)
      (fun H => by norm_num [H] at h₂) (fun H => by norm_num [H] at h₂) (hb _ h₀)).trans
        (congrArg (fun x : ℂ => -(2*z)*(1-2*z)*x) hg.symm)
  have hA := (S.clearedAverage_entire E).comp (by fun_prop : Differentiable ℂ (fun z : ℂ => (z,(1:ℂ))))
  have hB := (show Differentiable ℂ (fun z : ℂ => -(2*z)*(1-2*z)) by fun_prop).mul
    (differentiable_symmetricSquareResidueAxis_of_entire L hL R (I.conductor E))
  exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hA.analyticAt z)
    (fun z _ => hB.analyticAt z) he) s

private theorem deletion_norm_lower (p : ℕ) (hp : p.Prime) (R : List ℂ)
    (hr : ∀ r ∈ R, ‖r‖ ≤ 1) {s : ℂ} (hs : 1/2 ≤ s.re) :
    (1-(p:ℝ)^(-(1/2:ℝ)))^R.length ≤ ‖(R.map fun r => 1-r*(p:ℂ)^(-s)).prod‖ := by
  have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hd := (Real.rpow_lt_one_of_one_lt_of_neg hp' (by norm_num : -(1/2:ℝ)<0)).le
  have hpow : ‖(p:ℂ)^(-s)‖ ≤ (p:ℝ)^(-(1/2:ℝ)) := by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_le_rpow_of_exponent_le hp'.le (by linarith)
  induction R with
  | nil => simp
  | cons r R ih =>
    have H := norm_sub_norm_le (1:ℂ) (r*(p:ℂ)^(-s))
    rw [norm_one,norm_mul] at H
    have h := mul_le_of_le_one_left (norm_nonneg ((p:ℂ)^(-s))) (hr r List.mem_cons_self)
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_mul (by linarith : 1-(p:ℝ)^(-(1/2:ℝ)) ≤ ‖1-r*(p:ℂ)^(-s)‖)
      (ih (fun a ha => hr a (List.mem_cons_of_mem _ ha))) (pow_nonneg (sub_nonneg.mpr hd) _) (norm_nonneg _)

/-- An entire continuation matching the full Euler factors far right inherits
growth on every strip with real part at least one half. -/
theorem actual_adjoint_right_strip_growth {I : CurveInvariants} (S : ActualSectorContinuations I)
    (hN : ∀ E, curveAlgorithmicConductor E ∣ 2*I.conductor E) (E : RationalCurve)
    (L : ℂ → ℂ) (hL : Differentiable ℂ L) (R : ℕ → List ℂ)
    (hn : ∀ p, p.Prime → ∀ z ∈ R p, ‖z‖ ≤ 1)
    (hr : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → R p =
      [1,I.dirichletInputs.alpha E p^2,I.dirichletInputs.beta E p^2])
    {T : ℝ} (hm : ∀ z : ℂ, T < z.re →
      HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p z) (L z)) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ s : ℂ, s.re ∈ Icc (1/2:ℝ) B → 1 ≤ |s.im| →
      ‖L s‖ ≤ C * (1+|s.im|)^k := by
  classical
  let P := (2*I.conductor E).primeFactors
  let d (p : ℕ) := ‖1-(p:ℂ)⁻¹‖ * (1-(p:ℝ)^(-(1/2:ℝ)))^(R p).length
  let η := ∏ p ∈ P, d p
  have hη : 0 < η := by
    apply Finset.prod_pos
    intro p hp
    have H := Nat.prime_of_mem_primeFactors hp
    have hpr : (1:ℝ) < p := by exact_mod_cast H.one_lt
    have he : 1-(p:ℂ)⁻¹ ≠ 0 := by
      intro h
      have h' : (p:ℂ) = 1 := by simpa using (congrArg Inv.inv (sub_eq_zero.mp h)).symm
      exact H.ne_one (by exact_mod_cast h')
    exact mul_pos (norm_pos_iff.mpr he) (pow_pos (sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg hpr (by norm_num))) _)
  let K : Set (ℝ × ℝ) := Icc (-1:ℝ) B ×ˢ {(1/2:ℝ)}
  obtain ⟨C,hC,k,hbound⟩ := S.clearedAverage_growth E K (isCompact_Icc.prod isCompact_singleton) (subset_univ _)
  refine ⟨C*((|B|+2)^k)/η, by positivity, k, fun s hs ht => ?_⟩
  let z : ℂ × ℂ := (s/2,1)
  have hz : z ∈ tube K := by
    change ((s/2).re-1/2 ∈ Icc (-1:ℝ) B) ∧ (1:ℂ).re-1/2 ∈ ({(1/2:ℝ)} : Set ℝ)
    simp only [div_ofNat_re, Set.mem_Icc, Set.mem_singleton_iff, one_re]
    refine ⟨⟨by linarith [hs.1],by linarith [hs.1,hs.2]⟩, by norm_num⟩
  have hsz : 1 + ‖z‖ ≤ (|B|+2)*(1+|s.im|) := by
    have h : ‖s‖ ≤ |B|+|s.im| := by
      have h := norm_le_abs_re_add_abs_im s
      rw [abs_of_nonneg (by linarith [hs.1] : 0 ≤ s.re)] at h
      linarith [hs.2, le_abs_self B]
    have hz' : ‖z‖ ≤ |B|+1+|s.im| := by
      apply max_le
      · change ‖s/2‖ ≤ _
        rw [norm_div,norm_ofNat]
        linarith [abs_nonneg B,abs_nonneg s.im]
      · change ‖(1:ℂ)‖ ≤ _
        rw [norm_one]
        linarith [abs_nonneg B,abs_nonneg s.im]
    nlinarith [abs_nonneg s.im,mul_nonneg (abs_nonneg B) (abs_nonneg s.im)]
  have hg : ‖S.clearedAverage E z‖ ≤ C*((|B|+2)^k)*(1+|s.im|)^k := by
    calc
      _ ≤ C*(1+‖z‖)^k := hbound z hz
      _ ≤ C*((|B|+2)*(1+|s.im|))^k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsz _) hC
      _ = _ := by rw [mul_pow,mul_assoc]
  have hid := actual_adjoint_cleared_axis S hN E L hL R hn hr hm (s/2)
  rw [symmetricSquareResidueAxis, show 2*(s/2) = s by ring] at hid
  have hfac := congrArg norm hid
  simp only [norm_mul,norm_neg,norm_prod] at hfac
  have hδ : η ≤ ∏ p ∈ P, ‖1-(p:ℂ)⁻¹‖ * ‖((R p).map fun r => 1-r*(p:ℂ)^(-s)).prod‖ :=
    Finset.prod_le_prod₀ (fun p hp => by
      change 0 ≤ d p
      apply mul_nonneg (norm_nonneg _)
      exact pow_nonneg (sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le) (by norm_num))) _)
      (fun p hp => mul_le_mul_of_nonneg_left (deletion_norm_lower p (Nat.prime_of_mem_primeFactors hp) _
        (hn p (Nat.prime_of_mem_primeFactors hp)) hs.1) (norm_nonneg _))
  have h₀ := ht.trans (abs_im_le_norm s)
  have h₁ : 1 ≤ ‖1-s‖ := ht.trans (by simpa using abs_im_le_norm (1-s))
  have hLbound : ‖L s‖ * η ≤ ‖S.clearedAverage E z‖ := by
    rw [show z = (s/2,1) from rfl,hfac]
    exact (mul_le_mul_of_nonneg_left hδ (norm_nonneg _)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h₀ h₁))
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hη).mpr (hLbound.trans hg)

end
end AbcLFunctions
