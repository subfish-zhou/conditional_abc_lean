import AbcLFunctions.SturmResidue

namespace AbcLFunctions
open Set Filter
open scoped Topology
noncomputable section

private abbrev incRoots (F : TateLevelFrickeForms) (E : RationalCurve) :=
  actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])

/-- At two unomitted primes with the same squared Frobenius trace the
normalized symmetric-square Euler factors agree, including the sign change
in the linear Euler coefficient caused by a quadratic twist. -/
theorem incompleteAdjointFactor_eq_of_trace_sq (F : TateLevelFrickeForms) (E G : RationalCurve)
    (p : Nat.Primes) (he : (p : ℕ).Coprime (2 * curveAlgorithmicConductor E))
    (hg : (p : ℕ).Coprime (2 * curveAlgorithmicConductor G))
    (ht : (E.val.LFunction p : ℂ)^2 = (G.val.LFunction p : ℂ)^2) (s : ℂ) :
    symmetricSquareEulerFactor (incRoots F E) p s = symmetricSquareEulerFactor (incRoots F G) p s := by
  let P := F.bsdInvariants.dirichletInputs
  have se := P.satake_trace E p p.property he
  have sg := P.satake_trace G p p.property hg
  have e := P.satake_product E p p.property he
  have g := P.satake_product G p p.property hg
  rw [← se, ← sg, mul_pow, mul_pow] at ht
  have hroot : (Real.sqrt (p : ℕ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr p.property.pos)).ne'
  have h := mul_left_cancel₀ (pow_ne_zero 2 hroot) ht
  have hab : P.alpha E p ^ 2 + P.beta E p ^ 2 = P.alpha G p ^ 2 + P.beta G p ^ 2 := by
    linear_combination h - 2*e + 2*g
  have he' : P.alpha E p ^2 * P.beta E p ^2 = 1 := by rw [← mul_pow, e, one_pow]
  have hg' : P.alpha G p ^2 * P.beta G p ^2 = 1 := by rw [← mul_pow, g, one_pow]
  have hz : (P.alpha E p^2 - P.alpha G p^2)*(P.alpha E p^2 - P.beta G p^2) = 0 := by
    linear_combination P.alpha E p^2 * hab - he' + hg'
  unfold symmetricSquareEulerFactor incRoots
  rw [actualAdjointRoots_at_unomitted E _ he, actualAdjointRoots_at_unomitted G _ hg]
  change (([1, P.alpha E p^2, P.beta E p^2] : List ℂ).map _).prod = _
  rcases mul_eq_zero.mp hz with ha | ha
  · have hb : P.beta E p^2 = P.beta G p^2 := by linear_combination hab - ha
    rw [sub_eq_zero.mp ha, hb]
  · have hb : P.beta E p^2 = P.alpha G p^2 := by linear_combination hab - ha
    rw [sub_eq_zero.mp ha, hb]
    simp [P,mul_comm]

private theorem local_norm_bounds (F : TateLevelFrickeForms) (E : RationalCurve)
    (p : Nat.Primes) (s : ℂ) (hs : 1 ≤ s.re) :
    (8 : ℝ)⁻¹ ≤ ‖symmetricSquareEulerFactor (incRoots F E) p s‖ ∧
      ‖symmetricSquareEulerFactor (incRoots F E) p s‖ ≤ 8 := by
  let A : AdjointRamifiedFactors F.bsdInvariants E := ⟨fun _ => [], fun _ _ _ => Or.inl rfl⟩
  have hd := A.degree_le p p.property
  have hn := A.root_norm p p.property
  let u : ℂ := (p : ℂ)^(-s)
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
  have hu : ‖u‖ ≤ 1/2 := by
    rw [show u = _ from rfl, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
    calc
      _ ≤ (p : ℝ)^(-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ _ := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hp
  let roots := incRoots F E p
  have hb (r : ℂ) (hr : r ∈ roots) : 1/2 ≤ ‖(1-r*u)⁻¹‖ ∧ ‖(1-r*u)⁻¹‖ ≤ 2 := by
    have hry : ‖r*u‖ ≤ 1/2 := by
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hn r hr) (norm_nonneg _)).trans (by simpa using hu)
    have h₁ := norm_sub_norm_le (1 : ℂ) (r*u)
    have h₂ := norm_sub_le (1 : ℂ) (r*u)
    rw [norm_one] at h₁ h₂
    have hnpos : 0 < ‖1-r*u‖ := by linarith
    rw [norm_inv]
    constructor
    · rw [one_div]; exact inv_anti₀ hnpos (by linarith)
    · apply (inv_le_comm₀ hnpos (by norm_num : (0:ℝ)<2)).mpr
      linarith
  change _ ≤ ‖(roots.map (fun r => (1-r*u)⁻¹)).prod‖ ∧ _
  have hid : ‖(roots.map (fun r => (1-r*u)⁻¹)).prod‖ =
      (roots.map (fun r => ‖(1-r*u)⁻¹‖)).prod := by simp
  change _ ≤ ‖(roots.map (fun r => (1-r*u)⁻¹)).prod‖ ∧
    ‖(roots.map (fun r => (1-r*u)⁻¹)).prod‖ ≤ 8
  rw [hid]
  constructor
  · calc
      _ = (1/2 : ℝ)^3 := by norm_num
      _ ≤ (1/2 : ℝ)^roots.length := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = (roots.map (fun _ => (1/2:ℝ))).prod := by simp [List.prod_replicate]
      _ ≤ _ := List.prod_map_le_prod_map₀ _ _ (fun _ _ => by norm_num) fun r hr => (hb r hr).1
  · calc
      _ ≤ (roots.map (fun _ => (2:ℝ))).prod :=
        List.prod_map_le_prod_map₀ _ _ (fun _ _ => norm_nonneg _) fun r hr => (hb r hr).2
      _ = (2:ℝ)^roots.length := by simp [List.prod_replicate]
      _ ≤ (2:ℝ)^3 := pow_le_pow_right₀ (by norm_num) hd
      _ = _ := by norm_num

/-- Comparison of the continued values at one by deleting a finite set of
exceptional primes. It only needs squared traces at the common good places. -/
theorem TateLevelFrickeForms.incompleteAdjoint_one_compare (F : TateLevelFrickeForms)
    (E G : RationalCurve) (S : Finset ℕ) (hgood : ∀ p : Nat.Primes, (p:ℕ) ∉ S →
      (p:ℕ).Coprime (2*curveAlgorithmicConductor E) ∧
      (p:ℕ).Coprime (2*curveAlgorithmicConductor G) ∧
      (E.val.LFunction p : ℂ)^2 = (G.val.LFunction p : ℂ)^2) :
    ‖F.incompleteAdjoint G 1‖ ≤ 64^S.card * ‖F.incompleteAdjoint E 1‖ := by
  classical
  let K (D : RationalCurve) (p : Nat.Primes) (x : ℝ) :=
    symmetricSquareEulerFactor (incRoots F D) p (x : ℂ)
  have hr (x : ℝ) (hx : 1 < x) :
      ‖F.incompleteAdjoint G (x:ℂ)‖ ≤ 64^S.card * ‖F.incompleteAdjoint E (x:ℂ)‖ := by
    have hG := (F.incompleteAdjoint_hasProd G (s := (x:ℂ)) hx).norm
    have hE := (F.incompleteAdjoint_hasProd E (s := (x:ℂ)) hx).norm
    apply le_of_tendsto_of_tendsto' hG (tendsto_const_nhds.mul hE)
    intro T
    change ∏ p ∈ T, ‖K G p x‖ ≤ 64^S.card * ∏ p ∈ T, ‖K E p x‖
    let A : Finset Nat.Primes := T.filter (fun (p : Nat.Primes) => (p:ℕ) ∈ S)
    have hcard : A.card ≤ S.card := by
      rw [← Finset.card_image_of_injective (f := (fun p : Nat.Primes => (p:ℕ))) A
        (fun p q he => Subtype.ext he)]
      exact Finset.card_le_card (by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        exact (Finset.mem_filter.mp hp).2)
    have hlocal (p : Nat.Primes) : ‖K G p x‖ ≤ (if (p:ℕ) ∈ S then (64:ℝ) else 1)*‖K E p x‖ := by
      split_ifs with hp
      · have he := (local_norm_bounds F E p x hx.le).1
        have hg := (local_norm_bounds F G p x hx.le).2
        change _ ≤ ‖K E p x‖ at he
        change ‖K G p x‖ ≤ _ at hg
        linarith
      · obtain ⟨he,hg,ht⟩ := hgood p hp
        rw [one_mul]
        exact le_of_eq (congrArg (fun z : ℂ => ‖z‖) (incompleteAdjointFactor_eq_of_trace_sq F E G p he hg ht x).symm)
    calc
      _ ≤ ∏ p ∈ T, (if (p:ℕ) ∈ S then (64:ℝ) else 1)*‖K E p x‖ :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p _ => hlocal p
      _ = 64^A.card * ∏ p ∈ T, ‖K E p x‖ := by rw [Finset.prod_mul_distrib, ← Finset.prod_filter]; simp [A]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hcard) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hc (D : RationalCurve) : ContinuousAt (fun x : ℝ => ‖F.incompleteAdjoint D (x:ℂ)‖) 1 :=
    (((F.incompleteAdjoint_analytic D ((1:ℝ):ℂ) (by norm_num)).continuousAt).comp
      Complex.continuous_ofReal.continuousAt).norm
  simpa using le_of_tendsto_of_tendsto ((hc G).continuousWithinAt (s := Ioi 1))
    (tendsto_const_nhds.mul ((hc E).continuousWithinAt (s := Ioi 1))) (eventually_mem_nhdsWithin.mono hr)

/-- Concrete quadratic twists have matching squared traces wherever the
twisting discriminant and the omitted primes are invertible. -/
theorem quadraticTwist_trace_sq (E : RationalCurve) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) {p : ℕ} (hp : p.Coprime (2*curveAlgorithmicConductor E))
    (hpd : p.Coprime d.natAbs) :
    ((twistAt E d).val.LFunction p : ℂ)^2 = (E.val.LFunction p : ℂ)^2 := by
  have h := rationalLFunction_quadraticTwist_eq_jacobi_mul E hd hs
    (dvd_mul_right 2 _) hp (fun v hv => (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mpr
      fun h => ((rationalPlacePrime_prime v).coprime_iff_not_dvd.mp hv) (dvd_mul_of_dvd_right h _))
  have hj : jacobiSym d p ^2 = 1 := jacobiSym.sq_one (by simpa [Int.gcd_def] using hpd.symm)
  rw [twistAt_of_ne_zero E hd, h, Int.cast_mul, mul_pow, ← Int.cast_pow, hj, Int.cast_one, one_mul]

/-- Deleting the zeta factors multiplies the nonnegative value at one
by a density at most one. -/
theorem TateLevelFrickeForms.incompleteAdjointResidue_le_norm (F : TateLevelFrickeForms) (G : RationalCurve) :
    F.incompleteAdjointResidue G ≤ ‖F.incompleteAdjoint G 1‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  apply mul_le_of_le_one_right (F.incompleteAdjoint_nonneg_at_one G)
  apply Finset.prod_le_one₀
  · intro p hp
    have h : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)
  · intro p _
    exact sub_le_self _ (by positivity)

/-- The small symmetric-square conductor argument in Lemma 3.3 needs only
a bounded-conductor representative with matching squared traces away from
the primes over a fixed multiple of N. The elliptic conductor of E itself
can be arbitrarily large. -/
theorem TateLevelFrickeForms.residue_lower_of_bounded_trace_representative
    (F : TateLevelFrickeForms) (B K : ℕ) (hK : 0 < K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E G : RationalCurve), curveAlgorithmicConductor G ≤ B →
      (∀ p : Nat.Primes, (p:ℕ) ∉ (K * curveAlgorithmicConductor E).primeFactors →
        (p:ℕ).Coprime (2 * curveAlgorithmicConductor E) ∧
        (p:ℕ).Coprime (2 * curveAlgorithmicConductor G) ∧
        (E.val.LFunction p : ℂ)^2 = (G.val.LFunction p : ℂ)^2) →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  have hδ' : 0 < δ/2 := by positivity
  obtain ⟨b,hb,hbG⟩ := F.residue_lower_bounded_by_sturm B
  obtain ⟨A,hA,hAp⟩ := primeFactorProduct_lower (b := 64) hδ' (by norm_num)
  obtain ⟨D,hD,hDp⟩ := primeFactorProduct_lower (b := 2) hδ' (by norm_num)
  have hKR : 0 < (K:ℝ) := Nat.cast_pos.mpr hK
  refine ⟨b * (A * (K:ℝ)^(-(δ/2))) * (D * (2:ℝ)^(-(δ/2))), by positivity, ?_⟩
  intro E G hG htrace
  let N := curveAlgorithmicConductor E
  have hN : 0 < N := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  let S := (K*N).primeFactors
  have hbase := F.incompleteAdjoint_one_compare E G S htrace
  have hlow := hAp (K*N) (Nat.mul_pos hK hN) S (fun _ h => h) (fun _ => (64:ℝ)⁻¹)
    (fun _ _ => le_rfl)
  rw [Finset.prod_const, inv_pow, Nat.cast_mul, Real.mul_rpow hKR.le (Nat.cast_nonneg N)] at hlow
  have hv : b * (A * (K:ℝ)^(-(δ/2)) * (N:ℝ)^(-(δ/2))) ≤ ‖F.incompleteAdjoint E 1‖ := by
    have hb' := (hbG G hG).trans ((F.incompleteAdjointResidue_le_norm G).trans hbase)
    calc
      _ ≤ b * ((64:ℝ)^S.card)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hb.le
        simpa [mul_assoc] using hlow
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        simpa [mul_comm] using hb'
  let T := (2*N).primeFactors
  have hphi := hDp (2*N) (Nat.mul_pos (by decide) hN) T (fun _ h => h)
    (fun p => 1-(p:ℝ)⁻¹) (fun p hp => by
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      linarith [inv_anti₀ (by norm_num : (0:ℝ)<2) hp2])
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Nat.cast_nonneg N)] at hphi
  have hreal : (((F.incompleteAdjoint E 1).re : ℝ) : ℂ) = F.incompleteAdjoint E 1 :=
    Complex.ext rfl (F.incompleteAdjoint_real_at_one E).symm
  rw [← hreal, Complex.norm_of_nonneg (F.incompleteAdjoint_nonneg_at_one E)] at hv
  have H := mul_le_mul hv hphi (by positivity) (F.incompleteAdjoint_nonneg_at_one E)
  change _ ≤ (F.incompleteAdjoint E 1).re * ∏ p ∈ T, (1-(p:ℝ)⁻¹)
  apply le_trans (le_of_eq _) H
  rw [show -(δ:ℝ) = -(δ/2) + -(δ/2) by ring, Real.rpow_add (Nat.cast_pos.mpr hN)]
  ring

/-- Twisting away the bad primes in the proof for N′<142 gives precisely such
a representative: its bounded elliptic conductor suffices for the subpower
bound, without invoking a separate Shafarevich finiteness theorem in Lean. -/
theorem TateLevelFrickeForms.residue_lower_of_bounded_twist (F : TateLevelFrickeForms)
    (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : RationalCurve) (d : ℤ), d ≠ 0 → Squarefree d.natAbs →
      d.natAbs ∣ 2 * curveAlgorithmicConductor E →
      curveAlgorithmicConductor (twistAt E d) ≤ B →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let K := 2 * B.factorial
  have hK : 0 < K := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨c,hc,h⟩ := F.residue_lower_of_bounded_trace_representative B K hK hδ
  refine ⟨c,hc,fun E d hd hs hds hG => ?_⟩
  apply h E (twistAt E d) hG
  intro p hp
  let N := curveAlgorithmicConductor E
  let NG := curveAlgorithmicConductor (twistAt E d)
  have hN : 0 < N := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)
  have hn : ¬ (p:ℕ) ∣ K*N := fun hdiv => hp
    (Nat.mem_primeFactors.mpr ⟨p.property,hdiv,(Nat.mul_pos hK hN).ne'⟩)
  have h₁ : 2*N ∣ K*N := Nat.mul_dvd_mul_right (dvd_mul_right 2 _) N
  have h₂ : 2*NG ∣ K*N :=
    (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero _)) hG)).trans
      (dvd_mul_right K _)
  have hcop (m : ℕ) (hm : m ∣ K*N) : (p:ℕ).Coprime m :=
    p.property.coprime_iff_not_dvd.mpr (fun h => hn (h.trans hm))
  exact ⟨hcop _ h₁, hcop _ h₂, (quadraticTwist_trace_sq E hd hs (hcop _ h₁) (hcop _ (hds.trans h₁))).symm⟩

/-- Theorem 3.1 on an infinite family having bounded-conductor quadratic
twist representatives. No adjoint lower bound is an input for this family. -/
theorem theorem3_1_for_bounded_twist_family {ι : Type*} (F : TateLevelFrickeForms)
    (curve : ι → RationalCurve) (B : ℕ) (hreps : ∀ i, ∃ e : ℤ, e ≠ 0 ∧
      Squarefree e.natAbs ∧ e.natAbs ∣ 2 * curveAlgorithmicConductor (curve i) ∧
      curveAlgorithmicConductor (twistAt (curve i) e) ≤ B)
    (hL : Hypothesis12 F.paperDoubleDirichlet) :
    HasUniformTwistBounds (fun i => curveAlgorithmicConductor (curve i))
      (fun i d => F.bsdInvariants.centralValue (twistAt (curve i) d)) := by
  let M : FirstMomentInputs F.paperDoubleDirichlet := .ofFrickeForms F.bsdFrickeForms
    curveAlgorithmicConductor_dvd_leastIntegralDiscriminant F.incompleteAdjointResidue
    F.incompleteAdjointResidueClasses (F.paperSectors.centralFiniteOrder F.conductor_dvd_twice)
  have hres (δ : ℝ) (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ i,
      c * (F.bsdInvariants.conductor (curve i) : ℝ)^(-δ) ≤ M.residue (curve i) := by
    obtain ⟨c,hc,h⟩ := F.residue_lower_of_bounded_twist B hδ
    refine ⟨c,hc,fun i => ?_⟩
    obtain ⟨e,he,hs,hd,hB⟩ := hreps i
    exact h _ _ he hs hd hB
  have hN (E : RationalCurve) : F.bsdInvariants.conductor E = curveAlgorithmicConductor E := rfl
  simpa only [HasUniformTwistBounds, mul_zero, zero_add, hN] using
    theorem3_1_for_family_with_loss_of_residue_lower M curve hres (θ := 0) hL

end
end AbcLFunctions
