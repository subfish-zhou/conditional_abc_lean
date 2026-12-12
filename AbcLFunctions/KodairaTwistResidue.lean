import AbcLFunctions.KodairaTwistEuler

/-! Removing all primes above three of type I₀* by a single quadratic twist.
The omitted adjoint products differ by precisely their good Euler factors. -/

namespace AbcLFunctions
open Set Filter
open scoped Topology
noncomputable section

private theorem unit_twist_conductor_iff (E : RationalCurve) (p : Nat.Primes)
    {d : ℕ} (hd : d ≠ 0) (hodd : p.val ≠ 2) (hu : ¬ p.val ∣ d) :
    p.val ∣ curveAlgorithmicConductor (twistAt E (d : ℤ)) ↔ p.val ∣ curveAlgorithmicConductor E := by
  obtain ⟨v,hv⟩ := rationalPlacePrime_cover p.val p.property
  have h := rationalPlaceGoodAt_nat_unit_twist_iff E v hd (hv.symm ▸ hodd) (hv.symm ▸ hu)
  simpa only [rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor, hv, not_iff_not] using h

private theorem selected_coprime (E : RationalCurve) (p : Nat.Primes) (hd : p.val ∣ iStarZeroTwist E) :
    p.val.Coprime (2 * curveAlgorithmicConductor (twistAt E (iStarZeroTwist E : ℤ))) := by
  obtain ⟨hp,_,ht⟩ := (dvd_iStarZeroTwist_iff_type E p).mp hd
  apply p.property.coprime_iff_not_dvd.mpr
  intro h
  rcases p.property.dvd_mul.mp h with h₂ | hb
  · have := (Nat.prime_dvd_prime_iff_eq p.property Nat.prime_two).mp h₂
    omega
  · exact (Finset.mem_filter.mp ((dvd_iStarZeroTwist_conductor_iff E p hp).mp hb)).2.2 p.property ht

private theorem unselected_coprime_iff (E : RationalCurve) (p : Nat.Primes)
    (hu : ¬ p.val ∣ iStarZeroTwist E) :
    p.val.Coprime (2 * curveAlgorithmicConductor (twistAt E (iStarZeroTwist E : ℤ))) ↔
      p.val.Coprime (2 * curveAlgorithmicConductor E) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  apply and_congr_right
  intro h₂
  have hodd : p.val ≠ 2 := fun h => (p.property.coprime_iff_not_dvd.mp h₂) (by rw [h])
  simp only [p.property.coprime_iff_not_dvd, unit_twist_conductor_iff E p
    (iStarZeroTwist_squarefree_dvd E).1.ne_zero hodd hu]

private abbrev omittedRoot (F : TateLevelFrickeForms) (E : RationalCurve) :=
  actualAdjointRoots (I := F.bsdInvariants) E (fun _ => [])

private theorem twist_factor_eq (F : TateLevelFrickeForms) (E : RationalCurve)
    (p : Nat.Primes) (s : ℂ) :
    symmetricSquareEulerFactor (omittedRoot F E) p s *
      (if p.val ∣ iStarZeroTwist E then symmetricSquareEulerFactor (adjointRootsAboveThree E) p s else 1) =
    symmetricSquareEulerFactor (omittedRoot F (twistAt E (iStarZeroTwist E : ℤ))) p s := by
  by_cases hd : p.val ∣ iStarZeroTwist E
  · obtain ⟨hgt,hb,ht⟩ := (dvd_iStarZeroTwist_iff_type E p).mp hd
    have hn : ¬ p.val.Coprime (2 * F.bsdInvariants.conductor E) :=
      fun hc => p.property.coprime_iff_not_dvd.mp hc (dvd_mul_of_dvd_right hb 2)
    have h₁ : symmetricSquareEulerFactor (omittedRoot F E) p s = 1 := by
      simp [symmetricSquareEulerFactor, omittedRoot, actualAdjointRoots, hn]
    rw [h₁, one_mul, ite_eq_left hd]
    exact iStarZero_eulerFactor_eq_twist F E p hgt hb ht s
  · rw [ite_eq_right hd, mul_one]
    have hg := unselected_coprime_iff E p hd
    by_cases hc : p.val.Coprime (2 * curveAlgorithmicConductor E)
    · obtain ⟨hs,_⟩ := iStarZeroTwist_squarefree_dvd E
      have ht := quadraticTwist_trace_sq E (Int.natCast_ne_zero.mpr hs.ne_zero)
        (by simpa only [Int.natAbs_natCast] using hs) hc
        (by simpa only [Int.natAbs_natCast] using p.property.coprime_iff_not_dvd.mpr hd)
      exact incompleteAdjointFactor_eq_of_trace_sq F E _ p hc (hg.mpr hc) ht.symm s
    · have hcg : ¬ p.val.Coprime (2 * F.bsdInvariants.conductor (twistAt E (iStarZeroTwist E : ℤ))) := mt hg.mp hc
      change ¬ p.val.Coprime (2 * F.bsdInvariants.conductor E) at hc
      simp [symmetricSquareEulerFactor, omittedRoot, actualAdjointRoots, hc, hcg]

/-- On the entire positive half-plane the incomplete adjoint of the twist equals the
original incomplete adjoint times exactly the Euler factors recovered at the selected primes. -/
theorem TateLevelFrickeForms.incompleteAdjoint_iStarZeroTwist (F : TateLevelFrickeForms)
    (E : RationalCurve) {s : ℂ} (hs : 0 < s.re) :
    F.incompleteAdjoint (twistAt E (iStarZeroTwist E : ℤ)) s =
      F.incompleteAdjoint E s * ∏ p ∈ (iStarZeroTwist E).primeFactors,
        symmetricSquareEulerFactor (adjointRootsAboveThree E) p s := by
  classical
  let G := twistAt E (iStarZeroTwist E : ℤ)
  let S := (iStarZeroTwist E).primeFactors
  let T := S.subtype Nat.Prime
  let f (p : ℕ) (u : ℂ) := symmetricSquareEulerFactor (adjointRootsAboveThree E) p u
  have hmem (p : Nat.Primes) : p ∈ T ↔ p.val ∣ iStarZeroTwist E :=
    Finset.mem_subtype.trans (by simp [S, Nat.mem_primeFactors, p.property, (iStarZeroTwist_squarefree_dvd E).1.ne_zero])
  have hright (u : ℂ) (hu : 1 < u.re) :
      F.incompleteAdjoint G u = F.incompleteAdjoint E u * ∏ p ∈ S, f p u := by
    let extra (p : Nat.Primes) := if p ∈ T then f p u else 1
    have hExtra : HasProd extra (∏ p ∈ S, f p u) := by
      have h : HasProd extra (∏ p ∈ T, extra p) :=
        hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right hp)
      have he : (∏ p ∈ T, extra p) = ∏ p ∈ S, f p u := calc
        _ = ∏ p ∈ T, f p u := Finset.prod_congr rfl fun p hp => ite_eq_left hp
        _ = _ := Finset.prod_subtype_of_mem (fun p : ℕ => f p u) fun p hp => Nat.prime_of_mem_primeFactors hp
      rwa [he] at h
    have h := (F.incompleteAdjoint_hasProd E hu).mul hExtra
    rw [← (F.incompleteAdjoint_hasProd G hu).tprod_eq, ← h.tprod_eq]
    apply tprod_congr
    intro p
    simpa only [extra, hmem, f] using (twist_factor_eq F E p u).symm
  have hf : AnalyticOnNhd ℂ (fun u => ∏ p ∈ S, f p u) {u : ℂ | 0 < u.re} := by
    intro u hu
    simp_rw [← Finset.prod_apply]
    apply Finset.analyticAt_prod
    intro p hp
    have hu' : 0 < u.re := hu
    have hd := differentiableOn_symmetricSquareEulerFactor (adjointRootsAboveThree E)
      ⟨p, Nat.prime_of_mem_primeFactors hp⟩ (adjointRootsAboveThree_bounds E p).2 (show 0 < u.re/2 by positivity)
    exact hd.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re) u (by dsimp; linarith)
  have hn : F.incompleteAdjoint G =ᶠ[𝓝 (2 : ℂ)] fun u => F.incompleteAdjoint E u * ∏ p ∈ S, f p u := by
    filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) Complex.continuous_re).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)] with u hu
    exact hright u hu
  exact (F.incompleteAdjoint_analytic G).eqOn_of_preconnected_of_eventuallyEq
    ((F.incompleteAdjoint_analytic E).mul hf) (convex_halfSpace_re_gt (0:ℝ)).isPreconnected
    (show (2:ℂ) ∈ {u : ℂ | 0 < u.re} by norm_num) hn hs

private theorem omitted_primes_partition (E : RationalCurve) :
    let G := twistAt E (iStarZeroTwist E : ℤ)
    let U := (2 * curveAlgorithmicConductor G).primeFactors
    let S := (iStarZeroTwist E).primeFactors
    Disjoint U S ∧ (2 * curveAlgorithmicConductor E).primeFactors = U ∪ S := by
  dsimp only
  let G := twistAt E (iStarZeroTwist E : ℤ)
  have mem (D : RationalCurve) (p : Nat.Primes) :
      p.val ∈ (2 * curveAlgorithmicConductor D).primeFactors ↔ ¬p.val.Coprime (2 * curveAlgorithmicConductor D) := by
    simp [Nat.mem_primeFactors, p.property, p.property.coprime_iff_not_dvd, curveAlgorithmicConductor_ne_zero]
  constructor
  · apply Finset.disjoint_left.mpr
    intro p hg hs
    let q : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hs⟩
    exact ((mem G q).mp hg) (selected_coprime E q (Nat.dvd_of_mem_primeFactors hs))
  · ext p
    by_cases hp : p.Prime
    · let q : Nat.Primes := ⟨p,hp⟩
      rw [Finset.mem_union]
      by_cases hd : p ∣ iStarZeroTwist E
      · have hE := (dvd_iStarZeroTwist_iff_type E q).mp hd
        exact iff_of_true (Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_right hE.2.1 2,
          mul_ne_zero (by decide) (curveAlgorithmicConductor_ne_zero _)⟩)
          (Or.inr (Nat.mem_primeFactors.mpr ⟨hp,hd,(iStarZeroTwist_squarefree_dvd E).1.ne_zero⟩))
      · have hn : p ∉ (iStarZeroTwist E).primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
        rw [or_iff_left hn]
        exact (mem E q).trans ((not_congr (unselected_coprime_iff E q hd).symm).trans (mem G q).symm)
    · simp [Finset.mem_union, Nat.mem_primeFactors, hp]

/-- Exact comparison of the two residues in Lemma 3.3. Each removed I₀* prime
contributes both its local density and its inverse symmetric-square factor. -/
theorem TateLevelFrickeForms.incompleteAdjointResidue_iStarZeroTwist (F : TateLevelFrickeForms)
    (E : RationalCurve) :
    F.incompleteAdjointResidue E = F.incompleteAdjointResidue (twistAt E (iStarZeroTwist E : ℤ)) *
      ∏ p ∈ (iStarZeroTwist E).primeFactors, (1-(p:ℝ)⁻¹) * adjointInverseFactor p (adjointRootsAboveThree E p) := by
  let G := twistAt E (iStarZeroTwist E : ℤ)
  let S := (iStarZeroTwist E).primeFactors
  let U := (2 * curveAlgorithmicConductor G).primeFactors
  let dens (p : ℕ) := 1 - (p:ℝ)⁻¹
  let invfac (p : ℕ) := adjointInverseFactor p (adjointRootsAboveThree E p)
  let loc (p : ℕ) := ‖symmetricSquareEulerFactor (adjointRootsAboveThree E) p 1‖
  have hcancel : (∏ p ∈ S, loc p) * ∏ p ∈ S, invfac p = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p hp => eulerFactor_norm_mul_inverse (Nat.prime_of_mem_primeFactors hp)
      (adjointRootsAboveThree E) (adjointRootsAboveThree_bounds E p).2
  have hreal (D : RationalCurve) : ‖F.incompleteAdjoint D 1‖ = (F.incompleteAdjoint D 1).re := by
    have hr : ((F.incompleteAdjoint D 1).re : ℂ) = F.incompleteAdjoint D 1 :=
      Complex.ext rfl (F.incompleteAdjoint_real_at_one D).symm
    conv_lhs => rw [← hr, Complex.norm_of_nonneg (F.incompleteAdjoint_nonneg_at_one D)]
  have he := congrArg norm (F.incompleteAdjoint_iStarZeroTwist E (s := 1) (by norm_num))
  rw [norm_mul, norm_prod, hreal, hreal] at he
  obtain ⟨hdis,hset⟩ := omitted_primes_partition E
  change (F.incompleteAdjoint E 1).re * (∏ p ∈ (2 * curveAlgorithmicConductor E).primeFactors, dens p) =
    ((F.incompleteAdjoint G 1).re * ∏ p ∈ U, dens p) * ∏ p ∈ S, dens p * invfac p
  change (F.incompleteAdjoint G 1).re = (F.incompleteAdjoint E 1).re * ∏ p ∈ S, loc p at he
  rw [hset, Finset.prod_union hdis, he, Finset.prod_mul_distrib]
  change _ = ((_ * ∏ p ∈ S, loc p) * ∏ p ∈ U, dens p) * ((∏ p ∈ S, dens p) * ∏ p ∈ S, invfac p)
  rw [show ∀ a b c d e : ℝ, (a*b*c)*(d*e) = a*(c*d)*(b*e) from by intros; ring, hcancel, mul_one]

/-- Transfer of a family estimate to arbitrary I₀* twists, with a uniform
loss measured only in the product of the twisting primes. -/
theorem TateLevelFrickeForms.incompleteAdjointResidue_iStarZeroTwist_lower (F : TateLevelFrickeForms)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
    F.incompleteAdjointResidue (twistAt E (iStarZeroTwist E : ℤ)) *
      (c * (iStarZeroTwist E : ℝ)^(-δ)) ≤ F.incompleteAdjointResidue E := by
  obtain ⟨c,hc,H⟩ := primeFactorProduct_lower (b := 16) hδ (by norm_num)
  refine ⟨c,hc,fun E => ?_⟩
  rw [F.incompleteAdjointResidue_iStarZeroTwist E]
  apply mul_le_mul_of_nonneg_left _ (F.incompleteAdjointResidue_pos _).le
  apply H _ (Nat.pos_of_ne_zero (iStarZeroTwist_squarefree_dvd E).1.ne_zero) _ (fun _ h => h)
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd := adjointInverseFactor_lower hpr.two_le (adjointRootsAboveThree_bounds E p).1
    (adjointRootsAboveThree_bounds E p).2
  have hhalf : (1/2:ℝ) ≤ 1 - (p:ℝ)⁻¹ := by
    have := inv_anti₀ (by norm_num : 0 < (2:ℝ)) (show (2:ℝ) ≤ p by exact_mod_cast hpr.two_le)
    linarith
  have hpow := (pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hhalf 3).trans hd
  exact (by norm_num : (16:ℝ)⁻¹ = (1/2)*(1/2)^3).le.trans (mul_le_mul hhalf hpow (by norm_num) (by linarith))

/-- No second untwisting is necessary. At an unselected prime the twist by a
unit preserves good reduction after the prime twist as well. -/
theorem iStarZeroTwist_representative (E : RationalCurve) :
    iStarZeroTwist (twistAt E (iStarZeroTwist E : ℤ)) = 1 := by
  let d := iStarZeroTwist E
  let G := twistAt E (d : ℤ)
  have hd := (iStarZeroTwist_squarefree_dvd E).1.ne_zero
  by_contra hne
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hne
  let q : Nat.Primes := ⟨p,hp⟩
  obtain ⟨hgt,hbad,ht⟩ := (dvd_iStarZeroTwist_iff_type G q).mp hdiv
  have hu : ¬p ∣ d := fun h => hp.coprime_iff_not_dvd.mp (selected_coprime E q h)
    (dvd_mul_of_dvd_right hbad 2)
  have hgt' : 3 < p := hgt
  have hodd : p ≠ 2 := by omega
  have hbadE := (unit_twist_conductor_iff E q hd hodd hu).mp hbad
  apply hu
  apply dvd_iStarZeroTwist_of_type E q hgt hbadE
  obtain ⟨v,hv⟩ := rationalPlacePrime_cover p hp
  have hq : (⟨rationalPlacePrime v,rationalPlacePrime_prime v⟩ : Nat.Primes) = q := Subtype.ext hv
  have hGgood := (primeTwist_goodAt_iff_IStar_zero G v (hv.symm ▸ hodd)).mpr (hq.symm ▸ ht)
  have hn : (p:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne_zero
  have hdn : (d:ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd
  have hcomm : twistAt G (p:ℤ) = twistAt (twistAt E (p:ℤ)) (d:ℤ) := by
    dsimp only [G]
    rw [twistAt_twistAt_eq_product E hdn hn, twistAt_twistAt_eq_product E hn hdn, mul_comm]
  rw [hv, hcomm] at hGgood
  have hEgood := (rationalPlaceGoodAt_nat_unit_twist_iff _ v hd (hv.symm ▸ hodd) (hv.symm ▸ hu)).mp hGgood
  have hh := (primeTwist_goodAt_iff_IStar_zero E v (hv.symm ▸ hodd)).mp (by rwa [hv])
  rwa [hq] at hh

/-- A family lower bound also covers every curve whose simultaneous I₀*
twist at primes above three belongs to that family. -/
theorem TateLevelFrickeForms.residue_lower_of_iStarZeroTwist_family (F : TateLevelFrickeForms)
    (S : Set RationalCurve)
    (H : ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ ∀ G ∈ S,
      a * (curveAlgorithmicConductor G : ℝ)^(-η) ≤ F.incompleteAdjointResidue G)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      twistAt E (iStarZeroTwist E : ℤ) ∈ S →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
    let η := δ/3
    let K : ℝ := 2^8 * 3^5
    have hη : 0 < η := by dsimp [η]; positivity
    have hK : 0 < K := by norm_num [K]
    obtain ⟨a,ha,hA⟩ := H η hη
    obtain ⟨b,hb,hB⟩ := F.incompleteAdjointResidue_iStarZeroTwist_lower hη
    refine ⟨a * K^(-η) * b, by positivity, fun E hES => ?_⟩
    let G := twistAt E (iStarZeroTwist E : ℤ)
    let N : ℝ := curveAlgorithmicConductor E
    have hN : 0 < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))
    have hG : (curveAlgorithmicConductor G : ℝ) ≤ K * N^2 := by
      dsimp only [K,N,G]
      exact_mod_cast (Nat.le_of_dvd (Nat.mul_pos (by decide) (adjointConductorAboveThree_pos E))
        (iStarZeroTwist_conductor_dvd E)).trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd
          (pow_pos (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)) 2) (adjointConductorAboveThree_dvd E)))
    have hd : (iStarZeroTwist E : ℝ) ≤ N := by
      dsimp only [N]
      exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)) (iStarZeroTwist_squarefree_dvd E).2
    have hGpow := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (curveAlgorithmicConductor_ne_zero G))) hG (neg_nonpos.mpr hη.le)
    have hdpow := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
      (iStarZeroTwist_squarefree_dvd E).1.ne_zero)) hd (neg_nonpos.mpr hη.le)
    have htw := (mul_le_mul_of_nonneg_left hGpow ha.le).trans (hA G hES)
    have h := (mul_le_mul htw (mul_le_mul_of_nonneg_left hdpow hb.le) (by positivity)
      (F.incompleteAdjointResidue_pos G).le).trans (hB E)
    apply le_trans (le_of_eq _) h
    change a * K^(-η) * b * N^(-δ) = (a * (K*N^2)^(-η)) * (b*N^(-η))
    rw [Real.mul_rpow hK.le (sq_nonneg N), ← Real.rpow_natCast_mul hN.le]
    rw [show -δ = (2:ℕ)*(-η)+(-η) by dsimp [η]; ring, Real.rpow_add hN]
    ring

/-- In Lemma 3.3, the uniform subpower estimate for all rational curves is
equivalent to the estimate on curves already stripped of the I₀* primes
above three. The conductor of the representative may be arbitrarily large. -/
theorem TateLevelFrickeForms.residue_lower_iff_iStarZeroTwist_one (F : TateLevelFrickeForms) :
    (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve,
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E) ↔
    (∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ E : RationalCurve, iStarZeroTwist E = 1 →
      c * (curveAlgorithmicConductor E : ℝ)^(-δ) ≤ F.incompleteAdjointResidue E) := by
  constructor
  · intro H δ hδ
    obtain ⟨c,hc,h⟩ := H δ hδ
    exact ⟨c,hc,fun E _ => h E⟩
  · intro H δ hδ
    obtain ⟨c,hc,h⟩ := F.residue_lower_of_iStarZeroTwist_family {G | iStarZeroTwist G = 1} H hδ
    exact ⟨c,hc,fun E => h E (iStarZeroTwist_representative E)⟩

end
end AbcLFunctions
