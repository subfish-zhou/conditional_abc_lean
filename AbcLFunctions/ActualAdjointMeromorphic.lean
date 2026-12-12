import AbcLFunctions.ActualAdjointEulerProduct
import AbcLFunctions.PrimitiveResidueOverlap

/-! Restore the finitely many omitted factors to the meromorphic continuation
constructed from the double Dirichlet series. -/

namespace AbcLFunctions

open DirichletSide
noncomputable section

private theorem meromorphic_adjoint_factor (roots : ℕ → List ℂ) {p : ℕ} (hp : p.Prime) :
    Meromorphic (symmetricSquareEulerFactor roots p) := by
  have hpow : Differentiable ℂ (fun z : ℂ => (p : ℂ)^(-z)) :=
    differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hp.ne_zero))
  intro z
  unfold symmetricSquareEulerFactor
  induction roots p with
  | nil => exact analyticAt_const.meromorphicAt
  | cons r l ih =>
    exact ((analyticAt_const.sub (analyticAt_const.mul (hpow.analyticAt z))).meromorphicAt.inv).mul ih

/-- Given the double-series continuation, every finite choice of ramified inverse roots
has a meromorphic completion agreeing with the full actual-Satake Euler product.
Holomorphy at the remaining possible poles and the functional equation require additional input. -/
theorem exists_cleared_actualAdjointEulerProduct_with_residue {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E) (bad : ℕ → List ℂ) :
    ∃ L G : ℂ → ℂ, Meromorphic L ∧ (∀ u, L u = G u / (u - 1)) ∧
      ((∀ p, p.Prime → ¬p.Coprime (2 * I.conductor E) → ∀ r ∈ bad p, ‖r‖ ≤ 1) →
        AnalyticOnNhd ℂ G {u : ℂ | 0 < u.re}) ∧
      ((∀ H : ℂ → ℂ, AnalyticOnNhd ℂ H {u : ℂ | 0 < u.re} → (∃ A : ℝ, ∀ s : ℂ, A < s.re →
          H s / (s-1) = ∏' p : Nat.Primes, symmetricSquareEulerFactor
            (actualAdjointRoots (I := I) E (fun _ => [])) p s) → H 1 = 0) → G 1 = 0) ∧ ∃ B : ℝ, ∀ u : ℂ, B < u.re →
      L u = ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p u := by
  classical
  obtain ⟨F, hFa, hF, B, he⟩ := exists_entire_cleared_incomplete_symmetricSquare D E hN
  let m := 2 * I.conductor E
  let T := m.primeFactors.subtype Nat.Prime
  let U := actualAdjointRoots (I := I) E (fun _ => [])
  let R := actualAdjointRoots (I := I) E bad
  let factors (u : ℂ) := ∏ p ∈ T, symmetricSquareEulerFactor R p u
  have hfactors : Meromorphic factors := by
    intro z
    dsimp only [factors]
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      simp only [Finset.prod_insert hp]
      exact (meromorphic_adjoint_factor R p.property z).mul ih
  have hdeg (p : ℕ) (_ : p.Prime) : (U p).length ≤ 3 := by
    dsimp only [U, actualAdjointRoots]; split <;> norm_num
  have hnorm (p : ℕ) (hp : p.Prime) (r : ℂ) (hr : r ∈ U p) : ‖r‖ ≤ 1 := by
    dsimp only [U, actualAdjointRoots] at hr
    split at hr
    next h =>
      obtain ⟨ha,hb⟩ := I.dirichletInputs.satake_norm E p hp h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [norm_pow, ha, hb]
    next => simp at hr
  have hinit (u : ℂ) (hu : B < u.re) : F u / (u * (u-1)) = ∏' p : Nat.Primes, symmetricSquareEulerFactor U p u := by
    rw [he u hu]
    apply tprod_congr
    intro p
    dsimp only [U, actualAdjointRoots, symmetricSquareEulerFactor]
    split <;> simp [symmetricSquareDenominator, mul_comm, mul_assoc]
  let G (u : ℂ) := F u / u * factors u
  refine ⟨(fun u => (F u / (u * (u-1))) * factors u), G, fun z => (hF z).mul (hfactors z),
    fun u => by simp only [G, div_eq_mul_inv, mul_inv_rev]; ring, ?_, ?_, max B 1, fun u hu => ?_⟩
  · intro hbad z (hz : 0 < z.re)
    have hz₀ : z ≠ 0 := fun he => by simp [he] at hz
    have hopen : IsOpen {u : ℂ | z.re / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
    apply ((hFa.analyticAt z).div analyticAt_id hz₀).mul
    dsimp only [factors]
    induction T using Finset.induction_on with
    | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (1 : ℂ)) z)
    | insert p T hp ih =>
      simp only [Finset.prod_insert hp]
      apply AnalyticAt.mul _ ih
      apply (differentiableOn_symmetricSquareEulerFactor R p ?_ (show 0 < z.re / 2 by linarith)).analyticOnNhd hopen z (show z.re / 2 < z.re by linarith)
      intro r hr
      dsimp only [R, actualAdjointRoots] at hr
      split at hr
      next h =>
        obtain ⟨ha,hb⟩ := I.dirichletInputs.satake_norm E p p.property h
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> simp [norm_pow, ha, hb]
      next h => exact hbad p p.property h r hr
  · intro kill
    have hvanish := kill (fun u => F u / u) (fun z (hz : 0 < z.re) =>
      (hFa.analyticAt z).div analyticAt_id (fun he => by simp [he] at hz)) ⟨B, fun u hu => by
        rw [div_div]; exact hinit u hu⟩
    change F 1 / 1 * factors 1 = 0
    change F 1 / 1 = 0 at hvanish
    rw [hvanish, zero_mul]
  have hgood := (multipliable_symmetricSquareEulerFactor U hdeg hnorm ((le_max_right B 1).trans_lt hu)).hasProd
  let extra (p : Nat.Primes) := if p ∈ T then symmetricSquareEulerFactor R p u else 1
  have hfinite : HasProd extra (factors u) := by
    have hh : HasProd extra (∏ p ∈ T, extra p) := hasProd_prod_of_ne_finset_one (s := T) (f := extra) (fun p hp => ite_eq_right hp)
    have heq : (∏ p ∈ T, extra p) = factors u := Finset.prod_congr rfl (fun p hp => ite_eq_left hp)
    rwa [heq] at hh
  have hprod := hgood.mul hfinite
  have hpoint (p : Nat.Primes) : symmetricSquareEulerFactor U p u * extra p = symmetricSquareEulerFactor R p u := by
    have hm : m ≠ 0 := mul_ne_zero (by decide) (I.conductor_pos E).ne'
    have hmem : p ∈ T ↔ (p : ℕ) ∣ m := by
      have hsub : (p : Subtype Nat.Prime) ∈ m.primeFactors.subtype Nat.Prime ↔ (p:ℕ) ∈ m.primeFactors := Finset.mem_subtype
      exact hsub.trans (by simp [Nat.mem_primeFactors, p.property, hm])
    by_cases h : (p:ℕ).Coprime m
    · have hp : p ∉ T := fun he => (p.property.coprime_iff_not_dvd.mp h) (hmem.mp he)
      change (p:ℕ).Coprime (2*I.conductor E) at h
      simp only [extra, ite_eq_right hp, mul_one, U, R, symmetricSquareEulerFactor, actualAdjointRoots, ite_eq_left h]
    · have hp : p ∈ T := hmem.mpr (not_not.mp (fun hh => h (p.property.coprime_iff_not_dvd.mpr hh)))
      change ¬(p:ℕ).Coprime (2*I.conductor E) at h
      simp only [extra, ite_eq_left hp, U, symmetricSquareEulerFactor, actualAdjointRoots, ite_eq_right h,
        List.map_nil, List.prod_nil, one_mul]
  change F u / (u * (u-1)) * factors u = _
  rw [hinit u ((le_max_left B 1).trans_lt hu)]
  exact hprod.tprod_eq.symm.trans (tprod_congr hpoint)

/-- In the positive half-plane the restored product has at most one simple pole. -/
theorem exists_cleared_actualAdjointEulerProduct {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E) (bad : ℕ → List ℂ) :
    ∃ L G : ℂ → ℂ, Meromorphic L ∧ (∀ u, L u = G u / (u - 1)) ∧
      ((∀ p, p.Prime → ¬p.Coprime (2 * I.conductor E) → ∀ r ∈ bad p, ‖r‖ ≤ 1) →
        AnalyticOnNhd ℂ G {u : ℂ | 0 < u.re}) ∧ ∃ B : ℝ, ∀ u : ℂ, B < u.re →
      L u = ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p u := by
  obtain ⟨L, G, hm, he, hG, _, hmatch⟩ := exists_cleared_actualAdjointEulerProduct_with_residue D E hN bad
  exact ⟨L, G, hm, he, hG, hmatch⟩

/-- The meromorphic continuation without restrictions on the restored local factors. -/
theorem exists_meromorphic_actualAdjointEulerProduct {I : CurveInvariants} (D : DoubleDirichlet I)
    (E : RationalCurve) (hN : curveAlgorithmicConductor E ∣ 2*I.conductor E) (bad : ℕ → List ℂ) :
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∃ B : ℝ, ∀ u : ℂ, B < u.re →
      L u = ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p u := by
  obtain ⟨L, _, hL, _, _, he⟩ := exists_cleared_actualAdjointEulerProduct D E hN bad
  exact ⟨L, hL, he⟩

end
end AbcLFunctions
