import AbcLFunctions.FreyEffectiveEndpoints
import AbcLFunctions.FreyWatkinsThreshold

/-! Recover the value of the full adjoint at one by approaching from the
Euler half-line, and transfer Watkins's numerical bound through the exact
finite Euler factors of (3.7). -/
namespace AbcLFunctions
open Filter Set
open scoped Topology
noncomputable section
namespace TateLevelFrickeForms

/-- Restoring a finite set of Euler factors to the incomplete adjoint at one. -/
def restoredAdjointValue (F : TateLevelFrickeForms) (E : RationalCurve) (bad : ℕ → List ℂ) : ℂ :=
  F.incompleteAdjoint E 1 * ∏ p ∈ (2 * F.bsdInvariants.conductor E).primeFactors,
    symmetricSquareEulerFactor bad p 1

/-- The complete Euler product on the real half-line has this precise limit
at one. Only the roots at the omitted primes enter the hypotheses. -/
theorem full_adjoint_euler_limit (F : TateLevelFrickeForms) (E : RationalCurve)
    (bad : ℕ → List ℂ) (hn : ∀ p ∈ (2 * F.bsdInvariants.conductor E).primeFactors,
      ∀ r ∈ bad p, ‖r‖ ≤ 1) :
    Tendsto (fun x : ℝ => ∏' p : Nat.Primes, symmetricSquareEulerFactor
      (actualAdjointRoots (I := F.bsdInvariants) E bad) p (x : ℂ))
      (𝓝[>] 1) (𝓝 (F.restoredAdjointValue E bad)) := by
  classical
  let m := 2 * F.bsdInvariants.conductor E
  let S := m.primeFactors
  let T := S.subtype Nat.Prime
  let factors (z : ℂ) := ∏ p ∈ S, symmetricSquareEulerFactor bad p z
  have hm : m ≠ 0 := mul_ne_zero (by decide) (F.bsdInvariants.conductor_pos E).ne'
  have hc : ContinuousAt factors 1 := by
    apply tendsto_finsetProd S
    intro p hp
    have h := differentiableOn_symmetricSquareEulerFactor bad ⟨p, Nat.prime_of_mem_primeFactors hp⟩
      (hn p hp) (show (0:ℝ) < 1/2 by norm_num)
    exact (h.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1/2:ℝ) < (1:ℂ).re by norm_num))).continuousAt
  have ht : Tendsto (fun x : ℝ => F.incompleteAdjoint E (x:ℂ) * factors (x:ℂ))
      (𝓝[>] 1) (𝓝 (F.restoredAdjointValue E bad)) :=
    by
      have hx : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
        simpa only [Complex.ofReal_one] using ((Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Ioi 1)).tendsto
      exact (((F.incompleteAdjoint_analytic E 1 (by norm_num)).continuousAt.tendsto.comp hx).mul (hc.tendsto.comp hx))
  apply ht.congr' (eventually_mem_nhdsWithin.mono ?_)
  intro x (hx : 1 < x)
  let extra (p : Nat.Primes) := if p ∈ T then symmetricSquareEulerFactor bad p (x:ℂ) else 1
  have hExtra : HasProd extra (factors (x : ℂ)) := by
    have h : HasProd extra (∏ p ∈ T, extra p) :=
      hasProd_prod_of_ne_finset_one (fun p hp => ite_eq_right hp)
    have he : (∏ p ∈ T, extra p) = factors (x : ℂ) := calc
      _ = ∏ p ∈ T, symmetricSquareEulerFactor bad p (x:ℂ) :=
        Finset.prod_congr rfl (fun p hp => ite_eq_left hp)
      _ = _ := Finset.prod_subtype_of_mem (fun p : ℕ => symmetricSquareEulerFactor bad p (x:ℂ)) (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rwa [he] at h
  have h := (F.incompleteAdjoint_hasProd E (s := (x:ℂ)) hx).mul hExtra
  refine h.tprod_eq.symm.trans (tprod_congr ?_)
  intro p
  have hmem : p ∈ T ↔ (p:ℕ) ∣ m := Finset.mem_subtype.trans (by simp [S,Nat.mem_primeFactors,p.property,hm])
  by_cases hd : (p:ℕ) ∣ m
  · have hcop : ¬(p:ℕ).Coprime m := fun hc => p.property.coprime_iff_not_dvd.mp hc hd
    dsimp only [m] at hcop
    simp [extra,hmem.mpr hd,symmetricSquareEulerFactor,actualAdjointRoots,hcop]
  · have hcop := p.property.coprime_iff_not_dvd.mpr hd
    dsimp only [m] at hcop
    simp only [extra,ite_eq_right (mt hmem.mp hd),mul_one,symmetricSquareEulerFactor,actualAdjointRoots,ite_eq_left hcop]

/-- Any full global continuation with the indicated real Euler product
takes the restored value at one, regardless of its construction. -/
theorem restoredAdjointValue_eq_of_global_euler (F : TateLevelFrickeForms) (E : RationalCurve)
    (bad : ℕ → List ℂ) (hn : ∀ p ∈ (2 * F.bsdInvariants.conductor E).primeFactors,
      ∀ r ∈ bad p, ‖r‖ ≤ 1) (L : ℂ → ℂ) (hL : ContinuousAt L 1)
    (he : ∀ x : ℝ, 1 < x → L (x : ℂ) = ∏' p : Nat.Primes, symmetricSquareEulerFactor
      (actualAdjointRoots (I := F.bsdInvariants) E bad) p (x : ℂ)) :
    F.restoredAdjointValue E bad = L 1 := by
  have hx : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa only [Complex.ofReal_one] using
      ((Complex.continuous_ofReal.continuousAt (x := (1:ℝ))).continuousWithinAt (s := Ioi 1)).tendsto
  exact tendsto_nhds_unique (F.full_adjoint_euler_limit E bad hn)
    ((hL.tendsto.comp hx).congr' (eventually_mem_nhdsWithin.mono he))

theorem eulerFactor_norm_mul_inverse {p : ℕ} (hp : p.Prime)
    (bad : ℕ → List ℂ) (hn : ∀ r ∈ bad p, ‖r‖ ≤ 1) :
    ‖symmetricSquareEulerFactor bad p 1‖ * adjointInverseFactor p (bad p) = 1 := by
  have hne (r : ℂ) (hr : r ∈ bad p) : 1-r/(p:ℂ) ≠ 0 := by
    have hlt : ‖r / (p:ℂ)‖ < 1 := by
      rw [norm_div,Complex.norm_natCast,div_lt_one (by exact_mod_cast hp.pos)]
      exact (hn r hr).trans_lt (by exact_mod_cast hp.one_lt)
    intro he
    rw [← sub_eq_zero.mp he,norm_one] at hlt
    exact lt_irrefl _ hlt
  simp only [symmetricSquareEulerFactor, Complex.cpow_neg_one, ← div_eq_mul_inv, adjointInverseFactor]
  generalize hl : bad p = l
  rw [hl] at hne
  clear hl
  induction l with
  | nil => simp
  | cons r l ih =>
    simp only [List.map_cons,List.prod_cons,norm_mul,norm_inv]
    rw [mul_mul_mul_comm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hne r (List.mem_cons_self ..))),
      one_mul,ih (fun z hz => hne z (List.mem_cons_of_mem _ hz))]

/-- Exact real-valued form of (3.7). Taking norms avoids a separate local
classification of the ramified Euler factors. -/
theorem incompleteAdjointResidue_eq_restored (F : TateLevelFrickeForms) (E : RationalCurve)
    (bad : ℕ → List ℂ) (hn : ∀ p ∈ (2 * F.bsdInvariants.conductor E).primeFactors,
      ∀ r ∈ bad p, ‖r‖ ≤ 1) :
    F.incompleteAdjointResidue E = ‖F.restoredAdjointValue E bad‖ *
      ∏ p ∈ (2 * F.bsdInvariants.conductor E).primeFactors,
        (1-(p:ℝ)⁻¹) * adjointInverseFactor p (bad p) := by
  let S := (2 * F.bsdInvariants.conductor E).primeFactors
  have h : (∏ p ∈ S, ‖symmetricSquareEulerFactor bad p 1‖) *
      (∏ p ∈ S, adjointInverseFactor p (bad p)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one (fun p hp => eulerFactor_norm_mul_inverse (Nat.prime_of_mem_primeFactors hp) bad (hn p hp))
  have hr : ((F.incompleteAdjoint E 1).re : ℂ) = F.incompleteAdjoint E 1 :=
    Complex.ext rfl (F.incompleteAdjoint_real_at_one E).symm
  have hnorm : ‖F.incompleteAdjoint E 1‖ = (F.incompleteAdjoint E 1).re := by
    conv_lhs => rw [← hr,Complex.norm_of_nonneg (F.incompleteAdjoint_nonneg_at_one E)]
  simp only [restoredAdjointValue,norm_mul,norm_prod,Finset.prod_mul_distrib,hnorm,incompleteAdjointResidue]
  change _ = _ * (∏ p ∈ S, _) * (_ * ∏ p ∈ S, _)
  rw [mul_mul_mul_comm, h,mul_one]

/-- Equation (3.7) for a family once Watkins's numerical theorem for its
complete Euler product and the bounded-adjoint-conductor estimate are supplied.
The small-conductor estimate need only hold on this family. -/
theorem residue_lower_of_watkins_numerical (F : TateLevelFrickeForms)
    {ι : Type*} (E : ι → RationalCurve) (bad : ι → ℕ → List ℂ) (Q : ι → ℕ)
    (hQ : ∀ i, Q i ≤ (curveAlgorithmicConductor (E i))^2)
    (hd : ∀ i p, p ∈ (2*curveAlgorithmicConductor (E i)).primeFactors → (bad i p).length ≤ 3)
    (hn : ∀ i p, p ∈ (2*curveAlgorithmicConductor (E i)).primeFactors → ∀ r ∈ bad i p, ‖r‖ ≤ 1)
    (hW : ∀ i, 142 ≤ Q i → 0.033 / Real.log (Q i : ℝ) ≤ ‖F.restoredAdjointValue (E i) (bad i)‖)
    (hs : ∃ a : ℝ, 0 < a ∧ ∀ i, Q i < 142 → a ≤ ‖F.restoredAdjointValue (E i) (bad i)‖) :
    ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧ ∀ i,
      c*(curveAlgorithmicConductor (E i) : ℝ)^(-δ) ≤ F.incompleteAdjointResidue (E i) := by
  obtain ⟨a,ha,hs⟩ := hs
  let D : SymmetricSquareLocalData (fun i => curveAlgorithmicConductor (E i))
      (fun i => F.incompleteAdjointResidue (E i)) :=
    { adjConductor := Q, adjValue := fun i => ‖F.restoredAdjointValue (E i) (bad i)‖
      inverseRoots := bad, adjConductor_le := hQ, local_degree := hd, local_unit := hn
      residue_eq := fun i => F.incompleteAdjointResidue_eq_restored (E i) (bad i) (hn i)
      watkinsBound := ⟨0.033,by norm_num,hW⟩
      adjValue_pos := by
        intro i
        by_cases h : Q i < 142
        · exact ha.trans_le (hs i h)
        · have hQ' : (1:ℝ) < Q i := by exact_mod_cast (show 1 < Q i by omega)
          exact (div_pos (by norm_num) (Real.log_pos hQ')).trans_le (hW i (by omega)) }
  exact D.uniform_lower_of_small_bound ⟨a,ha,hs⟩
    (fun i => Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero (E i)))

/-- On Frey curves the bounded-conductor alternative needs only the
exclusion of odd multiplicative primes above 141 when the adjoint conductor
is small. Bounded elliptic levels are handled by the existing Sturm argument. -/
theorem frey_residue_lower_of_watkins_numerical (F : TateLevelFrickeForms)
    (bad : {t : AbcTriple // ¬IsIntegral ℤ (freyJ t)} → ℕ → List ℂ)
    (Q : {t : AbcTriple // ¬IsIntegral ℤ (freyJ t)} → ℕ)
    (hQ : ∀ t, Q t ≤ (curveAlgorithmicConductor (freyCurve t.val))^2)
    (hd : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors → (bad t p).length ≤ 3)
    (hn : ∀ t p, p ∈ (2*curveAlgorithmicConductor (freyCurve t.val)).primeFactors → ∀ r ∈ bad t p, ‖r‖ ≤ 1)
    (hW : ∀ t, 142 ≤ Q t → 0.033 / Real.log (Q t : ℝ) ≤ ‖F.restoredAdjointValue (freyCurve t.val) (bad t)‖)
    (hs : ∀ t, Q t < 142 → ∀ p, p.Prime → p ≠ 2 → p ∣ t.val.a*t.val.b*t.val.c → p ≤ 141) :
    F.EventualFreyResidueLower := by
  let T := {t : AbcTriple // ¬IsIntegral ℤ (freyJ t)}
  let U := {t : T // 142 ≤ Q t}
  have hl := F.residue_lower_of_watkins_numerical (ι := U) (fun t => freyCurve t.val.val)
    (fun t => bad t.val) (fun t => Q t.val) (fun t => hQ t.val) (fun t => hd t.val) (fun t => hn t.val)
    (fun t => hW t.val) ⟨1,zero_lt_one,fun t ht => False.elim ((Nat.not_lt.mpr t.property) ht)⟩
  intro δ hδ
  obtain ⟨c,hc,h⟩ := hl δ hδ
  refine ⟨2^8*Nat.factorial 141,c,hc,fun t hj hN => ?_⟩
  let i : T := ⟨t,hj⟩
  have hi : 142 ≤ Q i := by
    by_contra! hsmall
    have hdiv := frey_conductor_dvd_of_odd_bad_support t (Nat.factorial_ne_zero 141) fun p hp hp₂ hb =>
      Nat.dvd_factorial hp.pos (hs i hsmall p hp hp₂ hb)
    exact Nat.not_lt_of_ge (Nat.le_of_dvd (Nat.mul_pos (by decide : 0 < (2:ℕ)^8) (Nat.factorial_pos _)) hdiv) hN
  exact h ⟨i,hi⟩

end TateLevelFrickeForms
end
end AbcLFunctions

