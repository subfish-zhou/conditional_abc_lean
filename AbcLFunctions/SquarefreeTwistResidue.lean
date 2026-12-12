import AbcLFunctions.AdjointTwistComparison
import AbcLFunctions.SectorConductorRatio

/-! Transfer the estimate of Lemma 3.3 through a quadratic twist of
squarefree conductor. The twisting parameter and both conductors may grow. -/

namespace AbcLFunctions
open Set
noncomputable section

/-- At odd good primes of E the conductor exponent of its twist equals
twice the valuation of the twisting parameter. Squarefreeness forces both
to vanish there. -/
theorem squarefree_twist_conductor_support (E : RationalCurve) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (hG : Squarefree (curveAlgorithmicConductor (twistAt E d))) :
    d.natAbs ∣ 2*curveAlgorithmicConductor E ∧
    curveAlgorithmicConductor (twistAt E d) ∣ 2*curveAlgorithmicConductor E := by
  let M := 2*curveAlgorithmicConductor E
  let G := twistAt E d
  have hM : 0 < M := Nat.mul_pos (by decide) (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E))
  have localZero (p : ℕ) (hp : p.Prime) (hc : p.Coprime M) :
      d.natAbs.factorization p = 0 ∧ (curveAlgorithmicConductor G).factorization p = 0 := by
    obtain ⟨v,hv⟩ := rationalPlacePrime_cover p hp
    have hcop := Nat.coprime_mul_iff_right.mp hc
    have hodd : rationalPlacePrime v ≠ 2 := by
      rw [hv]; exact fun he => (hp.coprime_iff_not_dvd.mp hcop.1) (dvd_of_eq he)
    have hg := (rationalPlaceGoodAt_iff_not_dvd_curveAlgorithmicConductor E v).mpr
      (hv ▸ hp.coprime_iff_not_dvd.mp hcop.2)
    have h := curveOggExponent_twistAt_at_good_odd E hd hs v hodd hg
    rw [← curveAlgorithmicConductor_factorization _ (rationalPlacePrime_prime v),hv] at h
    have h₁ := hG.natFactorization_le_one p
    dsimp only [G]
    omega
  have divide (k : ℕ) (hk : Squarefree k)
      (h : ∀ p : ℕ, p.Prime → p.Coprime M → k.factorization p = 0) : k ∣ M := by
    have sub : k.primeFactors ⊆ M.primeFactors := by
      intro p hp
      obtain ⟨hpr,hpk,_⟩ := Nat.mem_primeFactors.mp hp
      refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hM.ne'⟩
      by_contra hn
      have hz := h p hpr (hpr.coprime_iff_not_dvd.mpr hn)
      have hpos := hpr.factorization_pos_of_dvd hk.ne_zero hpk
      omega
    rw [← Nat.prod_primeFactors_of_squarefree hk]
    exact (Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd M)
  exact ⟨divide _ hs (fun p hp hc => (localZero p hp hc).1),
    divide _ hG (fun p hp hc => (localZero p hp hc).2)⟩

/-- Any small-power lower bound for the entire squarefree-conductor family
extends with a single family constant to every curve possessing such a twist. -/
theorem TateLevelFrickeForms.residue_lower_of_squarefree_twist (F : TateLevelFrickeForms)
    (H : ∀ η : ℝ, 0 < η → ∃ b : ℝ, 0 < b ∧ ∀ G : RationalCurve,
      Squarefree (curveAlgorithmicConductor G) →
      b*(curveAlgorithmicConductor G:ℝ)^(-η) ≤ F.incompleteAdjointResidue G)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : RationalCurve) (d : ℤ), d ≠ 0 → Squarefree d.natAbs →
      Squarefree (curveAlgorithmicConductor (twistAt E d)) →
      c*(curveAlgorithmicConductor E:ℝ)^(-δ) ≤ F.incompleteAdjointResidue E := by
  let η := δ/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨b,hb,hbase⟩ := H η hη
  obtain ⟨a,ha,hdel⟩ := primeFactorProduct_lower (b := 128) hη (by norm_num)
  refine ⟨(b*a)*(2:ℝ)^(-δ),by positivity,fun E d hd hs hG => ?_⟩
  let G := twistAt E d
  let n := curveAlgorithmicConductor E
  let m := 2*n
  let S := m.primeFactors
  have hn : 0 < n := Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero E)
  have hm : 0 < m := Nat.mul_pos (by decide) hn
  have hm₀ : (0:ℝ) < m := Nat.cast_pos.mpr hm
  obtain ⟨hds,hGs⟩ := squarefree_twist_conductor_support E hd hs hG
  have hcomp := F.incompleteAdjoint_one_compare E G S (by
    intro p hnot
    have hnd : ¬(p:ℕ) ∣ m := fun h => hnot (Nat.mem_primeFactors.mpr ⟨p.property,h,hm.ne'⟩)
    have hc := p.property.coprime_iff_not_dvd.mpr hnd
    have hcG := p.property.coprime_iff_not_dvd.mpr (fun h => hnd (dvd_trans h hGs))
    have hcd := p.property.coprime_iff_not_dvd.mpr (fun h => hnd (dvd_trans h hds))
    exact ⟨hc,Nat.coprime_mul_iff_right.mpr ⟨(Nat.coprime_mul_iff_right.mp hc).1,hcG⟩,
      (quadraticTwist_trace_sq E hd hs hc hcd).symm⟩)
  have hsmall : b*(m:ℝ)^(-η) ≤ 64^S.card * ‖F.incompleteAdjoint E 1‖ := by
    have hg₀ : (0:ℝ) < curveAlgorithmicConductor G :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (curveAlgorithmicConductor_ne_zero G))
    have hgM : (curveAlgorithmicConductor G:ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm hGs
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hg₀ hgM (neg_nonpos.mpr hη.le)) hb.le).trans
      ((hbase G hG).trans ((F.incompleteAdjointResidue_le_norm G).trans hcomp))
  let density := ∏ p ∈ S, (1-(p:ℝ)⁻¹)
  have hlocal := hdel m hm S (fun _ h => h) (fun p => (1-(p:ℝ)⁻¹)/64) (by
    intro p hp
    have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith [inv_anti₀ (by norm_num : (0:ℝ)<2) hp₂])
  rw [Finset.prod_div_distrib,Finset.prod_const] at hlocal
  change a*(m:ℝ)^(-η) ≤ density / 64^S.card at hlocal
  have hdens := (le_div_iff₀ (by positivity : (0:ℝ) < 64^S.card)).mp hlocal
  have hval : (b*(m:ℝ)^(-η))*(a*(m:ℝ)^(-η)) ≤ F.incompleteAdjointResidue E := calc
    _ ≤ (64^S.card*‖F.incompleteAdjoint E 1‖)*(a*(m:ℝ)^(-η)) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    _ = ‖F.incompleteAdjoint E 1‖ * (a*(m:ℝ)^(-η)*64^S.card) := by ring
    _ ≤ ‖F.incompleteAdjoint E 1‖ * density := mul_le_mul_of_nonneg_left hdens (norm_nonneg _)
    _ = _ := by
      have hr : F.incompleteAdjoint E 1 = ((F.incompleteAdjoint E 1).re:ℂ) :=
        Complex.ext rfl (F.incompleteAdjoint_real_at_one E)
      change ‖F.incompleteAdjoint E 1‖ * density = (F.incompleteAdjoint E 1).re * density
      congr 1
      nth_rw 1 [hr]
      exact Complex.norm_of_nonneg (F.incompleteAdjoint_nonneg_at_one E)
  apply le_trans (le_of_eq _) hval
  calc
    _ = (b*a)*(m:ℝ)^(-δ) := by
      dsimp only [m,n]; rw [Nat.cast_mul,Nat.cast_ofNat,Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; ring
    _ = _ := by rw [show -δ = -η + -η by dsimp [η]; ring, Real.rpow_add hm₀]; ring

end
end AbcLFunctions
