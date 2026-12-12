import AbcLFunctions.ActualAdjointConductor
import AbcLFunctions.WatkinsEulerFourthPower
import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.Algebra.Polynomial.Homogenize

/-! Artin conductor comparison via products of invariant binary forms. -/
namespace AbcLFunctions
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Products of a d-dimensional space of one-variable polynomials span a
space of dimension at least 2d−1. Dehomogenization gives the same estimate
for binary forms of a fixed degree. -/
theorem twice_finrank_le_of_polynomial_products (W U : Submodule K K[X])
    [FiniteDimensional K W] [FiniteDimensional K U]
    (B : ℕ) (hB : ∀ p : W, (p : K[X]).natDegree ≤ B)
    (hmul : ∀ p ∈ W, ∀ q ∈ W, p*q ∈ U) :
    2 * Module.finrank K W ≤ Module.finrank K U + 1 := by
  classical
  by_cases h0 : W = ⊥
  · rw [Submodule.finrank_eq_zero.mpr h0]; omega
  let S := (Finset.range (B+1)).filter (fun n => ∃ p : W, (p : K[X]) ≠ 0 ∧ (p : K[X]).natDegree = n)
  have hS (p : W) (hp : (p:K[X]) ≠ 0) : (p:K[X]).natDegree ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB _)), p, hp, rfl⟩
  have hs : S.Nonempty := by
    obtain ⟨p,hp,hp'⟩ := W.ne_bot_iff.mp h0
    exact ⟨_,hS ⟨p,hp⟩ hp'⟩
  obtain ⟨f,hf,df⟩ := (Finset.mem_filter.mp (S.min'_mem hs)).2
  obtain ⟨g,hg,dg⟩ := (Finset.mem_filter.mp (S.max'_mem hs)).2
  let T : (W × W) →ₗ[K] U := {
    toFun := fun x => ⟨(f:K[X])*x.1+(g:K[X])*x.2,
      U.add_mem (hmul _ f.property _ x.1.property) (hmul _ g.property _ x.2.property)⟩
    map_add' := fun x y => by apply Subtype.ext; change _ * (_+_) + _ * (_+_) = _; simp [mul_add]; ring
    map_smul' := fun c x => by apply Subtype.ext; simp [smul_add] }
  let lc : T.ker →ₗ[K] K := (Polynomial.lcoeff K (S.min' hs)).comp
    (W.subtype.comp ((LinearMap.snd K W W).comp T.ker.subtype))
  have hker : ∀ x : T.ker, lc x = 0 → x = 0 := by
    intro x hx
    obtain ⟨⟨p,q⟩,ht⟩ := x
    have he : (f:K[X])*(p:K[X]) + (g:K[X])*(q:K[X]) = 0 := congrArg Subtype.val ht
    have hc : (q:K[X]).coeff (S.min' hs) = 0 := hx
    have hq : (q:K[X]) = 0 := by
      by_contra hq'
      have hgp := mul_ne_zero hg hq'
      have hp' : (p:K[X]) ≠ 0 := fun h => hgp (by simpa [h] using he)
      have heq := congrArg Polynomial.natDegree (eq_neg_of_add_eq_zero_left he)
      rw [natDegree_mul hf hp', natDegree_neg, natDegree_mul hg hq', df, dg] at heq
      have hmin := S.min'_le _ (hS q hq')
      have hmax := S.le_max' _ (hS p hp')
      have hd : (q:K[X]).natDegree = S.min' hs := by omega
      rw [← hd, coeff_natDegree] at hc
      exact hq' (leadingCoeff_eq_zero.mp hc)
    have hp : (p:K[X]) = 0 := (mul_eq_zero.mp (by simpa [hq] using he)).resolve_left hf
    exact Subtype.ext (Prod.ext (Subtype.ext hp) (Subtype.ext hq))
  have hinj : Function.Injective lc := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply hker
    change ((x.val.2 : K[X]) - (y.val.2 : K[X])).coeff _ = 0
    exact (coeff_sub _ _ _).trans (sub_eq_zero.mpr hxy)
  have hk := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hk
  have hd := T.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hd
  have hr := T.range.finrank_le
  omega

/-- The action on binary forms by linear substitution, in the monomial basis. -/
def binaryFormSubstitution (M : Matrix (Fin 2) (Fin 2) K) :
    MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  MvPolynomial.aeval fun i => ∑ j, MvPolynomial.C (M j i) * MvPolynomial.X j

@[simp] theorem binaryFormSubstitution_one :
    binaryFormSubstitution (1 : Matrix (Fin 2) (Fin 2) K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [binaryFormSubstitution, Matrix.one_apply]

theorem binaryFormSubstitution_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    binaryFormSubstitution (M*N) = (binaryFormSubstitution M).comp (binaryFormSubstitution N) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [binaryFormSubstitution, Fin.sum_univ_two, Matrix.mul_apply, map_add, map_mul]
  ring

/-- The fixed homogeneous binary forms of degree n, written in their affine chart. -/
def fixedBinaryForms {G : Type*} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (I : Subgroup G) (n : ℕ) : Submodule K K[X] where
  carrier := {P | P ∈ degreeLT K (n+1) ∧ ∀ g ∈ I, binaryFormSubstitution (ρ g) (P.homogenize n) = P.homogenize n}
  zero_mem' := ⟨Submodule.zero_mem _, by simp⟩
  add_mem' := fun hp hq => ⟨Submodule.add_mem _ hp.1 hq.1,
    fun g hg => by simp only [homogenize_add, map_add, hp.2 g hg, hq.2 g hg]⟩
  smul_mem' := fun a p hp => ⟨Submodule.smul_mem _ a hp.1,
    fun g hg => by simp only [homogenize_smul, map_smul, hp.2 g hg]⟩

private theorem fixedBinaryForms_le {G : Type*} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (I : Subgroup G) (n : ℕ) : fixedBinaryForms ρ I n ≤ degreeLT K (n+1) := fun _ h => h.1

instance {G : Type*} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G) (n : ℕ) :
    FiniteDimensional K (fixedBinaryForms ρ I n) :=
  FiniteDimensional.of_injective (Submodule.inclusion (fixedBinaryForms_le ρ I n))
    (Submodule.inclusion_injective _)

private theorem fixedBinaryForms_natDegree {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) K}
    {I : Subgroup G} {n : ℕ} {p : K[X]} (hp : p ∈ fixedBinaryForms ρ I n) : p.natDegree ≤ n := by
  by_cases h : p = 0
  · simp [h]
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt h).mpr (mem_degreeLT.mp hp.1))

theorem fixedBinaryForms_mul {G : Type*} [Group G] {ρ : G →* Matrix (Fin 2) (Fin 2) K}
    {I : Subgroup G} {m n : ℕ} {p q : K[X]} (hp : p ∈ fixedBinaryForms ρ I m)
    (hq : q ∈ fixedBinaryForms ρ I n) : p*q ∈ fixedBinaryForms ρ I (m+n) := by
  have hdp := fixedBinaryForms_natDegree hp
  have hdq := fixedBinaryForms_natDegree hq
  constructor
  · apply mem_degreeLT.mpr
    exact (degree_le_of_natDegree_le (natDegree_mul_le.trans (Nat.add_le_add hdp hdq))).trans_lt
      (Nat.cast_lt.mpr (Nat.lt_succ_self _))
  · intro g hg
    simp only [homogenize_mul _ _ hdp hdq, map_mul, hp.2 g hg, hq.2 g hg]

private theorem finrank_fixedBinaryForms_le {G : Type*} [Group G] (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (I : Subgroup G) (n : ℕ) : Module.finrank K (fixedBinaryForms ρ I n) ≤ n+1 := by
  have h := LinearMap.finrank_le_finrank_of_injective
    (Submodule.inclusion_injective (fixedBinaryForms_le ρ I n))
  simpa only [Module.finrank_eq_card_basis (degreeLT.basis K (n+1)), Fintype.card_fin] using h

/-- The comparison holds separately on every ramification group, including
groups with nonsemisimple action. -/
theorem fourth_inertiaDefect_le_twice_square {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G) :
    5 - Module.finrank K (fixedBinaryForms ρ I 4) ≤
      2 * (3 - Module.finrank K (fixedBinaryForms ρ I 2)) := by
  have h := twice_finrank_le_of_polynomial_products (fixedBinaryForms ρ I 2) (fixedBinaryForms ρ I 4) 2
    (fun p => fixedBinaryForms_natDegree (ρ := ρ) (I := I) (n := 2) p.property)
    (fun _ hp _ hq => fixedBinaryForms_mul (ρ := ρ) (I := I) (m := 2) (n := 2) hp hq)
  have h₂ := finrank_fixedBinaryForms_le ρ I 2
  have h₄ := finrank_fixedBinaryForms_le ρ I 4
  omega

noncomputable def AdjointLocalArtinAction.symmetricPowerExponent (A : AdjointLocalArtinAction) (n : ℕ) : ℝ :=
  letI := A.coefficientField
  letI := A.groupInstance
  ∑ i ∈ A.layers, A.weight i * ((n+1 - Module.finrank A.coefficients (fixedBinaryForms A.action (A.ramification i) n) : ℕ) : ℝ)

theorem AdjointLocalArtinAction.fourthExponent_le (A : AdjointLocalArtinAction) :
    A.symmetricPowerExponent 4 ≤ 2 * A.symmetricPowerExponent 2 := by
  let := A.coefficientField
  let := A.groupInstance
  unfold symmetricPowerExponent
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := fourth_inertiaDefect_le_twice_square A.action (A.ramification i)
  have hr : ((5 - Module.finrank A.coefficients (fixedBinaryForms A.action (A.ramification i) 4) : ℕ) : ℝ) ≤
    2 * ((3 - Module.finrank A.coefficients (fixedBinaryForms A.action (A.ramification i) 2) : ℕ) : ℝ) := by exact_mod_cast h
  simpa only [mul_left_comm (2 : ℝ)] using mul_le_mul_of_nonneg_left hr (A.weight_nonneg i hi)

theorem symmetricFourthConductor_dvd_square {Q Q₄ : ℕ} (hQ : Q ≠ 0) (hQ₄ : Q₄ ≠ 0)
    (A : Nat.Primes → AdjointLocalArtinAction)
    (h₂ : ∀ p : Nat.Primes, (Q.factorization p : ℝ) = (A p).symmetricPowerExponent 2)
    (h₄ : ∀ p : Nat.Primes, (Q₄.factorization p : ℝ) = (A p).symmetricPowerExponent 4) :
    Q₄ ∣ Q^2 := by
  apply adjointConductor_dvd_square_of_local_exponents hQ hQ₄
  intro p hp
  let v : Nat.Primes := ⟨p,hp⟩
  have h := (A v).fourthExponent_le
  rw [← h₂ v, ← h₄ v] at h
  exact_mod_cast h

/-- Construct Watkins's conductor-bounded data from actual local Artin formulas
for the two even symmetric powers of the same two-dimensional action. -/
def WatkinsFourthPowerEulerInputs.ofLocalArtinConductors {Q Q₄ : ℕ} {V : ℝ}
    {D : AdjointLData (Q : ℝ) V} (H : WatkinsFourthPowerEulerInputs D)
    (hQ : Q ≠ 0) (hconductor : H.conductor = Q₄)
    (A : Nat.Primes → AdjointLocalArtinAction)
    (h₂ : ∀ p : Nat.Primes, (Q.factorization p : ℝ) = (A p).symmetricPowerExponent 2)
    (h₄ : ∀ p : Nat.Primes, (Q₄.factorization p : ℝ) = (A p).symmetricPowerExponent 4) :
    WatkinsFourthPowerEulerData D where
  toWatkinsFourthPowerEulerInputs := H
  conductor_le := by
    have hp := H.conductor_pos
    rw [hconductor] at hp ⊢
    have hn : 0 < Q₄ := by exact_mod_cast hp
    exact_mod_cast Nat.le_of_dvd (pow_pos (Nat.pos_of_ne_zero hQ) 2)
      (symmetricFourthConductor_dvd_square hQ hn.ne' A h₂ h₄)

end
end AbcLFunctions
