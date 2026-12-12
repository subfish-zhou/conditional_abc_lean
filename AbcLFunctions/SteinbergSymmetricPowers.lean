import AbcLFunctions.FourthPowerCoordinates
import Mathlib.Algebra.Polynomial.Roots

/-! Symmetric-power invariants for tame Steinberg inertia in an adapted basis. -/
namespace AbcLFunctions
open Polynomial Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private theorem constant_of_translation {P : K[X]} {u : K} (hu : u ≠ 0)
    (h : ∀ x : K, P.eval (x+u) = P.eval x) : P = C (P.eval 0) := by
  have hs (n : ℕ) : P.eval ((n:K)*u) = P.eval 0 := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul] using (h ((n:K)*u)).trans ih
  apply Polynomial.eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun n : ℕ => (n:K)*u) ?_).mono
  · rintro _ ⟨n,rfl⟩
    simpa only [Set.mem_ofPred_eq,eval_C] using hs n
  · intro i j hij
    exact_mod_cast mul_right_cancel₀ hu hij

private theorem constant_of_fixed_transvection {P : K[X]} {n : ℕ} (hd : P.natDegree ≤ n)
    {u : K} (hu : u ≠ 0)
    (h : binaryFormSubstitution (!![1,0;u,1]) (P.homogenize n) = P.homogenize n) :
    P = C (P.eval 0) := by
  apply constant_of_translation hu
  intro x
  have hcomp : (MvPolynomial.aeval ![x,1]).comp (binaryFormSubstitution (!![1,0;u,1])) =
      MvPolynomial.aeval ![x+u,1] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [binaryFormSubstitution,Fin.sum_univ_two]
  have he := congrArg (MvPolynomial.aeval ![x,1]) h
  change ((MvPolynomial.aeval ![x,1]).comp (binaryFormSubstitution (!![1,0;u,1]))) (P.homogenize n) = _ at he
  rw [hcomp,aeval_homogenize_of_eq_one hd _ (by simp),aeval_homogenize_of_eq_one hd _ (by simp)] at he
  simpa using he

/-- When inertia fixes the second variable and contains a nontrivial translation
of the first, its degree-n homogeneous invariants are exactly the powers of the
second variable. In the affine chart these are constant polynomials. -/
theorem fixedBinaryForms_eq_span_one_of_transvection {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G)
    (hline : ∀ g ∈ I, ρ g 0 1 = 0 ∧ ρ g 1 1 = 1)
    (htrans : ∃ g ∈ I, ∃ u : K, u ≠ 0 ∧ ρ g = !![1,0;u,1]) (n : ℕ) :
    fixedBinaryForms ρ I n = K ∙ (1 : K[X]) := by
  apply le_antisymm
  · intro P hP
    have hd : P.natDegree ≤ n := by
      by_cases hp : P = 0
      · simp [hp]
      exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp hP.1))
    obtain ⟨g,hg,u,hu,he⟩ := htrans
    have hinv := hP.2 g hg
    rw [he] at hinv
    rw [constant_of_fixed_transvection hd hu hinv]
    exact Submodule.mem_span_singleton.mpr ⟨P.eval 0,by simp [Polynomial.smul_eq_C_mul]⟩
  · apply Submodule.span_le.mpr
    intro P hP
    obtain rfl := Set.mem_singleton_iff.mp hP
    refine ⟨mem_degreeLT.mpr ?_,fun g hg => ?_⟩
    · rw [degree_one]; exact_mod_cast Nat.zero_lt_succ n
    · obtain ⟨h₀,h₁⟩ := hline g hg
      simp [binaryFormSubstitution,Fin.sum_univ_two,h₀,h₁]

/-- The tame conductor contribution in degree n is n, in particular 2 and 4
in the two symmetric powers appearing in Watkins's argument. -/
theorem symmetricPower_tameDefect_of_transvection {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G)
    (hline : ∀ g ∈ I, ρ g 0 1 = 0 ∧ ρ g 1 1 = 1)
    (htrans : ∃ g ∈ I, ∃ u : K, u ≠ 0 ∧ ρ g = !![1,0;u,1]) (n : ℕ) :
    n+1 - Module.finrank K (fixedBinaryForms ρ I n) = n := by
  rw [fixedBinaryForms_eq_span_one_of_transvection ρ I hline htrans n,
    finrank_span_singleton (one_ne_zero : (1:K[X]) ≠ 0)]
  omega

/-- Frobenius with eigenvalue d on the fixed line has eigenvalue d^n on
the degree-n inertia invariants, including both split and nonsplit signs. -/
theorem frobenius_on_steinberg_invariants {G : Type*} [Group G]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G)
    (hline : ∀ g ∈ I, ρ g 0 1 = 0 ∧ ρ g 1 1 = 1)
    (htrans : ∃ g ∈ I, ∃ u : K, u ≠ 0 ∧ ρ g = !![1,0;u,1]) (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) K) (hM : M 0 1 = 0)
    (P : K[X]) (hP : P ∈ fixedBinaryForms ρ I n) :
    binaryFormSubstitution M (P.homogenize n) = MvPolynomial.C ((M 1 1)^n) * P.homogenize n := by
  rw [fixedBinaryForms_eq_span_one_of_transvection ρ I hline htrans n] at hP
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp hP
  rw [← hc, Polynomial.smul_eq_C_mul, mul_one,homogenize_C]
  simp [binaryFormSubstitution,Fin.sum_univ_two,hM,mul_pow]
  ring

end
end AbcLFunctions
