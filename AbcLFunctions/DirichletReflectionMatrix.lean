import AbcLFunctions.DirichletSector
import AbcLFunctions.Projection

/-! Finite character recombination for the (b)-reflection in §2.3. -/

open scoped BigOperators

namespace AbcLFunctions.DirichletSide

noncomputable section

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
variable {ι : Type*}

/-- A double Dirichlet family with a character factor on the square classes. -/
def characterIndexedSum (classOf : ι → G) (term : ProjectionChar G → ι → ℂ)
    (ψ ξ : ProjectionChar G) : ℂ :=
  ∑' i, ξ (Additive.ofMul (classOf i)) * term ψ i

/-- The (w)-reflection matrix written with additive character multiplication. -/
def wReflectionMatrix (A : ProjectionChar G → G → ℂ)
    (u : ProjectionChar G → ProjectionChar G → ℂ) (ψ ξ : ProjectionChar G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ *
    ∑ C : G, ∑ eta : ProjectionChar G, A ψ C * eta (Additive.ofMul C) * u ψ (ξ + eta)

/-- If the individual (w)-summands reflect with a multiplier constant on their
square class, recombining the classes produces the matrix (M_b) of (2.4). -/
theorem characterIndexedSum_reflect
    (hG : ∀ g : G, g ^ (2 : ℕ) = 1) (classOf : ι → G)
    (before after : ProjectionChar G → ι → ℂ) (A : ProjectionChar G → G → ℂ)
    (hreflect : ∀ ψ i, before ψ i = A ψ (classOf i) * after ψ i)
    (hSum : ∀ ψ ξ : ProjectionChar G,
      Summable (fun i => ξ (Additive.ofMul (classOf i)) * after ψ i))
    (ψ ξ : ProjectionChar G) :
    characterIndexedSum classOf before ψ ξ =
      wReflectionMatrix A (characterIndexedSum classOf after) ψ ξ := by
  classical
  let v (i : ι) := ξ (Additive.ofMul (classOf i)) * after ψ i
  let vC (C : G) (i : ι) := if classOf i = C then v i else 0
  have hPartial (C : G) : Summable (vC C) := by
    refine ((hSum ψ ξ).indicator {i | classOf i = C}).congr (fun i => ?_)
    change ({j | classOf j = C}.indicator v) i = vC C i
    by_cases h : classOf i = C <;> simp [vC, h]
  have hProjSum (η : ProjectionChar G) :
      Summable (fun i => η (Additive.ofMul (classOf i)) * v i) := by
    convert hSum ψ (ξ + η) using 1
    funext i
    change _ = (ξ (Additive.ofMul (classOf i)) * η (Additive.ofMul (classOf i))) * after ψ i
    dsimp [v]
    ring
  have hpoint (i : ι) :
      ξ (Additive.ofMul (classOf i)) * before ψ i = ∑ C, A ψ C * vC C i := by
    rw [hreflect]
    rw [Finset.sum_eq_single (classOf i)]
    · simp [vC, v]
      ring
    · intro x _ hx
      simp [vC, Ne.symm hx]
    · simp
  have hC (C : G) : ∑' i, vC C i =
      (Fintype.card G : ℂ)⁻¹ * ∑ eta : ProjectionChar G,
        eta (Additive.ofMul C) * characterIndexedSum classOf after ψ (ξ + eta) := by
    rw [show (∑' i, vC C i) = ∑' i, (if classOf i = C then v i else 0) by rfl]
    rw [project_tsum_of_exponent_two hG classOf v C hProjSum]
    congr 1
    apply Finset.sum_congr rfl
    intro eta _
    congr 1
    unfold characterIndexedSum
    apply tsum_congr
    intro i
    change _ = (ξ (Additive.ofMul (classOf i)) * eta (Additive.ofMul (classOf i))) * after ψ i
    dsimp [v]
    ring
  unfold characterIndexedSum wReflectionMatrix
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum (fun C _ => (hPartial C).mul_left (A ψ C))]
  simp_rw [tsum_mul_left, hC]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  rw [mul_left_comm, Finset.mul_sum]
  apply congrArg (fun a : ℂ => (Fintype.card G : ℂ)⁻¹ * a)
  apply Finset.sum_congr rfl
  intro eta _
  simp only [characterIndexedSum, mul_assoc]

end

end AbcLFunctions.DirichletSide
