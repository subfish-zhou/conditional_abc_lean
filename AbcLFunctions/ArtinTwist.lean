import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

/-! Inertia-invariant codimension bounds for a scalar twist. The weighted
form allows the usual nonnegative weights of the ramification filtration. -/

open scoped BigOperators

namespace AbcLFunctions

section Local

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]

/-- Tensoring by a one-dimensional character, in a scalar realization. -/
def scalarTwist (ρ : Representation K G V) (χ : G →* Kˣ) : Representation K G V where
  toFun x := (χ x : K) • ρ x
  map_one' := by simp
  map_mul' g h := by
    ext v
    change (χ (g * h) : K) • ρ (g * h) v =
      (χ g : K) • ρ g ((χ h : K) • ρ h v)
    simp [map_mul, smul_smul]

/-- The conductor contribution of a one-dimensional character on a subgroup. -/
noncomputable def characterInertiaDefect (χ : G →* Kˣ) (H : Subgroup G) : ℕ := by
  classical
  exact if ∀ h : H, χ h = 1 then 0 else 1

/-- Codimension of the invariants of the indicated subgroup. -/
noncomputable def inertiaDefect (ρ : Representation K G V) (H : Subgroup G) : ℕ :=
  Module.finrank K V -
    Module.finrank K (Representation.invariants (ρ.comp H.subtype : Representation K H V))

theorem restrict_scalarTwist_eq (ρ : Representation K G V) (χ : G →* Kˣ)
    (H : Subgroup G) (hχ : ∀ h : H, χ h = 1) :
    (scalarTwist ρ χ).comp H.subtype = ρ.comp H.subtype := by
  ext h v
  change (χ (h : G) : K) • ρ h v = ρ h v
  rw [hχ h, Units.val_one, one_smul]

/-- The local conductor inequality at one term of the ramification filtration. -/
theorem inertiaDefect_scalarTwist_le (ρ : Representation K G V) (χ : G →* Kˣ)
    (H : Subgroup G) :
    inertiaDefect (scalarTwist ρ χ) H ≤
      inertiaDefect ρ H + Module.finrank K V * characterInertiaDefect χ H := by
  classical
  by_cases hχ : ∀ h : H, χ h = 1
  · unfold inertiaDefect characterInertiaDefect
    rw [restrict_scalarTwist_eq ρ χ H hχ, ite_eq_left hχ, mul_zero, add_zero]
  · unfold characterInertiaDefect
    rw [ite_eq_right hχ, mul_one]
    exact (Nat.sub_le _ _).trans (Nat.le_add_left _ _)

/-- The weighted sum of invariant codimensions for a finite portion of a
ramification filtration. The first item can give the inertia contribution. -/
noncomputable def weightedArtinDefect {ι : Type*} (ρ : Representation K G V)
    (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i * (inertiaDefect ρ (H i) : ℝ)

noncomputable def weightedCharacterDefect {ι : Type*} (χ : G →* Kˣ)
    (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ) : ℝ :=
  ∑ i ∈ S, w i * (characterInertiaDefect χ (H i) : ℝ)

/-- (a(ρ ⊗ χ) ≤ a(ρ) + (dim V) a(χ)) for Artin contributions measured on a
common filtration with nonnegative weights. -/
theorem weightedArtinDefect_scalarTwist_le {ι : Type*} (ρ : Representation K G V)
    (χ : G →* Kˣ) (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    weightedArtinDefect (scalarTwist ρ χ) S H w ≤
      weightedArtinDefect ρ S H w + (Module.finrank K V : ℝ) * weightedCharacterDefect χ S H w := by
  unfold weightedArtinDefect weightedCharacterDefect
  calc
    _ ≤ ∑ i ∈ S, w i * ((inertiaDefect ρ (H i) : ℝ) +
        (Module.finrank K V : ℝ) * (characterInertiaDefect χ (H i) : ℝ)) := by
      apply Finset.sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast inertiaDefect_scalarTwist_le ρ χ (H i))
        (hw i hi)
    _ = _ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring

/-- An unramified scalar twist leaves the local weighted conductor unchanged. -/
theorem weightedArtinDefect_scalarTwist_eq_of_trivial {ι : Type*}
    (ρ : Representation K G V) (χ : G →* Kˣ) (S : Finset ι)
    (H : ι → Subgroup G) (w : ι → ℝ)
    (hχ : ∀ i ∈ S, ∀ x : H i, χ x = 1) :
    weightedArtinDefect (scalarTwist ρ χ) S H w = weightedArtinDefect ρ S H w := by
  unfold weightedArtinDefect
  apply Finset.sum_congr rfl
  intro i hi
  unfold inertiaDefect
  rw [restrict_scalarTwist_eq ρ χ (H i) (hχ i hi)]

end Local

/-- Assemble the rank-two local conductor bounds into a divisibility of conductors. -/
theorem conductor_dvd_of_twist_exponents {N Ntwist Q : ℕ}
    (hN : N ≠ 0) (hNd : Ntwist ≠ 0) (hQ : Q ≠ 0)
    (hp : ∀ p : ℕ, p.Prime →
      Ntwist.factorization p ≤ N.factorization p + 2 * Q.factorization p) :
    Ntwist ∣ N * Q ^ 2 := by
  apply (Nat.factorization_le_iff_dvd hNd (mul_ne_zero hN (pow_ne_zero _ hQ))).mp
  intro p
  by_cases hp' : p.Prime
  · rw [Nat.factorization_mul hN (pow_ne_zero _ hQ), Nat.factorization_pow]
    simpa using hp p hp'
  · simp [Nat.factorization_eq_zero_of_not_prime, hp']

end AbcLFunctions
