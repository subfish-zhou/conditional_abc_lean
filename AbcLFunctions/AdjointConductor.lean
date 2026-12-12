import AbcLFunctions.ArtinTwist
import AbcLFunctions.SteinbergAdjoint
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Artin conductor contributions of the symmetric square at multiplicative reduction. -/

namespace AbcLFunctions

open Matrix

variable {K G : Type*} [Field K] [Group G]

/-- The symmetric square in the chosen basis, realized as a linear representation. -/
def binarySymmetricSquareRepresentation (ρ : G →* Matrix (Fin 2) (Fin 2) K) :
    Representation K G (Fin 3 → K) where
  toFun g := (binarySymmetricSquare (ρ g)).toLin'
  map_one' := by
    rw [map_one,
      (binarySymmetricSquare_eq_one_iff (1 : Matrix (Fin 2) (Fin 2) K)).2 (Or.inl rfl),
      Matrix.toLin'_one]
    rfl
  map_mul' g h := by
    rw [map_mul, binarySymmetricSquare_mul, Matrix.toLin'_mul]
    rfl

private def firstInvariantCoordinate (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (I : Subgroup G) :
    Representation.invariants ((binarySymmetricSquareRepresentation ρ).comp I.subtype) →ₗ[K] K where
  toFun v := v.1 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem firstInvariantCoordinate_injective [CharZero K]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G)
    {g : I} {z : K} (hz : z ≠ 0) (hρ : ρ g = !![1, z; 0, 1]) :
    Function.Injective (firstInvariantCoordinate ρ I) := by
  have hvanish (v : Representation.invariants ((binarySymmetricSquareRepresentation ρ).comp I.subtype)) :
      v.1 1 = 0 ∧ v.1 2 = 0 := by
    have hv := (Representation.mem_invariants _ v.1).mp v.2 g
    change binarySymmetricSquare (ρ g) *ᵥ v.1 = v.1 at hv
    rw [hρ] at hv
    exact (symmetricSquare_transvection_fixed_iff hz v.1).mp hv
  intro v w h
  apply Subtype.ext
  funext i
  obtain ⟨hv₁, hv₂⟩ := hvanish v
  obtain ⟨hw₁, hw₂⟩ := hvanish w
  fin_cases i
  · exact h
  · exact hv₁.trans hw₁.symm
  · exact hv₂.trans hw₂.symm

private theorem two_le_inertiaDefect_of_first_coordinate_injective
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G)
    (hinj : Function.Injective (firstInvariantCoordinate ρ I)) :
    2 ≤ inertiaDefect (binarySymmetricSquareRepresentation ρ) I := by
  have hd := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_self] at hd
  unfold inertiaDefect
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

/-- A single nontrivial inertia transvection forces a codimension of at least two. -/
theorem binarySymmetricSquare_inertiaDefect_ge_two [CharZero K]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G)
    (htransvection : ∃ (g : I) (z : K), z ≠ 0 ∧ ρ g = !![1, z; 0, 1]) :
    2 ≤ inertiaDefect (binarySymmetricSquareRepresentation ρ) I := by
  rcases htransvection with ⟨g, z, hz, hρ⟩
  exact two_le_inertiaDefect_of_first_coordinate_injective ρ I
    (firstInvariantCoordinate_injective ρ I hz hρ)

/-- If the entire inertia action is unipotent in this basis and is nontrivial,
the symmetric square's invariant subspace is a line. -/
theorem binarySymmetricSquare_inertiaDefect_eq_two [CharZero K]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G)
    (hall : ∀ g : I, ∃ z : K, ρ g = !![1, z; 0, 1])
    (htransvection : ∃ (g : I) (z : K), z ≠ 0 ∧ ρ g = !![1, z; 0, 1]) :
    inertiaDefect (binarySymmetricSquareRepresentation ρ) I = 2 := by
  rcases htransvection with ⟨g, z, hz, hρ⟩
  have hsurj : Function.Surjective (firstInvariantCoordinate ρ I) := by
    intro c
    let v : Fin 3 → K := Pi.single 0 c
    have hv : v ∈ Representation.invariants ((binarySymmetricSquareRepresentation ρ).comp I.subtype) := by
      apply (Representation.mem_invariants _ v).mpr
      intro h
      obtain ⟨a, ha⟩ := hall h
      change binarySymmetricSquare (ρ h) *ᵥ v = v
      rw [ha]
      by_cases ha₀ : a = 0
      · subst a
        have hm : (!![1, 0; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
          ext i j
          fin_cases i <;> fin_cases j <;> simp
        rw [(binarySymmetricSquare_eq_one_iff _).mpr (Or.inl hm), Matrix.one_mulVec]
      · exact (symmetricSquare_transvection_fixed_iff ha₀ v).mpr (by simp [v])
    exact ⟨⟨v, hv⟩, by change v 0 = c; simp [v]⟩
  have hd := (LinearEquiv.ofBijective (firstInvariantCoordinate ρ I)
    ⟨firstInvariantCoordinate_injective ρ I hz hρ, hsurj⟩).finrank_eq
  unfold inertiaDefect
  rw [hd, Module.finrank_self, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- The minor of the fixed-vector equations in coordinates one and two. -/
private def fixedCoordinateMinor {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) : R :=
  A 0 1 * A 1 2 - A 0 2 * (A 1 1 - 1)

private theorem fixedCoordinateMinor_map {R L : Type*} [CommRing R] [CommRing L]
    (f : R →+* L) (A : Matrix (Fin 3) (Fin 3) R) :
    fixedCoordinateMinor (A.map f) = f (fixedCoordinateMinor A) := by
  simp [fixedCoordinateMinor, Matrix.map_apply]

theorem binarySymmetricSquare_map {R L : Type*} [CommRing R] [CommRing L]
    (f : R →+* L) (A : Matrix (Fin 2) (Fin 2) R) :
    binarySymmetricSquare (A.map f) = (binarySymmetricSquare A).map f := by
  have ht : f 2 = 2 := by
    rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binarySymmetricSquare, Matrix.map_apply, ht]

private theorem zero_of_fixedCoordinateMinor_ne_zero {A : Matrix (Fin 3) (Fin 3) K}
    (hA : fixedCoordinateMinor A ≠ 0) {v : Fin 3 → K}
    (hv : A *ᵥ v = v) (hv₀ : v 0 = 0) : v = 0 := by
  have h₀ : A 0 1 * v 1 + A 0 2 * v 2 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv₀] using congrFun hv 0
  have h₁ : (A 1 1 - 1) * v 1 + A 1 2 * v 2 = 0 := by
    have h := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hv₀] at h
    linear_combination h
  have hx : v 1 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hA
    unfold fixedCoordinateMinor
    linear_combination A 1 2 * h₀ - A 0 2 * h₁
  have hy : v 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hA
    unfold fixedCoordinateMinor
    linear_combination A 0 1 * h₁ - (A 1 1 - 1) * h₀
  funext i
  fin_cases i
  exacts [hv₀, hx, hy]

/-- A nontrivial transvection on residual torsion already forces the required
Artin codimension in characteristic zero. The nonzero minor of the two fixed
equations lifts along any injective inclusion of the coefficient ring. -/
theorem binarySymmetricSquare_inertiaDefect_ge_two_of_residual_transvection
    {R k : Type*} [CommRing R] [Field k]
    (inclusion : R →+* K) (residue : R →+* k) (hinj : Function.Injective inclusion)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (I : Subgroup G) (g : I)
    (M : Matrix (Fin 2) (Fin 2) R) (hM : ρ g = M.map inclusion)
    {z : k} (hz : z ≠ 0) (h₂ : (2 : k) ≠ 0) (hred : M.map residue = !![1, z; 0, 1]) :
    2 ≤ inertiaDefect (binarySymmetricSquareRepresentation ρ) I := by
  have hdet : fixedCoordinateMinor (binarySymmetricSquare (ρ g)) ≠ 0 := by
    rw [hM, binarySymmetricSquare_map, fixedCoordinateMinor_map]
    have hredDet : residue (fixedCoordinateMinor (binarySymmetricSquare M)) = 2 * z ^ 2 := by
      rw [← fixedCoordinateMinor_map, ← binarySymmetricSquare_map, hred]
      simp [fixedCoordinateMinor, binarySymmetricSquare, pow_two, mul_assoc]
    have hnz : fixedCoordinateMinor (binarySymmetricSquare M) ≠ 0 := by
      intro h
      rw [h, map_zero] at hredDet
      exact (mul_ne_zero h₂ (pow_ne_zero 2 hz)) hredDet.symm
    exact fun h => hnz (hinj (h.trans (map_zero inclusion).symm))
  apply two_le_inertiaDefect_of_first_coordinate_injective ρ I
  intro v w h
  apply sub_eq_zero.mp
  apply Subtype.ext
  have hfixed := (Representation.mem_invariants _ (v - w).1).mp (v - w).2 g
  change binarySymmetricSquare (ρ g) *ᵥ (v - w).1 = (v - w).1 at hfixed
  exact zero_of_fixedCoordinateMinor_ne_zero hdet hfixed (sub_eq_zero.mpr h)

private theorem weightedArtinDefect_ge_two_of_inertia {ι V : Type*}
    [AddCommGroup V] [Module K V] (σ : Representation K G V)
    (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {i₀ : ι} (hi₀ : i₀ ∈ S) (hw₀ : w i₀ = 1)
    (hd : 2 ≤ inertiaDefect σ (H i₀)) :
    2 ≤ weightedArtinDefect σ S H w := by
  unfold weightedArtinDefect
  calc
    2 ≤ w i₀ * (inertiaDefect σ (H i₀) : ℝ) := by
      rw [hw₀, one_mul]
      exact_mod_cast hd
    _ ≤ _ := Finset.single_le_sum
      (f := fun i => w i * (inertiaDefect σ (H i) : ℝ))
      (fun i hi => mul_nonneg (hw i hi) (Nat.cast_nonneg _)) hi₀

/-- A nonnegative ramification sum whose inertia term has weight one is at
least two as soon as inertia contains a nontrivial transvection. -/
theorem binarySymmetricSquare_weightedArtinDefect_ge_two [CharZero K] {ι : Type*}
    (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) {i₀ : ι} (hi₀ : i₀ ∈ S) (hw₀ : w i₀ = 1)
    (htransvection : ∃ (g : H i₀) (z : K), z ≠ 0 ∧ ρ g = !![1, z; 0, 1]) :
    2 ≤ weightedArtinDefect (binarySymmetricSquareRepresentation ρ) S H w :=
  weightedArtinDefect_ge_two_of_inertia _ S H w hw hi₀ hw₀
    (binarySymmetricSquare_inertiaDefect_ge_two ρ (H i₀) htransvection)

/-- For a conductor whose local exponent is the Artin conductor of this
representation, the inertia transvection contributes a square prime factor. -/
theorem prime_sq_dvd_of_binarySymmetricSquare_artin [CharZero K] {ι : Type*}
    (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ)
    {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hw : ∀ i ∈ S, 0 ≤ w i) {i₀ : ι} (hi₀ : i₀ ∈ S) (hw₀ : w i₀ = 1)
    (htransvection : ∃ (g : H i₀) (z : K), z ≠ 0 ∧ ρ g = !![1, z; 0, 1])
    (hfactor : (N.factorization p : ℝ) =
      weightedArtinDefect (binarySymmetricSquareRepresentation ρ) S H w) :
    p ^ 2 ∣ N := by
  apply (hp.pow_dvd_iff_le_factorization hN).mpr
  exact_mod_cast hfactor ▸ binarySymmetricSquare_weightedArtinDefect_ge_two ρ S H w hw hi₀ hw₀ htransvection

/-- The square prime factor in the symmetric-square Artin conductor can
also be detected on residual torsion in odd characteristic. -/
theorem prime_sq_dvd_of_binarySymmetricSquare_residual_artin
    {R k ι : Type*} [CommRing R] [Field k]
    (inclusion : R →+* K) (residue : R →+* k) (hinj : Function.Injective inclusion)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (S : Finset ι) (H : ι → Subgroup G) (w : ι → ℝ)
    {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0)
    (hw : ∀ i ∈ S, 0 ≤ w i) {i₀ : ι} (hi₀ : i₀ ∈ S) (hw₀ : w i₀ = 1)
    (g : H i₀) (M : Matrix (Fin 2) (Fin 2) R) (hM : ρ g = M.map inclusion)
    {z : k} (hz : z ≠ 0) (h₂ : (2 : k) ≠ 0) (hred : M.map residue = !![1, z; 0, 1])
    (hfactor : (N.factorization p : ℝ) =
      weightedArtinDefect (binarySymmetricSquareRepresentation ρ) S H w) :
    p ^ 2 ∣ N := by
  have hd := binarySymmetricSquare_inertiaDefect_ge_two_of_residual_transvection
    inclusion residue hinj ρ (H i₀) g M hM hz h₂ hred
  apply (hp.pow_dvd_iff_le_factorization hN).mpr
  exact_mod_cast hfactor ▸ weightedArtinDefect_ge_two_of_inertia _ S H w hw hi₀ hw₀ hd

end AbcLFunctions
