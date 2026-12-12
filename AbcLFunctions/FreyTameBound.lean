import AbcLFunctions.FreyGoodTateInertia
import AbcLFunctions.EllipticTateBasis

namespace AbcLFunctions
open scoped Pointwise TensorProduct
noncomputable section
open Classical

/-- Two spanning vectors give three spanning monomials in the symmetric square. -/
theorem symmetric_square_rank_le_three_of_spanning_pair {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (u v : V) (spans : ∀ w, ∃ a b : K, w = a • u + b • v) :
    Module.finrank K ↥((LinearMap.range (SymmetricAlgebra.ι K V))^2 :
      Submodule K (SymmetricAlgebra K V)) ≤ 3 := by
  let i := SymmetricAlgebra.ι K V
  let x := i u
  let y := i v
  let S : Finset (SymmetricAlgebra K V) := {x*x, x*y, y*y}
  let L := Submodule.span K ({x,y} : Set _)
  have hL : LinearMap.range i ≤ L := by
    rintro _ ⟨w,rfl⟩
    obtain ⟨a,b,rfl⟩ := spans w
    rw [map_add,i.map_smul,i.map_smul]
    exact L.add_mem (L.smul_mem _ (Submodule.subset_span (by simp [x])))
      (L.smul_mem _ (Submodule.subset_span (by simp [y])))
  have hspan : LinearMap.range i ^ 2 ≤ Submodule.span K (S : Set _) := by
    calc
      _ ≤ L * L := by rw [pow_two]; gcongr
      _ ≤ _ := by
        rw [show L = _ from rfl, Submodule.span_mul_span]
        apply Submodule.span_mono
        rintro z ⟨u,hu,v,hv,rfl⟩
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [S,mul_comm]
  apply (Submodule.finrank_mono hspan).trans
  apply (finrank_span_finset_le_card S).trans
  dsimp [S]
  have h₁ := Finset.card_insert_le (x*y) {y*y}
  have h₂ := Finset.card_insert_le (x*x) {x*y,y*y}
  simp only [Finset.card_singleton] at h₁
  omega

/-- The tame conductor exponent is at most three at every prime; its support
at odd primes was identified by the inertia computation. -/
theorem freySymmetricSquareTameExponent_le_three (t : AbcTriple) (p : ℕ) [Fact p.Prime] :
    freySymmetricSquareTameExponent t p ≤ 3 := by
  let W := (freyCurve t).val.baseChange (PadicAlgCl p)
  let : (freyCurve t).val.IsElliptic := (freyCurve t).property
  obtain ⟨b⟩ := elliptic_twoAdicTate_basis W
  let S := twoAdicTateSymmetricSquare (freyGeometricPoints t p)
  have : Module.Finite ℚ_[2] S := freySymmetricSquare_finite t p
  exact (Submodule.finrank_quotient_le (freySymmetricSquareInertiaInvariants t p)).trans
    (symmetric_square_rank_le_three_of_spanning_pair ((b.baseChange ℚ_[2]) 0) ((b.baseChange ℚ_[2]) 1) (fun w => by
      let c := b.baseChange ℚ_[2]
      exact ⟨c.repr w 0,c.repr w 1,by simpa only [Fin.sum_univ_two] using (c.sum_repr w).symm⟩))

/-- The product of the actual odd tame Artin factors divides the cube of the elliptic level. -/
theorem freyOddBadTameConductor_dvd_conductor_cube (t : AbcTriple) :
    freyOddBadTameConductor t ∣ (curveAlgorithmicConductor (freyCurve t))^3 := by
  let P := (t.a*t.b*t.c).primeFactors.erase 2
  have hrad : ∏ p ∈ P, p ∣ curveAlgorithmicConductor (freyCurve t) := by
    apply Finset.prod_primes_dvd
    · intro p hp
      exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2)
    · intro p hp
      obtain ⟨h₂,hm⟩ := Finset.mem_erase.mp hp
      have h := Nat.prime_of_mem_primeFactors hm
      apply (h.dvd_iff_one_le_factorization (curveAlgorithmicConductor_ne_zero _)).mpr
      rw [freyCurve_algorithmicConductor_factorization_odd t h h₂,
        ite_eq_left (Nat.dvd_of_mem_primeFactors hm)]
  apply dvd_trans _ (pow_dvd_pow_of_dvd hrad 3)
  rw [← Finset.prod_pow]
  apply Finset.prod_dvd_prod_of_dvd
  intro p hp
  have h := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
  let : Fact p.Prime := ⟨h⟩
  simpa only [dite_eq_left h] using pow_dvd_pow p (freySymmetricSquareTameExponent_le_three t p)

end
end AbcLFunctions
