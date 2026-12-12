import AbcLFunctions.EulerBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! The conductor-uniform residue estimate in Lemma 3.3. -/

open scoped BigOperators

namespace AbcLFunctions

/-- The symmetric-square matrix in the coordinates `x², xy, y²`. -/
def binarySymmetricSquare {K : Type*} [CommRing K]
    (M : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin 3) (Fin 3) K :=
  !![M 0 0 ^ 2, 2 * M 0 0 * M 0 1, M 0 1 ^ 2;
     M 0 0 * M 1 0, M 0 0 * M 1 1 + M 0 1 * M 1 0, M 0 1 * M 1 1;
     M 1 0 ^ 2, 2 * M 1 0 * M 1 1, M 1 1 ^ 2]

theorem binarySymmetricSquare_mul {K : Type*} [CommRing K]
    (A B : Matrix (Fin 2) (Fin 2) K) :
    binarySymmetricSquare (A * B) = binarySymmetricSquare A * binarySymmetricSquare B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [binarySymmetricSquare, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem binarySymmetricSquare_neg {K : Type*} [CommRing K]
    (M : Matrix (Fin 2) (Fin 2) K) :
    binarySymmetricSquare (-M) = binarySymmetricSquare M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [binarySymmetricSquare]

/-- A quadratic sign twist preserves the symmetric square. -/
theorem binarySymmetricSquare_sign_smul {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) {χ : K} (hχ : χ ^ 2 = 1) :
    binarySymmetricSquare (χ • M) = binarySymmetricSquare M := by
  have hχ' : χ ^ 2 = (1 : K) ^ 2 := by simpa only [one_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hχ' with h | h
  · rw [h, one_smul]
  · rw [h, neg_one_smul, binarySymmetricSquare_neg]

/-- The symmetric-square representation has kernel `{I, -I}` on 2×2 matrices. -/
theorem binarySymmetricSquare_eq_one_iff {K : Type*} [Field K]
    (M : Matrix (Fin 2) (Fin 2) K) :
    binarySymmetricSquare M = 1 ↔ M = 1 ∨ M = -1 := by
  have hI : binarySymmetricSquare (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [binarySymmetricSquare]
  constructor
  · intro h
    have ha : M 0 0 ^ 2 = 1 := by
      simpa [binarySymmetricSquare, Matrix.one_apply] using congrFun (congrFun h 0) 0
    have hb : M 0 1 = 0 := by
      have h' : M 0 1 ^ 2 = 0 := by
        simpa [binarySymmetricSquare, Matrix.one_apply] using congrFun (congrFun h 0) 2
      exact eq_zero_of_pow_eq_zero h'
    have hc : M 1 0 = 0 := by
      have h' : M 1 0 ^ 2 = 0 := by
        simpa [binarySymmetricSquare, Matrix.one_apply] using congrFun (congrFun h 2) 0
      exact eq_zero_of_pow_eq_zero h'
    have had : M 0 0 * M 1 1 = 1 := by
      simpa [binarySymmetricSquare, Matrix.one_apply, hb] using congrFun (congrFun h 1) 1
    have ha0 : M 0 0 ≠ 0 := by
      intro hz
      rw [hz, zero_pow (by norm_num : 2 ≠ 0)] at ha
      exact zero_ne_one ha
    have hd : M 1 1 = M 0 0 := by
      apply mul_left_cancel₀ ha0
      rw [← pow_two, ha, had]
    have ha' : M 0 0 ^ 2 = (1 : K) ^ 2 := by simpa only [one_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha' with hA | hA
    · left
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hA, hd, hb, hc]
    · right
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hA, hd, hb, hc]
  · rintro (rfl | rfl)
    · exact hI
    · rw [binarySymmetricSquare_neg, hI]

/-- On a subgroup where the symmetric square is trivial, the original
representation is a quadratic scalar character. Twisting by that character
makes the representation trivial on the subgroup. -/
theorem binarySymmetricSquare_trivial_untwist {G K : Type*} [Group G] [Field K]
    (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    (hρ : ∀ g, binarySymmetricSquare (ρ g) = 1) :
    ∃ χ : G →* K, ∀ g, χ g ^ 2 = 1 ∧ χ g • ρ g = 1 := by
  have hscalar (g : G) : ρ g = (ρ g 0 0) • 1 := by
    rcases (binarySymmetricSquare_eq_one_iff (ρ g)).mp (hρ g) with h | h <;> simp [h]
  have hoffdiag (g : G) : ρ g 0 1 = 0 := by
    have h := congrFun (congrFun (hscalar g) 0) 1
    simpa using h
  let χ : G →* K :=
    { toFun := fun g => ρ g 0 0
      map_one' := by simp
      map_mul' := fun g h => by
        rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [hoffdiag] }
  have hχ (g : G) : χ g ^ 2 = 1 := by
    change ρ g 0 0 ^ 2 = 1
    rcases (binarySymmetricSquare_eq_one_iff (ρ g)).mp (hρ g) with h | h <;> simp [h]
  refine ⟨χ, fun g => ⟨hχ g, ?_⟩⟩
  calc
    χ g • ρ g = χ g • (χ g • (1 : Matrix (Fin 2) (Fin 2) K)) :=
      congrArg (χ g • ·) (hscalar g)
    _ = 1 := by rw [smul_smul, ← pow_two, hχ, one_smul]

/-- The norm of the inverse local symmetric-square Euler factor at one. -/
noncomputable def adjointInverseFactor (p : ℕ) (roots : List ℂ) : ℝ :=
  (roots.map fun z => ‖1 - z / (p : ℂ)‖).prod

/-- Three inverse roots in the closed unit disk produce the finite-factor
bound used in Lemma 3.3. -/
theorem adjointInverseFactor_lower {p : ℕ} (hp : 2 ≤ p) {roots : List ℂ}
    (hdeg : roots.length ≤ 3) (hroot : ∀ z ∈ roots, ‖z‖ ≤ 1) :
    (1 - (p : ℝ)⁻¹) ^ (3 : ℕ) ≤ adjointInverseFactor p roots := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hInv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp'
  let a : ℝ := 1 - (p : ℝ)⁻¹
  have ha : 0 ≤ a := by dsimp only [a]; linarith
  have ha₁ : a ≤ 1 := by dsimp only [a]; exact sub_le_self _ (by positivity)
  have hfactor (z : ℂ) (hz : z ∈ roots) : a ≤ ‖1 - z / (p : ℂ)‖ := by
    have hz' : ‖z / (p : ℂ)‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hroot z hz) (by positivity : 0 ≤ (p : ℝ)⁻¹)
    calc
      a ≤ 1 - ‖z / (p : ℂ)‖ := sub_le_sub_left hz' _
      _ = ‖(1 : ℂ)‖ - ‖z / (p : ℂ)‖ := by rw [norm_one]
      _ ≤ ‖1 - z / (p : ℂ)‖ := norm_sub_norm_le _ _
  calc
    a ^ (3 : ℕ) ≤ a ^ roots.length := pow_le_pow_of_le_one ha ha₁ hdeg
    _ = (roots.map (fun _ => a)).prod := by simp [List.prod_replicate]
    _ ≤ adjointInverseFactor p roots :=
      List.prod_map_le_prod_map₀ _ _ (fun _ _ => ha) hfactor

/-- The finite-image consequence of good-reduction representatives and
invariance of the adjoint value under the corresponding twists. -/
theorem finite_values_of_representatives {ι : Type*} {small : ι → Prop}
    (value : ι → ℝ) (representatives : Set ι) (hfinite : representatives.Finite)
    (hrep : ∀ E, small E → ∃ E' ∈ representatives, value E' = value E) :
    {v : ℝ | ∃ E, small E ∧ value E = v}.Finite := by
  apply (hfinite.image value).subset
  rintro v ⟨E, hE, rfl⟩
  exact hrep E hE

/-- Isolate the bounded-conductor argument. A twist removing bad reduction
outside the prescribed set can be replaced by an isomorphic representative.
The adjoint value is preserved by both operations. -/
theorem finite_lowConductor_values_of_twists {ι τ : Type*}
    (adjConductor : ι → ℕ) (adjValue : ι → ℝ) (goodOutside : ι → Prop)
    (twist : ι → τ → ι) (isomorphic : ι → ι → Prop) (representatives : Finset ι)
    (goodRepresentatives : ∀ E, goodOutside E → ∃ E' ∈ representatives, isomorphic E E')
    (twistGood : ∀ E, adjConductor E < 142 → ∃ d, goodOutside (twist E d))
    (twistInvariant : ∀ E d, adjValue (twist E d) = adjValue E)
    (isoInvariant : ∀ E E', isomorphic E E' → adjValue E = adjValue E') :
    {v : ℝ | ∃ E, adjConductor E < 142 ∧ adjValue E = v}.Finite := by
  apply finite_values_of_representatives adjValue (representatives : Set ι)
    representatives.finite_toSet
  intro E hsmall
  obtain ⟨d, hd⟩ := twistGood E hsmall
  obtain ⟨E', hE', hiso⟩ := goodRepresentatives (twist E d) hd
  exact ⟨E', hE', (isoInvariant _ _ hiso).symm.trans (twistInvariant E d)⟩

/-- Arithmetic and automorphic inputs from the proof of Lemma 3.3.
Finiteness is stated for the set of positive values that occur at bounded
adjoint conductor. The lower bound for these values is proved below. -/
structure SymmetricSquareLocalData {ι : Type*} (N : ι → ℕ) (κ : ι → ℝ) where
  adjConductor : ι → ℕ
  adjValue : ι → ℝ
  inverseRoots : ι → ℕ → List ℂ
  adjConductor_le : ∀ E, adjConductor E ≤ N E ^ (2 : ℕ)
  adjValue_pos : ∀ E, 0 < adjValue E
  /-- The logarithmic lower bound at the large conductors in Watkins's argument. -/
  watkinsBound : ∃ c : ℝ, 0 < c ∧ ∀ E, 142 ≤ adjConductor E →
    c / Real.log (adjConductor E : ℝ) ≤ adjValue E
  local_degree : ∀ E p, p ∈ (2 * N E).primeFactors → (inverseRoots E p).length ≤ 3
  local_unit : ∀ E p, p ∈ (2 * N E).primeFactors → ∀ z ∈ inverseRoots E p, ‖z‖ ≤ 1
  residue_eq : ∀ E, κ E = adjValue E *
    ∏ p ∈ (2 * N E).primeFactors, (1 - (p : ℝ)⁻¹) * adjointInverseFactor p (inverseRoots E p)

/-- The remaining global input is finiteness of the small-conductor values. -/
structure SymmetricSquareResidueData {ι : Type*} (N : ι → ℕ) (κ : ι → ℝ)
    extends SymmetricSquareLocalData N κ where
  small_values_finite : {v : ℝ | ∃ E, adjConductor E < 142 ∧ adjValue E = v}.Finite

namespace SymmetricSquareResidueData

variable {ι : Type*} {N : ι → ℕ} {κ : ι → ℝ} (D : SymmetricSquareResidueData N κ)

theorem small_adjointValue_lower : ∃ c : ℝ, 0 < c ∧ ∀ E, D.adjConductor E < 142 → c ≤ D.adjValue E := by
  classical
  let s := insert (1 : ℝ) D.small_values_finite.toFinset
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let c := s.min' hs
  have hc : c ∈ s := Finset.min'_mem _ _
  refine ⟨c, ?_, fun E hE => Finset.min'_le _ _ ?_⟩
  · rcases Finset.mem_insert.mp hc with h | h
    · rw [h]
      exact zero_lt_one
    · obtain ⟨E, _, hEc⟩ := D.small_values_finite.mem_toFinset.mp h
      exact hEc ▸ D.adjValue_pos E
  · apply Finset.mem_insert_of_mem
    exact D.small_values_finite.mem_toFinset.mpr ⟨E, hE, rfl⟩

end SymmetricSquareResidueData

namespace SymmetricSquareLocalData

variable {ι : Type*} {N : ι → ℕ} {κ : ι → ℝ} (D : SymmetricSquareLocalData N κ)

theorem adjointValue_lower_of_small_bound
    (small : ∃ c : ℝ, 0 < c ∧ ∀ E, D.adjConductor E < 142 → c ≤ D.adjValue E)
    (hN : ∀ E, 0 < N E) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ E, c * (N E : ℝ) ^ (-ε) ≤ D.adjValue E := by
  obtain ⟨c₀, hc₀, hsmall⟩ := small
  obtain ⟨cW, hcW, hWatkins⟩ := D.watkinsBound
  let c₁ : ℝ := cW * ε / 2
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨min c₀ c₁, lt_min hc₀ hc₁, fun E => ?_⟩
  have hNp : (0 : ℝ) < N E := Nat.cast_pos.mpr (hN E)
  have hN₁ : (1 : ℝ) ≤ N E := by exact_mod_cast hN E
  have hrp : 0 < (N E : ℝ) ^ ε := Real.rpow_pos_of_pos hNp _
  have hrn : 0 ≤ (N E : ℝ) ^ (-ε) := Real.rpow_nonneg hNp.le _
  by_cases hcut : D.adjConductor E < 142
  · calc
      min c₀ c₁ * (N E : ℝ) ^ (-ε) ≤ c₀ * (N E : ℝ) ^ (-ε) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hrn
      _ ≤ c₀ := mul_le_of_le_one_right hc₀.le
        (Real.rpow_le_one_of_one_le_of_nonpos hN₁ (neg_nonpos.mpr hε.le))
      _ ≤ D.adjValue E := hsmall E hcut
  · have hAd1 : (1 : ℝ) < D.adjConductor E := by
      exact_mod_cast ((show 1 < 142 by decide).trans_le (Nat.le_of_not_gt hcut))
    have hlog : 0 < Real.log (D.adjConductor E : ℝ) := Real.log_pos hAd1
    have hAdN : (D.adjConductor E : ℝ) ≤ (N E : ℝ) ^ (2 : ℕ) := by
      exact_mod_cast D.adjConductor_le E
    have hlog_le : Real.log (D.adjConductor E : ℝ) ≤ 2 * ((N E : ℝ) ^ ε / ε) := calc
      _ ≤ Real.log ((N E : ℝ) ^ (2 : ℕ)) := Real.log_le_log (zero_lt_one.trans hAd1) hAdN
      _ = 2 * Real.log (N E : ℝ) := by rw [Real.log_pow]; norm_cast
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hNp.le hε) (by norm_num)
    have hlarge : c₁ * (N E : ℝ) ^ (-ε) ≤ cW / Real.log (D.adjConductor E : ℝ) := by
      rw [le_div_iff₀ hlog, Real.rpow_neg hNp.le]
      calc
        _ ≤ c₁ * ((N E : ℝ) ^ ε)⁻¹ * (2 * ((N E : ℝ) ^ ε / ε)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = _ := by dsimp only [c₁]; field_simp [hε.ne', hrp.ne']
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hrn).trans
      (hlarge.trans (hWatkins E (Nat.le_of_not_gt hcut)))

include D in
/-- The lower bound in (3.7), with the local factor estimate and the
small-conductor and large-conductor cases both proved. -/
theorem uniform_lower_of_small_bound
    (small : ∃ c : ℝ, 0 < c ∧ ∀ E, D.adjConductor E < 142 → c ≤ D.adjValue E)
    (hN : ∀ E, 0 < N E) :
    ∀ δ : ℝ, 0 < δ → ∃ k : ℝ, 0 < k ∧ ∀ E, k * (N E : ℝ) ^ (-δ) ≤ κ E := by
  intro δ hδ
  have hhalf : 0 < δ / 2 := by positivity
  obtain ⟨c, hc, hAdj⟩ := D.adjointValue_lower_of_small_bound small hN hhalf
  obtain ⟨b, hb, hEuler⟩ := residueEuler_lower hhalf
  refine ⟨c * b, mul_pos hc hb, fun E => ?_⟩
  have hNp : (0 : ℝ) < N E := Nat.cast_pos.mpr (hN E)
  have hlocal (p : ℕ) (hp : p ∈ (2 * N E).primeFactors) :
      (1 - (p : ℝ)⁻¹) ^ (4 : ℕ) ≤
        (1 - (p : ℝ)⁻¹) * adjointInverseFactor p (D.inverseRoots E p) := by
    have hptwo : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hptwo' : (2 : ℝ) ≤ p := by exact_mod_cast hptwo
    have hi := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hptwo'
    have hbase : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
    rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ']
    exact mul_le_mul_of_nonneg_left
      (adjointInverseFactor_lower hptwo (D.local_degree E p hp) (D.local_unit E p hp)) hbase
  have hproduct := Finset.prod_le_prod₀ (fun p _ => by positivity) hlocal
  have hEuler' := (hEuler (N E) (hN E)).trans hproduct
  calc
    c * b * (N E : ℝ) ^ (-δ) =
        (c * (N E : ℝ) ^ (-(δ / 2))) * (b * (N E : ℝ) ^ (-(δ / 2))) := by
      rw [show -δ = -(δ / 2) + -(δ / 2) by ring, Real.rpow_add hNp]
      ring
    _ ≤ _ := by
      rw [D.residue_eq E]
      exact mul_le_mul (hAdj E) hEuler' (by positivity) (D.adjValue_pos E).le

end SymmetricSquareLocalData

namespace SymmetricSquareResidueData

variable {ι : Type*} {N : ι → ℕ} {κ : ι → ℝ} (D : SymmetricSquareResidueData N κ)

theorem adjointValue_lower (hN : ∀ E, 0 < N E) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ E, c * (N E : ℝ) ^ (-ε) ≤ D.adjValue E :=
  D.toSymmetricSquareLocalData.adjointValue_lower_of_small_bound D.small_adjointValue_lower hN hε

include D in
theorem uniform_lower (hN : ∀ E, 0 < N E) :
    ∀ δ : ℝ, 0 < δ → ∃ k : ℝ, 0 < k ∧ ∀ E, k * (N E : ℝ) ^ (-δ) ≤ κ E :=
  D.toSymmetricSquareLocalData.uniform_lower_of_small_bound D.small_adjointValue_lower hN

end SymmetricSquareResidueData
end AbcLFunctions
