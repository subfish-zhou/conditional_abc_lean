import AbcLFunctions.ResidueEstimate
import Mathlib.GroupTheory.PGroup
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.Algebra.Group.Units

/-! Quadratic characters on the inertia group in the small-conductor case of Lemma 3.3. -/

namespace AbcLFunctions

variable {G K : Type*} [Group G] [Field K]

/-- A quadratic character has trivial restriction to wild inertia at an odd prime
when its wild image is a `p`-group. This formulation uses only the finite image. -/
theorem quadraticCharacter_trivial_on_wild_image {p : ℕ} (hp : Odd p)
    (W : Subgroup G) (χ : G →* Kˣ) (hχ : ∀ g, χ g ^ 2 = 1)
    (hwild : IsPGroup p ((χ.comp W.subtype).range)) (w : W) : χ w = 1 := by
  let x : (χ.comp W.subtype).range := ⟨χ w, w, rfl⟩
  obtain ⟨k, hk⟩ := (isPGroup_iff_pow_pow_eq_one.mp hwild) x
  have hodd := hp.pow (n := k)
  obtain ⟨m, hm⟩ := hodd
  have hx : (χ w) ^ (p ^ k) = 1 := congrArg Subtype.val hk
  rw [hm, pow_add, pow_mul, hχ] at hx
  simpa using hx

/-- Let a lift of a tame generator and wild inertia generate a dense subgroup.
Any two nontrivial continuous quadratic characters with odd-primary wild image
agree on all inertia. -/
theorem quadraticCharacter_unique_on_inertia [TopologicalSpace G] [TopologicalSpace Kˣ]
    [T2Space Kˣ] {p : ℕ} (hp : Odd p) (W : Subgroup G) (t : G)
    (hdense : DenseRange fun v : ℤ × W => t ^ v.1 * (v.2 : G))
    (χ ψ : G →* Kˣ) (hcχ : Continuous χ) (hcψ : Continuous ψ)
    (hχ : ∀ g, χ g ^ 2 = 1) (hψ : ∀ g, ψ g ^ 2 = 1)
    (hwχ : IsPGroup p ((χ.comp W.subtype).range))
    (hwψ : IsPGroup p ((ψ.comp W.subtype).range)) (hnχ : χ ≠ 1) (hnψ : ψ ≠ 1) : χ = ψ := by
  have dist (f g : G →* Kˣ) (hf : Continuous f) (hg : Continuous g)
      (hfw : ∀ w : W, f w = 1) (hgw : ∀ w : W, g w = 1) (ht : f t = g t) : f = g := by
    apply DFunLike.coe_injective
    apply hdense.equalizer hf hg
    funext v
    simp only [Function.comp_apply, map_mul, map_zpow, hfw, hgw, ht]
  have wtχ := quadraticCharacter_trivial_on_wild_image hp W χ hχ hwχ
  have wtψ := quadraticCharacter_trivial_on_wild_image hp W ψ hψ hwψ
  have sign (f : G →* Kˣ) (hf : Continuous f) (hfw : ∀ w : W, f w = 1)
      (hq : ∀ g, f g ^ 2 = 1) (hn : f ≠ 1) : ((f t : Kˣ) : K) = -1 := by
    have hsq : ((f t : Kˣ) : K) ^ 2 = (1 : K) ^ 2 := by
      simpa using congrArg Units.val (hq t)
    apply (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left
    intro he
    exact hn (dist f 1 hf continuous_const hfw (fun _ => rfl) (Units.ext he))
  exact dist χ ψ hcχ hcψ wtχ wtψ (Units.ext ((sign χ hcχ wtχ hχ hnχ).trans
    (sign ψ hcψ wtψ hψ hnψ).symm))

/-- For nontrivial inertia with trivial symmetric square, twisting by any
nontrivial continuous quadratic character kills the whole action. The two
local structure inputs are odd-primary finite wild images and procyclic tame
inertia, expressed by the density of the powers of a lift modulo wild inertia. -/
theorem quadraticTwist_trivial_on_inertia [TopologicalSpace G] [TopologicalSpace K] [T2Space K]
    {p : ℕ} (hp : Odd p) (W : Subgroup G) (t : G)
    (hdense : DenseRange fun v : ℤ × W => t ^ v.1 * (v.2 : G))
    (hwild : ∀ χ : G →* Kˣ, Continuous χ → (∀ g, χ g ^ 2 = 1) →
      IsPGroup p ((χ.comp W.subtype).range))
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) (hcont : Continuous fun g => ρ g 0 0)
    (hsym : ∀ g, binarySymmetricSquare (ρ g) = 1) (hbad : ∃ g, ρ g ≠ 1)
    (ψ : G →* Kˣ) (hcψ : Continuous ψ) (hψ : ∀ g, ψ g ^ 2 = 1) (hnψ : ψ ≠ 1) :
    ∀ g, (ψ g : K) • ρ g = 1 := by
  obtain ⟨f, hf⟩ := binarySymmetricSquare_trivial_untwist ρ hsym
  let χ := f.toHomUnits
  have hχ (g : G) : χ g ^ 2 = 1 := Units.ext (hf g).1
  have hfcoord (g : G) : f g = ρ g 0 0 := by
    have h := congrFun (congrFun (hf g).2 0) 0
    rcases (binarySymmetricSquare_eq_one_iff _).mp (hsym g) with he | he
    · simpa [he] using h
    · simp [he] at h ⊢
      linear_combination -h
  have hcinv (g : G) : ((χ g)⁻¹ : Kˣ) = χ g := by
    apply inv_eq_of_mul_eq_one_left
    simpa only [← pow_two] using hχ g
  have hcχ : Continuous χ := by
    apply Units.continuous_iff.mpr
    constructor
    · change Continuous fun g => f g
      simpa only [hfcoord] using hcont
    · simpa only [hcinv, χ, MonoidHom.coe_toHomUnits, hfcoord] using hcont
  have hnχ : χ ≠ 1 := by
    intro h
    obtain ⟨g, hg⟩ := hbad
    have he : f g = 1 := congrArg Units.val (DFunLike.congr_fun h g)
    exact hg (by simpa only [he, one_smul] using (hf g).2)
  rw [← quadraticCharacter_unique_on_inertia hp W t hdense χ ψ hcχ hcψ hχ hψ
    (hwild χ hcχ hχ) (hwild ψ hcψ hψ) hnχ hnψ]
  exact fun g => (hf g).2

end AbcLFunctions
