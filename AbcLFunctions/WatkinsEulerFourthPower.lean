import AbcLFunctions.WatkinsEulerSign
import AbcLFunctions.WatkinsFourthPower
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.RepresentationTheory.Character

namespace AbcLFunctions
open Complex Set
open scoped ComplexConjugate
noncomputable section

private theorem localRootProduct_lower (u : ℂ) (hu : ‖u‖ < 1) (R : List ℂ)
    (hR : ∀ a ∈ R, ‖a‖ ≤ 1) :
    1 ≤ ‖(R.map fun r => (1-r*u)⁻¹).prod‖ * (1+‖u‖)^R.length := by
  induction R with
  | nil => simp
  | cons a R ih =>
    have ha := hR a List.mem_cons_self
    have hau : ‖a*u‖ ≤ ‖u‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) ha
    have hn : 0 < ‖1-a*u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h =>
      (hau.trans_lt hu).ne (h ▸ norm_one)))
    have hle : ‖1-a*u‖ ≤ 1+‖u‖ := (norm_sub_le _ _).trans (by simpa using hau)
    have hsingle : 1 ≤ ‖(1-a*u)⁻¹‖ * (1+‖u‖) := by
      rw [norm_inv, ← div_eq_inv_mul, le_div_iff₀ hn, one_mul]
      exact hle
    have h := one_le_mul_of_one_le_of_one_le hsingle (ih (fun a ha => hR a (List.mem_cons_of_mem _ ha)))
    simpa only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ, mul_assoc,
      mul_comm, mul_left_comm] using h

/-- A bounded-degree Euler product with inverse roots in the closed unit disk
does not vanish for Re(s)>1. The proof bounds the reciprocals of its finite products. -/
theorem eulerProduct_ne_zero_of_bounded_degree (R : ℕ → List ℂ) (d : ℕ)
    (hdeg : ∀ p, Nat.Prime p → (R p).length ≤ d)
    (hR : ∀ p, Nat.Prime p → ∀ r ∈ R p, ‖r‖ ≤ 1) {s v : ℂ} (hs : 1 < s.re)
    (hprod : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p s) v) : v ≠ 0 := by
  let u (p : Nat.Primes) := (p:ℂ)^(-s)
  have hu (p : Nat.Primes) : ‖u p‖ = (p:ℝ)^(-s.re) := by
    simp [u,Complex.norm_natCast_cpow_of_pos p.property.pos]
  have hsum : Summable fun p : Nat.Primes => ‖u p‖ := by
    simp_rw [hu]
    exact (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective Subtype.val_injective
  have hbound := (Real.multipliable_one_add_of_summable hsum).hasProd
  have hh (p : Nat.Primes) : 1 ≤ ‖symmetricSquareEulerFactor R p s‖ * (1+‖u p‖)^d := by
    have hu' : ‖u p‖ < 1 := hu p ▸ Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast p.property.one_lt) (by linarith)
    exact (localRootProduct_lower _ hu' (R p) (hR p p.property)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [norm_nonneg (u p)]) (hdeg p p.property))
        (norm_nonneg _))
  have hglob := (hprod.norm.mul (hbound.pow d))
  have hne : 1 ≤ ‖v‖ * (∏' p : Nat.Primes, (1+‖u p‖))^d := by
    apply ge_of_tendsto hglob
    exact .of_forall fun S => Finset.one_le_prod₀ fun p _ => hh p
  rintro rfl
  norm_num at hne

/-- Local comparison with the unitary unramified parameters, the Steinberg
parameters, or the finite-inertia trace formula in potentially good reduction. -/
inductive WatkinsAuxiliaryLocalData (R₂ R₄ : List ℂ) : Prop where
  | unramified (a : ℂ) (ha : ‖a‖ = 1)
      (h₂ : R₂ = [1,a,conj a]) (h₄ : R₄ = [1,a,conj a,a^2,(conj a)^2])
  | steinberg (a : ℝ) (ha : 0 ≤ a)
      (h₂ : R₂ = [(a:ℂ)]) (h₄ : R₄ = [(a:ℂ)^2])
  | finiteInertia (m : ℕ) (hm : 0 < m) (a : ℕ → Fin m → ℂ) (ha : ∀ n i, ‖a n i‖ = 1)
      (trace_eq : ∀ n,
        ((watkinsAuxiliaryRoots R₂ R₄).map fun r => r^n).sum =
          (m:ℂ)⁻¹ * ∑ i, (2 + 3*(1 + a n i + conj (a n i)) +
            (1 + a n i + conj (a n i) + (a n i)^2 + (conj (a n i))^2)))

theorem WatkinsAuxiliaryLocalData.trace_nonneg {R₂ R₄} (H : WatkinsAuxiliaryLocalData R₂ R₄) (k : ℕ) :
    0 ≤ ((watkinsAuxiliaryRoots R₂ R₄).map fun r => r^k).sum.re := by
  cases H with
  | unramified a ha h₂ h₄ => rw [h₂,h₄]; exact watkinsAuxiliaryRoots_good a ha k
  | steinberg a ha h₂ h₄ => rw [h₂,h₄]; exact watkinsAuxiliaryRoots_steinberg a ha k
  | finiteInertia m _ a ha he =>
    apply watkins_trace_nonneg_of_inertia_average (a k) (ha k)
    simpa using he k

/-- The Frobenius coset trace formula for a finite inertia action, allowing
Frobenius to normalize inertia rather than commute with its individual elements. -/
theorem trace_on_finite_inertia_invariants {G V : Type*} [Fintype G] [Group G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (F : V →ₗ[ℂ] V)
    (hF : ∀ v ∈ ρ.invariants, F v ∈ ρ.invariants) :
    LinearMap.trace ℂ ρ.invariants (F.restrict hF) =
      (Fintype.card G : ℂ)⁻¹ * ∑ g : G, LinearMap.trace ℂ V (F ∘ₗ ρ g) := by
  classical
  let : Invertible (Fintype.card G : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let W := ρ.invariants
  let π := ρ.averageMap.codRestrict W ρ.averageMap_invariant
  have hcomp : π ∘ₗ (F ∘ₗ W.subtype) = F.restrict hF := by
    ext v
    exact ρ.averageMap_id (F v) (hF _ v.property)
  have h := LinearMap.trace_comp_comm' (R := ℂ) (F ∘ₗ W.subtype) π
  rw [hcomp] at h
  rw [h]
  change LinearMap.trace ℂ V (F ∘ₗ ρ.averageMap) = _
  have hsum : F ∘ₗ (∑ g, ρ g) = ∑ g, F ∘ₗ ρ g := by
    ext v
    simp [LinearMap.sum_apply]
  simp [Representation.averageMap, GroupAlgebra.average, _root_.map_sum,
    hsum, LinearMap.comp_smul]

/-- A Frobenius-stable finite-inertia representation produces the local
data from the traces on its invariant space and its Frobenius cosets. -/
theorem WatkinsAuxiliaryLocalData.ofFiniteInertiaRepresentation {G V : Type*}
    [Fintype G] [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {R₂ R₄ : List ℂ} (ρ : Representation ℂ G V) (F : ℕ → V →ₗ[ℂ] V)
    (hF : ∀ k v, v ∈ ρ.invariants → F k v ∈ ρ.invariants)
    (hlocal : ∀ k, ((watkinsAuxiliaryRoots R₂ R₄).map fun r => r^k).sum =
      LinearMap.trace ℂ ρ.invariants ((F k).restrict (hF k)))
    (a : ℕ → G → ℂ) (ha : ∀ k g, ‖a k g‖ = 1)
    (hcoset : ∀ k g, LinearMap.trace ℂ V ((F k) ∘ₗ ρ g) =
       2 + 3*(1 + a k g + conj (a k g)) +
       (1 + a k g + conj (a k g) + (a k g)^2 + (conj (a k g))^2)) :
    WatkinsAuxiliaryLocalData R₂ R₄ := by
  classical
  let e := (Fintype.equivFin G).symm
  refine .finiteInertia (Fintype.card G) Fintype.card_pos (fun k i => a k (e i))
    (fun k i => ha k (e i)) fun k => ?_
  rw [hlocal, trace_on_finite_inertia_invariants]
  congr 1
  simpa only [hcoset] using (e.sum_comp (fun g => LinearMap.trace ℂ V ((F k) ∘ₗ ρ g))).symm


/-- Euler and completion data for the actual fourth power. -/
structure WatkinsFourthPowerEulerInputs {Q V : ℝ} (D : AdjointLData Q V) where
  conductor : ℝ
  conductor_pos : 0 < conductor
  fourth : ℂ → ℂ
  analytic_fourth : AnalyticOnNhd ℂ fourth {z : ℂ | 0 < z.re}
  roots : ℕ → List ℂ
  degree : ∀ p, Nat.Prime p → (roots p).length ≤ 5
  root_norm : ∀ p, Nat.Prime p → ∀ r ∈ roots p, ‖r‖ ≤ 1
  local_data : ∀ p, Nat.Prime p → WatkinsAuxiliaryLocalData (D.root p) (roots p)
  eulerProduct : ∀ s : ℂ, 1 < s.re →
    HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor roots p s) (fourth s)
  completed : ℂ → ℂ
  entire : Differentiable ℂ completed
  completion_eq : ∀ z : ℂ, 0 < z.re → z ≠ 1 →
    completed z = watkinsCompletionFactor Q conductor z * watkinsAuxiliaryProduct D.L fourth z
  reflection : ∀ z, completed (1-z) = completed z
  growth : ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, ‖z‖ ≤ r →
    ‖completed z‖ ≤ Real.exp (A*r*Real.log (r+2))

/-- The conductor comparison is supplied by the common ramification filtration. -/
structure WatkinsFourthPowerEulerData {Q V : ℝ} (D : AdjointLData Q V)
    extends WatkinsFourthPowerEulerInputs D where
  conductor_le : conductor ≤ Q^2

theorem WatkinsFourthPowerEulerData.completed_ne_zero_right {Q V : ℝ} {D : AdjointLData Q V}
    (H : WatkinsFourthPowerEulerData D) {z : ℂ} (hz : 1 < z.re) : H.completed z ≠ 0 := by
  have h₂ := eulerProduct_ne_zero_of_bounded_degree D.root 3 D.local_degree D.local_root_norm hz
    (D.eulerProduct z hz)
  have h₄ := eulerProduct_ne_zero_of_bounded_degree H.roots 5 H.degree H.root_norm hz
    (H.eulerProduct z hz)
  have hz' : z ≠ 1 := fun h => hz.ne ((congrArg re h).symm)
  have hz₀ : 0 < z.re := zero_lt_one.trans hz
  rw [H.completion_eq z hz₀ hz']
  refine mul_ne_zero ?_ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (riemannZeta_ne_zero_of_one_lt_re hz))
    (pow_ne_zero _ h₂)) h₄)
  unfold watkinsCompletionFactor
  have hzn : z ≠ 0 := fun h => hz₀.ne ((congrArg re h).symm)
  have h₁ : z-1 ≠ 0 := sub_ne_zero.mpr hz'
  have hG (w : ℂ) (hw : 0 < w.re) := Complex.Gamma_ne_zero_of_re_pos hw
  simp only [ne_eq, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, not_false_eq_true, and_true, not_or]
  exact ⟨⟨⟨⟨⟨⟨hzn,h₁⟩,Complex.exp_ne_zero _⟩,hG _ (by simp [div_ofNat_re]; linarith)⟩,
    hG _ (by simp; linarith)⟩,hG _ (by simp [div_ofNat_re]; linarith)⟩,hG _ (by simp; linarith)⟩

def WatkinsFourthPowerEulerData.toFourthPowerData {Q V : ℝ} {D : AdjointLData Q V}
    (H : WatkinsFourthPowerEulerData D) (hQ : 142 ≤ Q) : WatkinsFourthPowerData Q D.L where
  conductor := H.conductor
  conductor_pos := H.conductor_pos
  conductor_le := H.conductor_le
  fourth := H.fourth
  analytic_fourth := H.analytic_fourth
  completed := H.completed
  entire := H.entire
  completion_eq := H.completion_eq
  reflection := H.reflection
  growth := H.growth
  nonzero_right := fun _ hz => H.completed_ne_zero_right hz
  euler_sign := watkins_auxiliary_logDeriv_nonpos D.root H.roots
    (fun x hx => D.eulerProduct (x:ℂ) hx) (fun x hx => H.eulerProduct (x:ℂ) hx)
    D.local_root_norm H.root_norm (fun p hp => (H.local_data p hp).trace_nonneg) (watkinsSigma_bounds hQ).1

end
end AbcLFunctions
