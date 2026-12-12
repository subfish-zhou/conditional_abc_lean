import AbcLFunctions.ActualAdjointAssembly
import AbcLFunctions.WatkinsRightCompletion

namespace AbcLFunctions
open Complex Set Filter
open scoped ComplexConjugate Topology
noncomputable section

private theorem splitEulerFactor (R : ℕ → List ℂ) (p : Nat.Primes) (s : ℂ) :
    symmetricSquareEulerFactor R p s =
      symmetricSquareEulerFactor (fun q => (R q).take 3) p s *
      symmetricSquareEulerFactor (fun q => (R q).drop 3) p s := by
  unfold symmetricSquareEulerFactor
  rw [← List.prod_append, ← List.map_append, List.take_append_drop]

/-- Degree-five products inherit convergence and holomorphy by dividing the root
list at each prime into factors of degrees at most three and two. -/
theorem fifthDegreeEulerProduct {R : ℕ → List ℂ}
    (hd : ∀ p, Nat.Prime p → (R p).length ≤ 5)
    (hn : ∀ p, Nat.Prime p → ∀ a ∈ R p, ‖a‖ ≤ 1) :
    (∀ z : ℂ, 1 < z.re → Multipliable (fun p : Nat.Primes => symmetricSquareEulerFactor R p z)) ∧
    AnalyticOnNhd ℂ (fun z => ∏' p : Nat.Primes, symmetricSquareEulerFactor R p z) {z | 1 < z.re} := by
  let R₁ (q : ℕ) := (R q).take 3
  let R₂ (q : ℕ) := (R q).drop 3
  have hd₁ (p : ℕ) (_ : Nat.Prime p) : (R₁ p).length ≤ 3 := by simp [R₁]
  have hd₂ (p : ℕ) (hp : Nat.Prime p) : (R₂ p).length ≤ 3 := by
    simp only [R₂, List.length_drop]; have := hd p hp; omega
  have hn₁ (p : ℕ) (hp : Nat.Prime p) (a : ℂ) (ha : a ∈ R₁ p) := hn p hp a (List.mem_of_mem_take ha)
  have hn₂ (p : ℕ) (hp : Nat.Prime p) (a : ℂ) (ha : a ∈ R₂ p) := hn p hp a (List.mem_of_mem_drop ha)
  have H (z : ℂ) (hz : 1 < z.re) := (multipliable_symmetricSquareEulerFactor R₁ hd₁ hn₁ hz).hasProd.mul
    (multipliable_symmetricSquareEulerFactor R₂ hd₂ hn₂ hz).hasProd
  have hprod (z : ℂ) (hz : 1 < z.re) :
      HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p z)
        ((∏' p : Nat.Primes, symmetricSquareEulerFactor R₁ p z) *
        ∏' p : Nat.Primes, symmetricSquareEulerFactor R₂ p z) := by
    simp only [splitEulerFactor R]; exact H z hz
  refine ⟨fun z hz => (hprod z hz).multipliable, fun z (hz : 1 < z.re) => ?_⟩
  have h := ((analyticOnNhd_symmetricSquareEulerProduct R₁ hd₁ hn₁ z hz).mul
    (analyticOnNhd_symmetricSquareEulerProduct R₂ hd₂ hn₂ z hz))
  apply h.congr
  filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1:ℝ)) continuous_const continuous_re).mem_nhds (x := z) hz] with y hy
  exact (hprod y hy).tprod_eq.symm

/-- The five Satake monomials of the unitary fourth symmetric power at all
primes away from twice the conductor, together with the specified omitted rows. -/
def actualFourthPowerRoots (I : CurveInvariants) (E : RationalCurve) (bad : ℕ → List ℂ) (p : ℕ) :
    List ℂ :=
  if p.Coprime (2 * I.conductor E) then
    [1, I.dirichletInputs.alpha E p ^ 2, I.dirichletInputs.beta E p ^ 2,
      (I.dirichletInputs.alpha E p ^ 2)^2, (I.dirichletInputs.beta E p ^ 2)^2]
  else bad p

theorem actualFourthPowerRoots_spec {F : TateLevelFrickeForms}
    {S : ActualSectorContinuations F.bsdInvariants} {E : RationalCurve}
    (A : CurveSymmetricSquareInput F S E) (bad : ℕ → List ℂ)
    (hbad : ∀ p, Nat.Prime p → ¬p.Coprime (2 * F.bsdInvariants.conductor E) →
      (bad p).length ≤ 5 ∧ (∀ a ∈ bad p, ‖a‖ ≤ 1) ∧ WatkinsAuxiliaryLocalData (A.adjointData.root p) (bad p))
    (p : ℕ) (hp : Nat.Prime p) :
    let R := actualFourthPowerRoots F.bsdInvariants E bad
    (R p).length ≤ 5 ∧ (∀ a ∈ R p, ‖a‖ ≤ 1) ∧ WatkinsAuxiliaryLocalData (A.adjointData.root p) (R p) := by
  dsimp only
  by_cases hc : p.Coprime (2 * F.bsdInvariants.conductor E)
  · let α := F.bsdInvariants.dirichletInputs.alpha E p
    let β := F.bsdInvariants.dirichletInputs.beta E p
    have hab : α * β = 1 := F.bsdInvariants.dirichletInputs.satake_product E p hp hc
    have hα : ‖α‖ = 1 := (F.bsdInvariants.dirichletInputs.satake_norm E p hp hc).1
    have hβ : ‖β‖ = 1 := (F.bsdInvariants.dirichletInputs.satake_norm E p hp hc).2
    have hprod : α * conj α = 1 := by rw [Complex.mul_conj', hα]; norm_num
    have hα₀ : α ≠ 0 := fun h => by simp [h] at hab
    have hcβ : conj α = β := mul_left_cancel₀ hα₀ (hprod.trans hab.symm)
    change (actualFourthPowerRoots _ _ _ _).length ≤ 5 ∧ _
    simp only [actualFourthPowerRoots, ite_eq_left hc, A.adjointData_root hc]
    change [1, α^2, β^2, (α^2)^2, (β^2)^2].length ≤ 5 ∧ _
    refine ⟨by simp, ?_, WatkinsAuxiliaryLocalData.unramified (α^2) (by simp [norm_pow,hα]) ?_ ?_⟩
    · intro a ha
      change a ∈ [1, α^2, β^2, (α^2)^2, (β^2)^2] at ha
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl <;> simp only [norm_one, norm_pow, hα, hβ, one_pow, le_refl]
    · change [1, α^2, β^2] = _
      simp only [map_pow,hcβ]
    · change [1, α^2, β^2, (α^2)^2, (β^2)^2] = _
      simp only [map_pow,hcβ]
  · simpa only [actualFourthPowerRoots, ite_eq_right hc] using hbad p hp hc

/-- A fourth power holomorphic on the positive half-plane and agreeing with the canonical Euler product on any
far-right half-plane agrees on the full domain of absolute convergence. -/
theorem fourthPower_hasProd_of_farRight {R : ℕ → List ℂ}
    (hd : ∀ p, Nat.Prime p → (R p).length ≤ 5)
    (hn : ∀ p, Nat.Prime p → ∀ a ∈ R p, ‖a‖ ≤ 1) {L₄ : ℂ → ℂ}
    (h₄ : AnalyticOnNhd ℂ L₄ {z : ℂ | 0 < z.re}) {B : ℝ}
    (hm : ∀ z : ℂ, B < z.re → L₄ z = ∏' p : Nat.Primes, symmetricSquareEulerFactor R p z) :
    ∀ z : ℂ, 1 < z.re → HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor R p z) (L₄ z) := by
  let U := {z : ℂ | 1 < z.re}
  let b : ℝ := max 1 B + 1
  have hb : (b : ℂ) ∈ U := by change 1 < max 1 B + 1; exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hb' : B < (b : ℂ).re := by change B < max 1 B + 1; exact (le_max_right _ _).trans_lt (lt_add_one _)
  have hnear : L₄ =ᶠ[𝓝 (b : ℂ)] fun z => ∏' p : Nat.Primes, symmetricSquareEulerFactor R p z := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hb'] with z hz
    exact hm z hz
  have h := fifthDegreeEulerProduct hd hn
  intro z hz
  have ha : AnalyticOnNhd ℂ L₄ U := fun z (hz : 1 < z.re) => h₄ z (zero_lt_one.trans hz)
  rw [ha.eqOn_of_preconnected_of_eventuallyEq h.2
    (convex_halfSpace_re_gt (1:ℝ)).isPreconnected hb hnear hz]
  exact (h.1 z hz).hasProd


/-- The arithmetic rows left at the omitted primes, and analytic continuation
of the canonically defined fourth-power Euler product into Re(s)>0. -/
structure WatkinsRightInput (I : CurveInvariants) (E : RationalCurve) (Q Q₄ : ℕ)
    (L : ℂ → ℂ) (roots : ℕ → List ℂ) where
  conductor_pos : 0 < Q₄
  omittedRoots : ℕ → List ℂ
  omitted : ∀ p, Nat.Prime p → ¬p.Coprime (2 * I.conductor E) →
    (omittedRoots p).length ≤ 5 ∧ (∀ a ∈ omittedRoots p, ‖a‖ ≤ 1) ∧
    WatkinsAuxiliaryLocalData (roots p) (omittedRoots p)
  fourth : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ fourth {z : ℂ | 0 < z.re}
  agrees : ∃ B : ℝ, ∀ z : ℂ, B < z.re → fourth z = ∏' p : Nat.Primes,
    symmetricSquareEulerFactor (actualFourthPowerRoots I E omittedRoots) p z
  reflection : ∀ z : ℂ, 0 < z.re → z.re < 1 →
    watkinsRegularizedRight Q Q₄ L fourth z =
    watkinsRegularizedRight Q Q₄ L fourth (1-z)
  growth : ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 1 ≤ r → ∀ z : ℂ, 1/2 ≤ z.re → ‖z‖ ≤ r →
    ‖watkinsRegularizedRight Q Q₄ L fourth z‖ ≤ Real.exp (C*r*Real.log (r+2))


abbrev CurveWatkinsRightInput {F : TateLevelFrickeForms} {S : ActualSectorContinuations F.bsdInvariants}
    {E : RationalCurve} (A : CurveSymmetricSquareInput F S E) (Q₄ : ℕ) :=
  WatkinsRightInput F.bsdInvariants E A.artin.conductor Q₄ A.adjointData.L A.adjointData.root

def CurveWatkinsRightInput.toEulerInputs {F : TateLevelFrickeForms} {S : ActualSectorContinuations F.bsdInvariants}
    {E : RationalCurve} {A : CurveSymmetricSquareInput F S E} {Q₄ : ℕ} (H : CurveWatkinsRightInput A Q₄) :
    WatkinsFourthPowerEulerInputs A.adjointData := by
  let h := actualFourthPowerRoots_spec A H.omittedRoots H.omitted
  refine .ofRightProduct A.adjointData Q₄ (by exact_mod_cast H.conductor_pos) H.fourth H.analytic
    (actualFourthPowerRoots F.bsdInvariants E H.omittedRoots) (fun p hp => (h p hp).1)
    (fun p hp => (h p hp).2.1) (fun p hp => (h p hp).2.2) ?_ H.reflection H.growth
  obtain ⟨B,hB⟩ := H.agrees
  exact fourthPower_hasProd_of_farRight (fun p hp => (h p hp).1) (fun p hp => (h p hp).2.1)
    H.analytic hB

@[simp] theorem CurveWatkinsRightInput.toEulerInputs_conductor {F : TateLevelFrickeForms}
    {S : ActualSectorContinuations F.bsdInvariants} {E : RationalCurve} {A : CurveSymmetricSquareInput F S E}
    {Q₄ : ℕ} (H : CurveWatkinsRightInput A Q₄) : H.toEulerInputs.conductor = (Q₄ : ℝ) := rfl

end
end AbcLFunctions

