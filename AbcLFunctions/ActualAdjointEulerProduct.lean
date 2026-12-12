import AbcLFunctions.AdjointAxisAssembly
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The actual Satake roots and convergence of the normalized adjoint Euler product. -/

namespace AbcLFunctions

open Set Filter
open scoped ComplexConjugate Topology

noncomputable section

/-- The unramified normalized adjoint roots determined by the elliptic Satake roots.
The separate argument supplies the genuinely ramified factors and the factor at two. -/
def actualAdjointRoots {I : CurveInvariants} (E : RationalCurve) (bad : ℕ → List ℂ) (p : ℕ) : List ℂ :=
  if p.Coprime (2 * I.conductor E) then
    [1, I.dirichletInputs.alpha E p ^ 2, I.dirichletInputs.beta E p ^ 2]
  else bad p

@[simp] theorem actualAdjointRoots_at_unomitted {I : CurveInvariants} (E : RationalCurve)
    (bad : ℕ → List ℂ) {p : ℕ} (hp : p.Coprime (2 * I.conductor E)) :
    actualAdjointRoots (I := I) E bad p =
      [1, I.dirichletInputs.alpha E p ^ 2, I.dirichletInputs.beta E p ^ 2] :=
  ite_eq_left hp

private theorem adjointLocalFactor_norm_sub_one (u : ℂ) (hu : ‖u‖ ≤ 1 / 2)
    (roots : List ℂ) (hroots : ∀ a ∈ roots, ‖a‖ ≤ 1) :
    ‖(roots.map fun a => (1 - a * u)⁻¹).prod - 1‖ ≤ (2 ^ roots.length - 1) * (2 * ‖u‖) := by
  induction roots with
  | nil => simp
  | cons r roots ih =>
    have hr := hroots r List.mem_cons_self
    have hru : ‖r * u‖ ≤ ‖u‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) hr
    have hd : (1 / 2 : ℝ) ≤ ‖1 - r * u‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (r * u)
      rw [norm_one] at h
      linarith
    have hd₀ : (1 - r * u) ≠ 0 := by
      intro he
      norm_num [he] at hd
    have ha : ‖(1 - r * u)⁻¹‖ ≤ 2 := by
      rw [norm_inv]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hd).trans_eq (by norm_num)
    have hb : ‖(1 - r * u)⁻¹ - 1‖ ≤ 2 * ‖u‖ := by
      have he : (1 - r * u)⁻¹ - 1 = (1 - r * u)⁻¹ * (r * u) := by
        field_simp [hd₀]
        ring
      rw [he, norm_mul]
      exact mul_le_mul ha hru (norm_nonneg _) (by norm_num)
    let P := (roots.map fun a => (1 - a * u)⁻¹).prod
    let v := (1 - r * u)⁻¹
    have hP := ih (fun a ha => hroots a (List.mem_cons_of_mem _ ha))
    change ‖P - 1‖ ≤ _ at hP
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    change ‖v * P - 1‖ ≤ (2 ^ roots.length * 2 - 1) * (2 * ‖u‖)
    rw [show v * P - 1 = v * (P - 1) + (v - 1) by ring]
    calc
      _ ≤ ‖v‖ * ‖P - 1‖ + ‖v - 1‖ := by rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 2 * ((2 ^ roots.length - 1) * (2 * ‖u‖)) + 2 * ‖u‖ :=
        add_le_add (mul_le_mul ha hP (norm_nonneg _) (by norm_num)) hb
      _ = _ := by ring

private theorem norm_symmetricSquareEulerFactor_sub_one_le (roots : ℕ → List ℂ)
    (p : Nat.Primes) (hdeg : (roots p).length ≤ 3)
    (hroots : ∀ r ∈ roots p, ‖r‖ ≤ 1) {s : ℂ} (hs : 1 ≤ s.re) :
    ‖symmetricSquareEulerFactor roots p s - 1‖ ≤ 14 * (p : ℝ) ^ (-s.re) := by
    let u : ℂ := (p : ℂ) ^ (-s)
    have hnorm : ‖u‖ = (p : ℝ) ^ (-s.re) := by
      rw [show u = (p : ℂ) ^ (-s) from rfl, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
    have hu : ‖u‖ ≤ 1 / 2 := by
      have hp : (2 : ℝ) ≤ p := by exact_mod_cast p.property.two_le
      rw [hnorm]
      calc
        _ ≤ (p : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ ≤ _ := by rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hp
    have hd : (2 : ℝ) ^ (roots p).length - 1 ≤ 7 := by
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hdeg
      norm_num at h
      linarith
    calc
      ‖symmetricSquareEulerFactor roots p s - 1‖ ≤ (2 ^ (roots p).length - 1) * (2 * ‖u‖) :=
        adjointLocalFactor_norm_sub_one u hu (roots p) hroots
      _ ≤ 7 * (2 * ‖u‖) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = _ := by rw [hnorm]; ring

/-- The normalized local factors of degree at most three form a convergent
Euler product on the whole absolute-convergence half-plane. -/
theorem multipliable_symmetricSquareEulerFactor (roots : ℕ → List ℂ)
    (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun p : Nat.Primes => symmetricSquareEulerFactor roots p s := by
  let f (p : Nat.Primes) := symmetricSquareEulerFactor roots p s - 1
  have hbase : Summable fun p : Nat.Primes => (p : ℝ) ^ (-s.re) :=
    (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective Subtype.val_injective
  have hf : Summable fun p => ‖f p‖ :=
    (hbase.mul_left 14).of_norm_bounded fun p => by
      rw [norm_norm]
      exact norm_symmetricSquareEulerFactor_sub_one_le roots p (hdeg p p.property) (hroots p p.property) hs.le
  have h := multipliable_one_add_of_summable hf
  simpa only [f, add_sub_cancel] using h

/-- The full Euler product, including the ramified factors, does not vanish on
its open half-plane of absolute convergence. -/
theorem AdjointLData.L_ne_zero_of_one_lt_re {Q V : ℝ} (D : AdjointLData Q V)
    {s : ℂ} (hs : 1 < s.re) : D.L s ≠ 0 := by
  let f (p : Nat.Primes) := symmetricSquareEulerFactor D.root p s - 1
  have hbase : Summable fun p : Nat.Primes => (p:ℝ) ^ (-s.re) :=
    (Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).comp_injective Subtype.val_injective
  have hf : Summable fun p => ‖f p‖ :=
    (hbase.mul_left 14).of_norm_bounded fun p => by
      rw [norm_norm]
      exact norm_symmetricSquareEulerFactor_sub_one_le D.root p (D.local_degree p p.property)
        (D.local_root_norm p p.property) hs.le
  have hn (p : Nat.Primes) : 1 + f p ≠ 0 := by
    rw [show 1 + f p = symmetricSquareEulerFactor D.root p s by dsimp only [f]; ring]
    apply List.prod_ne_zero
    intro h
    obtain ⟨r, hr, he⟩ := List.mem_map.mp h
    have hpow : ‖(p:ℂ)^(-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
    have hnorm : ‖r * (p:ℂ)^(-s)‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (D.local_root_norm p p.property r hr)).trans_lt hpow
    have he' := sub_eq_zero.mp (inv_eq_zero.mp he)
    exact hnorm.ne (by rw [← he', norm_one])
  have h := tprod_one_add_ne_zero_of_summable hn hf
  simpa only [f, add_sub_cancel, (D.eulerProduct s hs).tprod_eq] using h

theorem differentiableOn_symmetricSquareEulerFactor (roots : ℕ → List ℂ)
    (p : Nat.Primes) (hroots : ∀ r ∈ roots p, ‖r‖ ≤ 1) {σ : ℝ} (hσ : 0 < σ) :
    DifferentiableOn ℂ (symmetricSquareEulerFactor roots p) {s : ℂ | σ < s.re} := by
  unfold symmetricSquareEulerFactor
  have hLocal (r : ℂ) (hr : r ∈ roots p) :
      DifferentiableOn ℂ (fun s : ℂ => (1 - r * (p : ℂ) ^ (-s))⁻¹) {s | σ < s.re} := by
    intro s (hs : σ < s.re)
    have hpow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.property.one_lt) (by linarith)
    have hne : 1 - r * (p : ℂ) ^ (-s) ≠ 0 := by
      intro h
      have H := congrArg norm (sub_eq_zero.mp h).symm
      rw [norm_one, norm_mul] at H
      exact (lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hroots r hr)) hpow).ne H
    have hDiff : Differentiable ℂ (fun t : ℂ => (p : ℂ) ^ (-t)) :=
      differentiable_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr p.property.ne_zero))
    exact (((differentiableAt_const _).sub (hDiff.differentiableAt.const_mul r)).inv hne).differentiableWithinAt
  generalize roots p = R at hLocal ⊢
  induction R with
  | nil => simpa only [List.map_nil, List.prod_nil] using
      (differentiableOn_const (1 : ℂ) : DifferentiableOn ℂ (fun _ : ℂ => (1 : ℂ)) {s | σ < s.re})
  | cons r R ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hLocal r List.mem_cons_self).mul (ih (fun a ha => hLocal a (List.mem_cons_of_mem _ ha)))

/-- The normalized Euler product is holomorphic on `Re s > 1`. -/
theorem analyticOnNhd_symmetricSquareEulerProduct (roots : ℕ → List ℂ)
    (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1) :
    AnalyticOnNhd ℂ (fun s => ∏' p : Nat.Primes, symmetricSquareEulerFactor roots p s) {s : ℂ | 1 < s.re} := by
  intro z (hz : 1 < z.re)
  obtain ⟨σ, hσ, hzσ⟩ := exists_between hz
  let U := {s : ℂ | σ < s.re}
  let f (p : Nat.Primes) (s : ℂ) := symmetricSquareEulerFactor roots p s - 1
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hbase : Summable fun p : Nat.Primes => 14 * (p : ℝ) ^ (-σ) :=
    ((Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).comp_injective Subtype.val_injective).mul_left 14
  have hdiff (p : Nat.Primes) : DifferentiableOn ℂ (symmetricSquareEulerFactor roots p) U :=
    differentiableOn_symmetricSquareEulerFactor roots p (hroots p p.property) (by linarith)
  have hbound (p : Nat.Primes) (s : ℂ) (hs : s ∈ U) : ‖f p s‖ ≤ 14 * (p : ℝ) ^ (-σ) := by
    have hs' : σ < s.re := hs
    exact (norm_symmetricSquareEulerFactor_sub_one_le roots p (hdeg p p.property)
      (hroots p p.property) (by linarith : 1 ≤ s.re)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast p.property.one_lt.le) (by linarith)) (by norm_num))
  have hprod := hbase.hasProdLocallyUniformlyOn_one_add hU (Eventually.of_forall hbound)
    (fun p => ((hdiff p).sub_const _).continuousOn)
  simp only [f, add_sub_cancel] at hprod
  refine (hprod.differentiableOn (Eventually.of_forall fun S => ?_) hU).analyticOnNhd hU z hzσ
  simpa only [Finset.prod_fn] using DifferentiableOn.finsetProd (fun p (_ : p ∈ S) => hdiff p)

theorem symmetricSquareEulerProduct_eq_of_far_right (roots : ℕ → List ℂ)
    (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s | 1 < s.re}) {B : ℝ}
    (hmatch : ∀ s : ℂ, B < s.re → L s = ∏' p : Nat.Primes, symmetricSquareEulerFactor roots p s) :
    ∀ s : ℂ, 1 < s.re → L s = ∏' p : Nat.Primes, symmetricSquareEulerFactor roots p s := by
  let U := {s : ℂ | 1 < s.re}
  let b : ℝ := max 1 B + 1
  have hb : (b : ℂ) ∈ U := by
    change 1 < b
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hnear : L =ᶠ[𝓝 (b : ℂ)] fun s => ∏' p : Nat.Primes, symmetricSquareEulerFactor roots p s := by
    have hB : B < (b : ℂ).re := by
      change B < b
      exact (le_max_right _ _).trans_lt (lt_add_one _)
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hB] with s hs
    exact hmatch s hs
  exact fun s hs => hL.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_symmetricSquareEulerProduct roots hdeg hroots)
    (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected hb hnear hs

private theorem actualAdjointRoots_cases {I : CurveInvariants} (E : RationalCurve) (bad : ℕ → List ℂ)
    (hbad : ∀ p, p.Prime → ¬p.Coprime (2 * I.conductor E) →
      bad p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ bad p = [(a : ℂ)]) ∨
        ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ bad p = [1, α ^ 2, β ^ 2])
    (p : ℕ) (hp : p.Prime) :
    let roots := actualAdjointRoots (I := I) E bad
    roots p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ roots p = [(a : ℂ)]) ∨
      ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ roots p = [1, α ^ 2, β ^ 2] := by
  by_cases h : p.Coprime (2 * I.conductor E)
  · exact Or.inr (Or.inr ⟨_, _, I.dirichletInputs.satake_product E p hp h,
      (I.dirichletInputs.satake_norm E p hp h).1, actualAdjointRoots_at_unomitted E bad h⟩)
  · simpa only [actualAdjointRoots, ite_eq_right h] using hbad p hp h

private theorem adjointEulerFactor_conj_of_real (roots : ℕ → List ℂ) (p : ℕ) (s : ℝ)
    (hRoots : ((roots p).map conj).Perm (roots p)) :
    conj (symmetricSquareEulerFactor roots p (s : ℂ)) = symmetricSquareEulerFactor roots p (s : ℂ) := by
  let u : ℂ := (p : ℂ) ^ (-(s : ℂ))
  have hu : conj u = u := by
    have h : u = Complex.ofReal ((p : ℝ) ^ (-s)) := by
      rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast, Complex.ofReal_neg]
    simp [h]
  let f (r : ℂ) := (1 - r * u)⁻¹
  have hf (r : ℂ) : conj (f r) = f (conj r) := by
    simp only [f, map_inv₀, map_sub, map_one, map_mul, hu]
  change conj (((roots p).map f).prod) = ((roots p).map f).prod
  rw [map_list_prod]
  have he : ((roots p).map f).map conj = ((roots p).map conj).map f := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun r _ => hf r
  rw [he]
  exact (hRoots.map f).prod_eq

theorem adjointEulerProduct_real_at_one (L : ℂ → ℂ) (hL : ContinuousAt L 1)
    (roots : ℕ → List ℂ) (hdeg : ∀ p, p.Prime → (roots p).length ≤ 3)
    (hroots : ∀ p, p.Prime → ∀ r ∈ roots p, ‖r‖ ≤ 1)
    (hconj : ∀ p, p.Prime → ((roots p).map conj).Perm (roots p))
    (hmatch : ∀ s : ℂ, 1 < s.re → L s = ∏' p : Nat.Primes, symmetricSquareEulerFactor roots p s) :
    (L 1).im = 0 := by
  have hreal : MapsTo (fun x : ℝ => L (x : ℂ)) (Ioi 1) {z | conj z = z} := by
    intro x hx
    change conj (L (x : ℂ)) = L (x : ℂ)
    have hx' : 1 < (x : ℂ).re := hx
    rw [hmatch (x : ℂ) hx']
    have hp := (multipliable_symmetricSquareEulerFactor roots hdeg hroots hx').hasProd
    have hpc := hp.map (starRingEnd ℂ) Complex.continuous_conj
    have he : (fun p : Nat.Primes => conj (symmetricSquareEulerFactor roots p (x : ℂ))) =
        fun p : Nat.Primes => symmetricSquareEulerFactor roots p (x : ℂ) :=
      funext fun p => adjointEulerFactor_conj_of_real roots p x (hconj p p.property)
    simp only [Function.comp_def, he] at hpc
    exact hpc.unique hp
  have hclosed : IsClosed {z : ℂ | conj z = z} := isClosed_eq Complex.continuous_conj continuous_id
  have hc : ContinuousAt (fun x : ℝ => L (x : ℂ)) 1 :=
    (show ContinuousAt L ((1 : ℝ) : ℂ) by simpa using hL).comp Complex.continuous_ofReal.continuousAt
  have ht := hc.continuousWithinAt (s := Ioi 1)
  have hr := hclosed.mem_of_tendsto ht (eventually_mem_nhdsWithin.mono hreal)
  exact Complex.conj_eq_iff_im.mp (by simpa using hr)

/-- The full candidate normalized adjoint data with actual good-prime roots.
Convergence is a theorem, and the analytic continuation is compared to the
Euler product by equality on its usual half-plane. -/
def AdjointLData.ofActualEulerProduct {I : CurveInvariants} (E : RationalCurve)
    (bad : ℕ → List ℂ)
    (hbad : ∀ p, p.Prime → ¬p.Coprime (2 * I.conductor E) →
      bad p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ bad p = [(a : ℂ)]) ∨
        ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ bad p = [1, α ^ 2, β ^ 2])
    (Q : ℝ) (L : ℂ → ℂ) (hL : Differentiable ℂ L) {B : ℝ}
    (hmatch : ∀ s : ℂ, B < s.re → L s =
      ∏' p : Nat.Primes, symmetricSquareEulerFactor (actualAdjointRoots (I := I) E bad) p s)
    (hFE : AdjointBoundaryFunctionalEquation Q L)
    (hgrowth : ∀ B : ℝ, ∃ D T : ℝ, 0 ≤ D ∧ 0 ≤ T ∧ ∀ s : ℂ, s.re ∈ Icc (-1 / 2 : ℝ) B →
      1 ≤ |s.im| → ‖L s‖ ≤ D * Real.exp (T * |s.im|)) : AdjointLData Q (L 1).re := by
  let roots := actualAdjointRoots (I := I) E bad
  have hcases (p : ℕ) (hp : p.Prime) :
      roots p = [] ∨ (∃ a : ℝ, |a| ≤ 1 ∧ roots p = [(a : ℂ)]) ∨
        ∃ α β : ℂ, α * β = 1 ∧ ‖α‖ = 1 ∧ roots p = [1, α ^ 2, β ^ 2] :=
    actualAdjointRoots_cases E bad hbad p hp
  have hdeg (p : ℕ) (hp : p.Prime) : (roots p).length ≤ 3 := by
    rcases hcases p hp with h | ⟨a, _, h⟩ | ⟨α, β, _, _, h⟩ <;> rw [h] <;> norm_num
  have hnorm (p : ℕ) (hp : p.Prime) (r : ℂ) (hr : r ∈ roots p) : ‖r‖ ≤ 1 := by
    rcases hcases p hp with h | ⟨a, ha, h⟩ | ⟨α, β, hab, hα, h⟩
    · rw [h] at hr
      exact (List.not_mem_nil hr).elim
    · rw [h, List.mem_singleton] at hr
      simpa only [hr, Complex.norm_real, Real.norm_eq_abs] using ha
    · have hβ : ‖β‖ = 1 := by
        have H := congrArg norm hab
        simpa only [norm_mul, hα, one_mul, norm_one] using H
      rw [h] at hr
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> simp [norm_pow, hα, hβ]
  have hconj (p : ℕ) (hp : p.Prime) : ((roots p).map conj).Perm (roots p) := by
    rcases hcases p hp with he | ⟨a, _, he⟩ | ⟨α, β, hab, hα, he⟩
    · simp [he]
    · simp [he]
    · have hprod : α * conj α = 1 := by rw [Complex.mul_conj', hα]; norm_num
      have hα₀ : α ≠ 0 := fun h => by simp [h] at hab
      have hβ : conj α = β := mul_left_cancel₀ hα₀ (hprod.trans hab.symm)
      have hα' : conj β = α := by rw [← hβ, Complex.conj_conj]
      rw [he]
      simp only [List.map_cons, List.map_nil, map_one, map_pow, hβ, hα']
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
  have hmatch' := symmetricSquareEulerProduct_eq_of_far_right roots hdeg hnorm L (fun z _ => hL.analyticAt z) hmatch
  have hreal := adjointEulerProduct_real_at_one L hL.continuous.continuousAt roots hdeg hnorm hconj hmatch'
  exact {
    root := roots
    local_degree := hdeg
    local_root_norm := hnorm
    local_root_cases := hcases
    L := L
    entire := hL
    eulerProduct := fun s hs => by
      rw [hmatch' s hs]
      exact (multipliable_symmetricSquareEulerFactor roots hdeg hnorm hs).hasProd
    functionalEquation := hFE
    strip_exponential := hgrowth
    centralValue := Complex.ext rfl (by simpa using hreal) }

end
end AbcLFunctions
