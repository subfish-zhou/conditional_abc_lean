import AbcLFunctions.LocalFactors
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-! The four reflection steps in the proof of Lemma 2.1 and analytic gluing on tubes. -/

open Set
open scoped Topology

namespace AbcLFunctions.Continuation

open AbcLFunctions.LocalFactors

/-- The two folded Weyl reflections. -/
inductive Reflection
  | a
  | b

noncomputable section

/-- The real coordinates centered at the fixed point `(1/2, 1/2)`. -/
def centeredReal (z : ℂ × ℂ) : ℝ × ℝ :=
  (z.1.re - 1 / 2, z.2.re - 1 / 2)

/-- A tube with the indicated base in centered real coordinates. -/
def tube (U : Set (ℝ × ℝ)) : Set (ℂ × ℂ) :=
  centeredReal ⁻¹' U

theorem tube_open {U : Set (ℝ × ℝ)} (hU : IsOpen U) : IsOpen (tube U) := by
  apply hU.preimage
  unfold centeredReal
  fun_prop

theorem tube_convex {U : Set (ℝ × ℝ)} (hU : Convex ℝ U) : Convex ℝ (tube U) := by
  intro z hz w hw a b ha hb hab
  have h := hU hz hw ha hb hab
  change centeredReal (a • z + b • w) ∈ U
  change a • centeredReal z + b • centeredReal w ∈ U at h
  convert h using 1
  apply Prod.ext <;>
    simp only [centeredReal, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, smul_eq_mul] <;>
    linear_combination hab / 2

/-- The action of a reflection on the centered real base. -/
def Reflection.onBase : Reflection → (ℝ × ℝ) → (ℝ × ℝ)
  | .a, p => (-p.1, p.2 + 2 * p.1)
  | .b, p => (p.1 + p.2, -p.2)

def Reflection.onTube : Reflection → (ℂ × ℂ) → (ℂ × ℂ)
  | .a => reflectA
  | .b => reflectB

/-- The complex coordinate entering the reflection matrix in (2.4). -/
def Reflection.coordinate : Reflection → (ℂ × ℂ) → ℂ
  | .a => Prod.fst
  | .b => Prod.snd

/-- The centered real coordinate entering the reflection matrix. -/
def Reflection.baseCoordinate : Reflection → (ℝ × ℝ) → ℝ
  | .a => Prod.fst
  | .b => Prod.snd

/-- The matrix is used in the half-plane `Re z < 3/4`. -/
def Reflection.allowed (r : Reflection) : Set (ℝ × ℝ) :=
  {p | r.baseCoordinate p < 1 / 4}

theorem Reflection.onBase_involutive (r : Reflection) : Function.Involutive r.onBase := by
  intro p
  cases r <;> apply Prod.ext <;> simp [onBase]

theorem Reflection.onBase_centeredReal (r : Reflection) (z : ℂ × ℂ) :
    centeredReal (r.onTube z) = r.onBase (centeredReal z) := by
  cases r <;> apply Prod.ext <;>
    simp [centeredReal, onTube, onBase, reflectA, reflectB, Complex.add_re, Complex.sub_re,
      Complex.mul_re] <;> ring

theorem Reflection.coordinate_centeredReal (r : Reflection) (z : ℂ × ℂ) :
    r.baseCoordinate (centeredReal z) = (r.coordinate z).re - 1 / 2 := by
  cases r <;> rfl

/-- The base of the reflected tube, restricted to the allowed half-plane. -/
def Reflection.reflectedBase (r : Reflection) (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  (r.onBase ⁻¹' U) ∩ r.allowed

theorem Reflection.reflectedBase_open (r : Reflection) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) : IsOpen (r.reflectedBase U) := by
  apply IsOpen.inter (hU.preimage _) (isOpen_lt _ continuous_const)
  · cases r <;> unfold onBase <;> fun_prop
  · cases r <;> unfold baseCoordinate <;> fun_prop

theorem Reflection.reflectedBase_convex (r : Reflection) {U : Set (ℝ × ℝ)}
    (hU : Convex ℝ U) : Convex ℝ (r.reflectedBase U) := by
  intro p hp q hq a b ha hb hab
  have hMix := hU hp.1 hq.1 ha hb hab
  have hcoord : a * r.baseCoordinate p + b * r.baseCoordinate q < 1 / 4 := by
    have hp' : r.baseCoordinate p < 1 / 4 := hp.2
    have hq' : r.baseCoordinate q < 1 / 4 := hq.2
    rcases ha.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul, zero_add]
      have hb1 : b = 1 := by linarith
      simpa [hb1] using hq'
    · linarith [mul_lt_mul_of_pos_left hp' hpos, mul_le_mul_of_nonneg_left hq'.le hb]
  constructor
  · change r.onBase (a • p + b • q) ∈ U
    change a • r.onBase p + b • r.onBase q ∈ U at hMix
    convert hMix using 1
    cases r <;> apply Prod.ext <;> simp [onBase] <;> ring
  · change r.baseCoordinate (a • p + b • q) < 1 / 4
    cases r <;> simpa [baseCoordinate] using hcoord

theorem Reflection.mem_tube_reflectedBase (r : Reflection) (U : Set (ℝ × ℝ)) (z : ℂ × ℂ) :
    z ∈ tube (r.reflectedBase U) ↔ r.onTube z ∈ tube U ∧ (r.coordinate z).re < 3 / 4 := by
  change r.onBase (centeredReal z) ∈ U ∧ r.baseCoordinate (centeredReal z) < 1 / 4 ↔ _
  rw [← r.onBase_centeredReal, r.coordinate_centeredReal]
  change (r.onTube z ∈ tube U ∧ (r.coordinate z).re - 1 / 2 < 1 / 4) ↔ _
  constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩

/-- Convexification after one reflection step. -/
def enlarge (r : Reflection) (U : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  convexHull ℝ (U ∪ r.reflectedBase U)

theorem subset_enlarge (r : Reflection) (U : Set (ℝ × ℝ)) : U ⊆ enlarge r U :=
  subset_union_left.trans (subset_convexHull ℝ _)

theorem reflected_mem_enlarge (r : Reflection) {U : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ U) (h : r.onBase p ∈ r.allowed) : r.onBase p ∈ enlarge r U := by
  apply subset_convexHull ℝ _
  apply Or.inr
  refine ⟨?_, h⟩
  change r.onBase (r.onBase p) ∈ U
  rw [r.onBase_involutive p]
  exact hp

/-- The four successive restricted reflections carry the large positive quadrant to
the opposite quadrant, with every step in its prescribed half-plane. -/
theorem opposite_quadrant_subset_enlarged {B : ℝ} (hB : 0 ≤ B) {U : Set (ℝ × ℝ)}
    (hU : ∀ p : ℝ × ℝ, B < p.1 → B < p.2 → p ∈ U)
    {p : ℝ × ℝ} (hp₁ : p.1 < -B) (hp₂ : p.2 < -B) :
    p ∈ enlarge .b (enlarge .a (enlarge .b (enlarge .a U))) := by
  let q := -p
  have hq₁ : 0 < q.1 := by change 0 < -p.1; linarith
  have hq₂ : 0 < q.2 := by change 0 < -p.2; linarith
  have hq : q ∈ U := hU q (by change B < -p.1; linarith)
    (by change B < -p.2; linarith)
  let q₁ := Reflection.a.onBase q
  let q₂ := Reflection.b.onBase q₁
  let q₃ := Reflection.a.onBase q₂
  have h₁ : q₁ ∈ enlarge .a U := reflected_mem_enlarge _ hq (by
    change -q.1 < (1 : ℝ) / 4
    linarith)
  have h₂ : q₂ ∈ enlarge .b (enlarge .a U) := reflected_mem_enlarge _ h₁ (by
    change -(q.2 + 2 * q.1) < (1 : ℝ) / 4
    linarith)
  have h₃ : q₃ ∈ enlarge .a (enlarge .b (enlarge .a U)) :=
    reflected_mem_enlarge _ h₂ (by
      change -(-q.1 + (q.2 + 2 * q.1)) < (1 : ℝ) / 4
      linarith)
  have h₄ : Reflection.b.onBase q₃ ∈ enlarge .b (enlarge .a (enlarge .b (enlarge .a U))) :=
    reflected_mem_enlarge _ h₃ (by
      change -(-(q.2 + 2 * q.1) + 2 * (-q.1 + (q.2 + 2 * q.1))) < (1 : ℝ) / 4
      linarith)
  have hq₄ : Reflection.b.onBase q₃ = p := by
    apply Prod.ext <;> simp [q₃, q₂, q₁, q, Reflection.onBase] <;> ring
  exact hq₄ ▸ h₄

/-- A convex real base containing a large positive quadrant and its opposite is all of
the real plane. -/
theorem convex_eq_univ_of_opposite_quadrants {B : ℝ} {U : Set (ℝ × ℝ)}
    (h : Convex ℝ U) (hPos : ∀ p : ℝ × ℝ, B < p.1 → B < p.2 → p ∈ U)
    (hNeg : ∀ p : ℝ × ℝ, p.1 < -B → p.2 < -B → p ∈ U) :
    U = univ := by
  apply eq_univ_of_forall
  intro p
  let t := |p.1| + |p.2| + |B| + 1
  have h₁ : B < p.1 + t := by dsimp [t]; linarith [neg_abs_le p.1, abs_nonneg p.2, le_abs_self B]
  have h₂ : B < p.2 + t := by dsimp [t]; linarith [abs_nonneg p.1, neg_abs_le p.2, le_abs_self B]
  have h₃ : p.1 - t < -B := by dsimp [t]; linarith [le_abs_self p.1, abs_nonneg p.2, le_abs_self B]
  have h₄ : p.2 - t < -B := by dsimp [t]; linarith [abs_nonneg p.1, le_abs_self p.2, le_abs_self B]
  have hm := h (hPos (p.1 + t, p.2 + t) h₁ h₂) (hNeg (p.1 - t, p.2 - t) h₃ h₄)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  convert hm using 1
  apply Prod.ext <;> simp <;> ring

/-- Four reflected convexifications suffice to reach the whole plane. -/
theorem enlarge_four_eq_univ {B : ℝ} (hB : 0 ≤ B) {U : Set (ℝ × ℝ)}
    (hU : ∀ p : ℝ × ℝ, B < p.1 → B < p.2 → p ∈ U) :
    enlarge .b (enlarge .a (enlarge .b (enlarge .a U))) = univ := by
  apply convex_eq_univ_of_opposite_quadrants (convex_convexHull ℝ _)
  · intro p hp₁ hp₂
    exact subset_enlarge _ _ (subset_enlarge _ _ (subset_enlarge _ _
      (subset_enlarge _ _ (hU p hp₁ hp₂))))
  · intro p hp₁ hp₂
    exact opposite_quadrant_subset_enlarged hB hU hp₁ hp₂

/-- Two analytic maps on open sets glue when they agree on the intersection. -/
theorem analytic_glue {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U V : Set (ℂ × ℂ)} (hU : IsOpen U) (hV : IsOpen V)
    {f g : ℂ × ℂ → E} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g V)
    (heq : EqOn f g (U ∩ V)) :
    ∃ H, AnalyticOnNhd ℂ H (U ∪ V) ∧ EqOn H f U ∧ EqOn H g V := by
  classical
  let H : ℂ × ℂ → E := U.piecewise f g
  have hfH : EqOn f H U := fun z hz => (piecewise_eq_of_mem U f g hz).symm
  have hgH : EqOn g H V := by
    intro z hz
    by_cases h : z ∈ U
    · rw [show H z = f z from piecewise_eq_of_mem U f g h]
      exact (heq ⟨h, hz⟩).symm
    · exact (piecewise_eq_of_notMem U f g h).symm
  refine ⟨H, ?_, hfH.symm, hgH.symm⟩
  rintro z (hz | hz)
  · exact hf.congr hU hfH z hz
  · exact hg.congr hV hgH z hz

/-- A reflected analytic germ patches to the preceding tube once the functional
equation has been checked on a nonempty neighborhood in the overlap. -/
theorem Reflection.glue_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (r : Reflection) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hconv : Convex ℝ U) {f g : ℂ × ℂ → E}
    (hf : AnalyticOnNhd ℂ f (tube U))
    (hg : AnalyticOnNhd ℂ g (tube (r.reflectedBase U)))
    {z : ℂ × ℂ} (hz : z ∈ tube U ∩ tube (r.reflectedBase U))
    (hFE : f =ᶠ[𝓝 z] g) :
    ∃ H, AnalyticOnNhd ℂ H (tube (U ∪ r.reflectedBase U)) ∧
      EqOn H f (tube U) ∧ EqOn H g (tube (r.reflectedBase U)) := by
  have hi : IsPreconnected (tube U ∩ tube (r.reflectedBase U)) :=
    ((tube_convex hconv).inter (tube_convex (r.reflectedBase_convex hconv))).isPreconnected
  have hfg := (hf.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq
    (hg.mono inter_subset_right) hi hz hFE
  exact analytic_glue (tube_open hU) (tube_open (r.reflectedBase_open hU)) hf hg hfg

/-- The complex reflection is affine and analytic. -/
theorem Reflection.analyticAt_onTube (r : Reflection) (z : ℂ × ℂ) :
    AnalyticAt ℂ r.onTube z := by
  cases r
  · change AnalyticAt ℂ (fun p : ℂ × ℂ => (1 - p.1, p.2 + 2 * p.1 - 1)) z
    exact (analyticAt_const.sub analyticAt_fst).prod
      ((analyticAt_snd.add (analyticAt_const.mul analyticAt_fst)).sub analyticAt_const)
  · change AnalyticAt ℂ (fun p : ℂ × ℂ => (p.1 + p.2 - 1 / 2, 1 - p.2)) z
    exact ((analyticAt_fst.add analyticAt_snd).sub analyticAt_const).prod
      (analyticAt_const.sub analyticAt_snd)

theorem Reflection.analyticAt_coordinate (r : Reflection) (z : ℂ × ℂ) :
    AnalyticAt ℂ r.coordinate z := by
  cases r
  · exact analyticAt_fst
  · exact analyticAt_snd

theorem Reflection.analyticOnNhd_matrixAction {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (r : Reflection) {U : Set (ℝ × ℝ)}
    {M : ℂ → (E →L[ℂ] E)} (hM : AnalyticOnNhd ℂ M {u | u.re < 3 / 4})
    {f : ℂ × ℂ → E} (hf : AnalyticOnNhd ℂ f (tube U)) :
    AnalyticOnNhd ℂ (fun z => M (r.coordinate z) (f (r.onTube z)))
      (tube (r.reflectedBase U)) := by
  intro z hz
  obtain ⟨hreflect, hcoord⟩ := (r.mem_tube_reflectedBase _ _).mp hz
  exact ((ContinuousLinearMap.id ℂ (E →L[ℂ] E)).analyticAt_bilinear _).comp
    (((hM _ hcoord).comp (r.analyticAt_coordinate z)).prod
      ((hf _ hreflect).comp (r.analyticAt_onTube z)))

/-- The form of Bochner's tube theorem on pairs of complex coordinates. -/
def TubeConvexification (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ {U : Set (ℝ × ℝ)}, IsOpen U → IsConnected U →
    ∀ {f : ℂ × ℂ → E}, AnalyticOnNhd ℂ f (tube U) →
      ∃ g, AnalyticOnNhd ℂ g (tube (convexHull ℝ U)) ∧ EqOn g f (tube U)

/-- Transport the finite-coordinate statement of Bochner's theorem to the centered pair
coordinates used by the two-variable series. -/
theorem tubeConvexification_of_finTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (bochner : ∀ {A : Set (Fin 2 → ℝ)}, IsOpen A → IsConnected A →
      ∀ {f : (Fin 2 → ℂ) → E}, AnalyticOnNhd ℂ f {z | (fun i => (z i).re) ∈ A} →
        ∃ g, AnalyticOnNhd ℂ g {z | (fun i => (z i).re) ∈ convexHull ℝ A} ∧
          EqOn g f {z | (fun i => (z i).re) ∈ A}) :
    TubeConvexification E := by
  intro U hU hConnected f hf
  let r := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let c := ContinuousLinearEquiv.finTwoArrow ℂ ℂ
  let center : ℂ × ℂ := (1 / 2, 1 / 2)
  let embed : (Fin 2 → ℂ) → ℂ × ℂ := fun z => c z + center
  let coords : (ℂ × ℂ) → Fin 2 → ℂ := fun z => c.symm (z - center)
  let A := r.symm '' U
  have himage (S : Set (ℝ × ℝ)) : r.symm '' S = r ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      simpa using hp
    · intro hx
      exact ⟨r x, hx, r.symm_apply_apply x⟩
  have hA : IsOpen A := by
    rw [show A = r ⁻¹' U from himage _]
    exact hU.preimage r.continuous
  have hAc : IsConnected A := hConnected.image _ r.symm.continuous.continuousOn
  have hConv : convexHull ℝ A = r ⁻¹' convexHull ℝ U := by
    rw [← himage]
    exact (r.symm.toLinearMap.image_convexHull U).symm
  have hEmbed (z : Fin 2 → ℂ) :
      centeredReal (embed z) = r (fun i => (z i).re) := by
    apply Prod.ext <;> simp [centeredReal, embed, c, center, r, Complex.add_re]
  have hEmbedCoords (z : ℂ × ℂ) : embed (coords z) = z := by
    simp [embed, coords]
  have hAembed : AnalyticOnNhd ℂ (f ∘ embed) {z | (fun i => (z i).re) ∈ A} := by
    intro z hz
    have hz' : embed z ∈ tube U := by
      change centeredReal (embed z) ∈ U
      rw [hEmbed]
      exact show (fun i => (z i).re) ∈ r ⁻¹' U by rwa [← himage]
    exact (hf _ hz').comp ((c.toContinuousLinearMap.analyticAt _).add analyticAt_const)
  obtain ⟨g, hg, hgf⟩ := bochner hA hAc hAembed
  refine ⟨g ∘ coords, ?_, ?_⟩
  · intro z hz
    have hz' : coords z ∈ {z | (fun i => (z i).re) ∈ convexHull ℝ A} := by
      change (fun i => (coords z i).re) ∈ convexHull ℝ A
      rw [hConv]
      change r (fun i => (coords z i).re) ∈ convexHull ℝ U
      rwa [← hEmbed, hEmbedCoords]
    exact (hg _ hz').comp ((c.symm.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_id.sub analyticAt_const))
  · intro z hz
    have hz' : coords z ∈ {z | (fun i => (z i).re) ∈ A} := by
      change (fun i => (coords z i).re) ∈ A
      rw [show A = r ⁻¹' U from himage _]
      change r (fun i => (coords z i).re) ∈ U
      rwa [← hEmbed, hEmbedCoords]
    simpa only [Function.comp_apply, hEmbedCoords] using hgf hz'

private theorem tube_mono {U V : Set (ℝ × ℝ)} (h : U ⊆ V) : tube U ⊆ tube V :=
  preimage_mono h

/-- The analytic continuation step for a holomorphic reflection matrix. The seed lies in
the initial tube together with its reflected point, so its functional equation is inherited
by any extension of the initial function. -/
theorem Reflection.extend_matrix_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (convexify : TubeConvexification E)
    (r : Reflection) {U₀ U : Set (ℝ × ℝ)} (hU₀ : IsOpen U₀) (hUU : U₀ ⊆ U)
    (hU : IsOpen U) (hconv : Convex ℝ U) {f₀ f : ℂ × ℂ → E}
    (hf : AnalyticOnNhd ℂ f (tube U)) (hext : EqOn f f₀ (tube U₀))
    {M : ℂ → (E →L[ℂ] E)} (hM : AnalyticOnNhd ℂ M {u | u.re < 3 / 4})
    {z : ℂ × ℂ} (hz : z ∈ tube U₀) (hzr : r.onTube z ∈ tube U₀)
    (hzreg : (r.coordinate z).re < 3 / 4)
    (hFE : f₀ =ᶠ[𝓝 z] fun w => M (r.coordinate w) (f₀ (r.onTube w))) :
    ∃ g, AnalyticOnNhd ℂ g (tube (enlarge r U)) ∧ EqOn g f (tube U) := by
  have htube : IsOpen (tube U₀) := tube_open hU₀
  have hNear : f =ᶠ[𝓝 z] f₀ := hext.eventuallyEq_of_mem (htube.mem_nhds hz)
  have hReflected : f =ᶠ[𝓝 (r.onTube z)] f₀ :=
    hext.eventuallyEq_of_mem (htube.mem_nhds hzr)
  have hReflectedNear :
      (fun w => M (r.coordinate w) (f₀ (r.onTube w))) =ᶠ[𝓝 z]
        (fun w => M (r.coordinate w) (f (r.onTube w))) := by
    filter_upwards [hReflected.comp_tendsto (r.analyticAt_onTube z).continuousAt] with w hw
    change f (r.onTube w) = f₀ (r.onTube w) at hw
    rw [hw]
  have hz' : z ∈ tube U ∩ tube (r.reflectedBase U) :=
    ⟨tube_mono hUU hz, (r.mem_tube_reflectedBase _ _).mpr ⟨tube_mono hUU hzr, hzreg⟩⟩
  obtain ⟨F, hF, hFU, _⟩ := r.glue_step hU hconv hf
    (r.analyticOnNhd_matrixAction hM hf) hz' (hNear.trans (hFE.trans hReflectedNear))
  have hconnected : IsConnected (U ∪ r.reflectedBase U) := by
    have hx : centeredReal z ∈ U ∩ r.reflectedBase U := hz'
    exact IsConnected.union ⟨_, hx⟩ (hconv.isConnected ⟨_, hx.1⟩)
      ((r.reflectedBase_convex hconv).isConnected ⟨_, hx.2⟩)
  obtain ⟨G, hG, heq⟩ := convexify (hU.union (r.reflectedBase_open hU)) hconnected hF
  exact ⟨G, hG, (heq.mono (tube_mono subset_union_left)).trans hFU⟩

/-- Once the two initial germ equations have been verified, four holomorphic reflection
steps and Bochner's theorem extend the regularized series to the entire plane. -/
theorem exists_entire_of_reflection_germs {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (convexify : TubeConvexification E)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : ℂ × ℂ → E} (hf : AnalyticOnNhd ℂ f (tube U))
    {B : ℝ} (hB : 0 ≤ B) (hlarge : ∀ p : ℝ × ℝ, B < p.1 → B < p.2 → p ∈ U)
    {M : Reflection → ℂ → (E →L[ℂ] E)}
    (hM : ∀ r, AnalyticOnNhd ℂ (M r) {u | u.re < 3 / 4})
    (z : Reflection → ℂ × ℂ)
    (hz : ∀ r, z r ∈ tube U ∧ r.onTube (z r) ∈ tube U ∧ (r.coordinate (z r)).re < 3 / 4)
    (hFE : ∀ r, f =ᶠ[𝓝 (z r)] fun w => M r (r.coordinate w) (f (r.onTube w))) :
    ∃ H, AnalyticOnNhd ℂ H univ ∧ EqOn H f (tube U) := by
  have step (r : Reflection) {V : Set (ℝ × ℝ)} (hUV : U ⊆ V) (hV : IsOpen V)
      (hVc : Convex ℝ V) {g : ℂ × ℂ → E} (hg : AnalyticOnNhd ℂ g (tube V))
      (hgf : EqOn g f (tube U)) :
      ∃ k, AnalyticOnNhd ℂ k (tube (enlarge r V)) ∧ EqOn k f (tube U) := by
    obtain ⟨k, hk, hkg⟩ := r.extend_matrix_step convexify hU hUV hV hVc hg hgf
      (hM r) (hz r).1 (hz r).2.1 (hz r).2.2 (hFE r)
    exact ⟨k, hk, (hkg.mono (tube_mono hUV)).trans hgf⟩
  have open_step (r : Reflection) {V : Set (ℝ × ℝ)} (hV : IsOpen V) :
      IsOpen (enlarge r V) :=
    (hV.union (r.reflectedBase_open hV)).convexHull
  let U₁ := enlarge .a U
  let U₂ := enlarge .b U₁
  let U₃ := enlarge .a U₂
  have hU₁ : IsOpen U₁ := open_step .a hU
  have hU₂ : IsOpen U₂ := open_step .b hU₁
  have hU₃ : IsOpen U₃ := open_step .a hU₂
  have hUU₁ : U ⊆ U₁ := subset_enlarge .a U
  have hUU₂ : U ⊆ U₂ := hUU₁.trans (subset_enlarge .b U₁)
  have hUU₃ : U ⊆ U₃ := hUU₂.trans (subset_enlarge .a U₂)
  obtain ⟨f₁, hf₁, heq₁⟩ := step .a (Subset.rfl : U ⊆ U) hU hconv hf (fun _ _ => rfl)
  obtain ⟨f₂, hf₂, heq₂⟩ := step .b hUU₁ hU₁ (convex_convexHull ℝ _) hf₁ heq₁
  obtain ⟨f₃, hf₃, heq₃⟩ := step .a hUU₂ hU₂ (convex_convexHull ℝ _) hf₂ heq₂
  obtain ⟨f₄, hf₄, heq₄⟩ := step .b hUU₃ hU₃ (convex_convexHull ℝ _) hf₃ heq₃
  have hh : enlarge .b U₃ = univ := enlarge_four_eq_univ hB hlarge
  exact ⟨f₄, by simpa [hh, tube] using hf₄, heq₄⟩

end

end AbcLFunctions.Continuation
