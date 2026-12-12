import AbcLFunctions.ContinuationBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Tactic

/-! Polynomial growth in the continuation argument of Lemma 2.1. -/

open Set Filter
open scoped Topology BigOperators

namespace AbcLFunctions.Continuation

noncomputable section

/-- A polynomial bound on the tube over each compact subset of the real base.
On such a tube the norm of the pair and the sum of its imaginary heights are
comparable after adding one. -/
def TubePolynomialGrowth {E : Type*} [Norm E] (f : ℂ × ℂ → E) (U : Set (ℝ × ℝ)) : Prop :=
  ∀ K, IsCompact K → K ⊆ U → ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
    ∀ z ∈ tube K, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k

variable {E : Type*} [NormedAddCommGroup E]

theorem TubePolynomialGrowth.congr {f g : ℂ × ℂ → E} {U : Set (ℝ × ℝ)}
    (hf : TubePolynomialGrowth f U) (heq : EqOn f g (tube U)) : TubePolynomialGrowth g U := by
  intro K hK hKU
  obtain ⟨C, hC, k, h⟩ := hf K hK hKU
  exact ⟨C, hC, k, fun z hz => (heq (hKU hz)) ▸ h z hz⟩

private theorem tubePolynomialGrowth_of_local {f : ℂ × ℂ → E} {U : Set (ℝ × ℝ)}
    (hlocal : ∀ p ∈ U, ∃ V ∈ 𝓝 p, ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
      ∀ z ∈ tube V, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k) : TubePolynomialGrowth f U := by
  classical
  intro K hK hKU
  choose! V hV C hC k h using fun p (hp : p ∈ K) => hlocal p (hKU hp)
  obtain ⟨F, hFK, hcover⟩ := hK.elim_nhds_subcover V hV
  refine ⟨∑ p ∈ F, C p, Finset.sum_nonneg (fun p hp => hC p (hFK p hp)), F.sup k, ?_⟩
  intro z hz
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp (hcover hz)
  exact (h p (hFK p hp) z hzp).trans (mul_le_mul
    (Finset.single_le_sum (fun q hq => hC q (hFK q hq)) hp)
    (pow_le_pow_right₀ (by simp) (Finset.le_sup hp)) (by positivity)
    (Finset.sum_nonneg (fun q hq => hC q (hFK q hq))))

private theorem TubePolynomialGrowth.local {f : ℂ × ℂ → E} {U : Set (ℝ × ℝ)}
    (h : TubePolynomialGrowth f U) (hU : IsOpen U) {p : ℝ × ℝ} (hp : p ∈ U) :
    ∃ V ∈ 𝓝 p, ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ,
      ∀ z ∈ tube V, ‖f z‖ ≤ C * (1 + ‖z‖) ^ k := by
  obtain ⟨K, hK, hpK, hKU⟩ := exists_compact_subset hU hp
  exact ⟨K, mem_interior_iff_mem_nhds.mp hpK, h K hK hKU⟩

theorem TubePolynomialGrowth.union {f : ℂ × ℂ → E} {U V : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hV : IsOpen V) (hfU : TubePolynomialGrowth f U)
    (hfV : TubePolynomialGrowth f V) : TubePolynomialGrowth f (U ∪ V) :=
  tubePolynomialGrowth_of_local fun _ hp => hp.elim (hfU.local hU) (hfV.local hV)

/-- In particular, extracting a coordinate or taking the sign average of an
entire vector continuation preserves the polynomial bound. -/
theorem TubePolynomialGrowth.comp_clm [NormedSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ × ℂ → E} {U : Set (ℝ × ℝ)} (hf : TubePolynomialGrowth f U) (L : E →L[ℂ] F) :
    TubePolynomialGrowth (fun z => L (f z)) U := by
  intro K hK hKU
  obtain ⟨C, hC, k, h⟩ := hf K hK hKU
  refine ⟨‖L‖ * C, by positivity, k, fun z hz => ?_⟩
  exact (L.le_opNorm (f z)).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _))

/-- A finite set in a connected open real base lies in a connected open
sub-base that is contained in a compact subset of the original base. -/
private theorem exists_connected_open_cover {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUc : IsConnected U) {F : Finset (ℝ × ℝ)} (hFU : ↑F ⊆ U) :
    ∃ V K, IsOpen V ∧ IsConnected V ∧ IsCompact K ∧ (↑F : Set (ℝ × ℝ)) ⊆ V ∧
      V ⊆ K ∧ K ⊆ U := by
  classical
  obtain ⟨a, ha⟩ := hUc.nonempty
  let t := insert a F
  have ht : (↑t : Set (ℝ × ℝ)) ⊆ U := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxF
    · exact ha
    · exact hFU hxF
  let paths (x : t) := (hU.isConnected_iff_isPathConnected.mp hUc).joinedIn a ha x (ht x.2)
  let S := ⋃ x : t, range (paths x).somePath
  have hSa : a ∈ S := mem_iUnion.mpr ⟨⟨a, Finset.mem_insert_self _ _⟩, ⟨0, by simp⟩⟩
  have hFS : (↑F : Set (ℝ × ℝ)) ⊆ S :=
    fun x hx => mem_iUnion.mpr ⟨⟨x, Finset.mem_insert_of_mem hx⟩, ⟨1, by simp⟩⟩
  have hSc : IsCompact S := isCompact_iUnion fun x => isCompact_range (paths x).somePath.continuous
  have hSp : IsPreconnected S := isPreconnected_iUnion ⟨a, mem_iInter.mpr fun x => ⟨0, by simp⟩⟩
    (fun x => (isConnected_range (paths x).somePath.continuous).isPreconnected)
  have hSU : S ⊆ U := iUnion_subset fun x => by
    rintro _ ⟨y, rfl⟩
    exact (paths x).somePath_mem y
  obtain ⟨K, hKN, hKc, hKU⟩ := exists_mem_nhdsSet_isCompact_mapsTo
    (f := id) continuous_id hSc hU hSU
  have hSi : S ⊆ interior K := subset_interior_iff_mem_nhdsSet.mpr hKN
  let V := connectedComponentIn (interior K) a
  exact ⟨V, K, isOpen_interior.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hSi hSa), hKc,
    hFS.trans (hSp.subset_connectedComponentIn hSa hSi),
    (connectedComponentIn_subset _ _).trans interior_subset, hKU⟩

private theorem shifted_norm_bounds {R : ℝ} (hR : 0 ≤ R) {z : ℂ × ℂ}
    (hz : ‖centeredReal z‖ ≤ R) :
    let D := (z.1 + ((R + 1 : ℝ) : ℂ)) * (z.2 + ((R + 1 : ℝ) : ℂ))
    0 < ‖D‖ ∧ 1 + ‖z‖ ≤ (R + 3) * ‖D‖ ∧
      ‖D‖ ≤ (R + 2) ^ 2 * (1 + ‖z‖) ^ 2 := by
  let K : ℂ := ((R + 1 : ℝ) : ℂ)
  have hK : ‖K‖ = R + 1 := by
    change ‖((R + 1 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hre₁ : |z.1.re - 1 / 2| ≤ R := (norm_fst_le (centeredReal z)).trans hz
  have hre₂ : |z.2.re - 1 / 2| ≤ R := (norm_snd_le (centeredReal z)).trans hz
  have hshift (w : ℂ) (hw : |w.re - 1 / 2| ≤ R) : 1 ≤ ‖w + K‖ := by
    have h : 1 ≤ (w + K).re := by
      simp only [K, Complex.add_re, Complex.ofReal_re]
      linarith [(abs_le.mp hw).1]
    exact h.trans (Complex.re_le_norm _)
  have h₁ := hshift z.1 hre₁
  have h₂ := hshift z.2 hre₂
  let P := ‖z.1 + K‖ * ‖z.2 + K‖
  have hP₁ : ‖z.1 + K‖ ≤ P := le_mul_of_one_le_right (norm_nonneg _) h₂
  have hP₂ : ‖z.2 + K‖ ≤ P := le_mul_of_one_le_left (norm_nonneg _) h₁
  have hP : 1 ≤ P := h₁.trans hP₁
  have hdom (w : ℂ) (hw : ‖w + K‖ ≤ P) : ‖w‖ ≤ P + (R + 1) := by
    simpa [hK] using (norm_sub_le (w + K) K).trans (add_le_add_left hw ‖K‖)
  have hupper (w : ℂ) (hw : ‖w‖ ≤ ‖z‖) : ‖w + K‖ ≤ (R + 2) * (1 + ‖z‖) := by
    calc
      _ ≤ ‖z‖ + (R + 1) := (norm_add_le _ _).trans (add_le_add hw hK.le)
      _ ≤ _ := by nlinarith [norm_nonneg z]
  change 0 < ‖(z.1 + K) * (z.2 + K)‖ ∧ _
  simp only [norm_mul]
  refine ⟨lt_of_lt_of_le zero_lt_one hP, ?_, ?_⟩
  · have hle : ‖z‖ ≤ P + (R + 1) := max_le (hdom _ hP₁) (hdom _ hP₂)
    change 1 + ‖z‖ ≤ (R + 3) * P
    nlinarith [mul_nonneg hR (sub_nonneg.mpr hP)]
  · rw [← mul_pow, pow_two]
    exact mul_le_mul (hupper z.1 (norm_fst_le z)) (hupper z.2 (norm_snd_le z))
      (norm_nonneg _) (by positivity)

/-- The polynomial-growth part of Bochner continuation, as used after the
four reflections in Lemma 2.1. A compact finite collection of paths provides
an open connected sub-base with a single polynomial bound. -/
theorem TubePolynomialGrowth.convexification [NormedSpace ℂ E] (convexify : TubeConvexification ℂ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsConnected U)
    {f g : ℂ × ℂ → E} (hf : TubePolynomialGrowth f U)
    (hg : AnalyticOnNhd ℂ g (tube (convexHull ℝ U))) (hext : EqOn g f (tube U)) :
    TubePolynomialGrowth g (convexHull ℝ U) := by
  apply tubePolynomialGrowth_of_local
  intro p hp
  rw [convexHull_eq_union_convexHull_finite_subsets] at hp
  obtain ⟨F, hFU, hpF⟩ := mem_iUnion₂.mp hp
  obtain ⟨V, K, hV, hVc, hK, hFV, hVK, hKU⟩ := exists_connected_open_cover hU hUc hFU
  have hVU := hVK.trans hKU
  have hpV := convexHull_mono hFV hpF
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℝ × ℝ)
  have hVR : convexHull ℝ V ⊆ Metric.closedBall 0 R :=
    convexHull_min (hVK.trans hKR) (convex_closedBall 0 R)
  obtain ⟨C, hC, k, hbound⟩ := hf K hK hKU
  let D : ℂ × ℂ → ℂ := fun z => (z.1 + ((R + 1 : ℝ) : ℂ)) * (z.2 + ((R + 1 : ℝ) : ℂ))
  have hD (z : ℂ × ℂ) (hz : z ∈ tube (convexHull ℝ V)) :=
    shifted_norm_bounds hR.le (show ‖centeredReal z‖ ≤ R from by
      simpa [Metric.mem_closedBall, dist_zero_right] using hVR hz)
  have hDan (z : ℂ × ℂ) : AnalyticAt ℂ D z :=
    (analyticAt_fst.add analyticAt_const).mul (analyticAt_snd.add analyticAt_const)
  have hVconv : tube V ⊆ tube (convexHull ℝ V) := preimage_mono (subset_convexHull ℝ _)
  refine ⟨convexHull ℝ V, hV.convexHull.mem_nhds hpV,
    C * (R + 3) ^ k * (R + 2) ^ (2 * k), by positivity, 2 * k, ?_⟩
  intro z hz
  obtain ⟨ℓ, hℓ, hℓz⟩ := exists_dual_vector'' ℂ (g z)
  let q : ℂ × ℂ → ℂ := fun w => ℓ (g w) / D w ^ k
  have hq : AnalyticOnNhd ℂ q (tube (convexHull ℝ V)) := by
    intro w hw
    exact ((ℓ.analyticAt (g w)).comp (hg _ (convexHull_mono hVU hw))).div ((hDan _).pow _)
      (pow_ne_zero _ (norm_pos_iff.mp (hD w hw).1))
  have hqBound (w : ℂ × ℂ) (hw : w ∈ tube V) : ‖q w‖ ≤ C * (R + 3) ^ k := by
    have hDw := hD w (hVconv hw)
    dsimp only [q]
    rw [norm_div, norm_pow]
    apply (div_le_iff₀ (pow_pos hDw.1 _)).mpr
    calc
      _ ≤ ‖g w‖ := (ℓ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hℓ)
      _ ≤ C * (1 + ‖w‖) ^ k := by rw [hext (hVU hw)]; exact hbound w (hVK hw)
      _ ≤ C * ((R + 3) * ‖D w‖) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hDw.2.1 _) hC
      _ = _ := by rw [mul_pow, mul_assoc]
  have hqz := norm_le_of_convexification convexify hV hVc (hq.mono hVconv) hq
    (fun _ _ => rfl) hqBound hz
  have hDz := hD z hz
  change ‖ℓ (g z) / D z ^ k‖ ≤ _ at hqz
  rw [hℓz, norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), norm_pow] at hqz
  calc
    _ ≤ C * (R + 3) ^ k * ‖D z‖ ^ k := (div_le_iff₀ (pow_pos hDz.1 _)).mp hqz
    _ ≤ C * (R + 3) ^ k * ((R + 2) ^ 2 * (1 + ‖z‖) ^ 2) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hDz.2.2 _) (by positivity)
    _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul]; ring

private theorem Reflection.one_add_norm_onTube_le (r : Reflection) (z : ℂ × ℂ) :
    1 + ‖r.onTube z‖ ≤ 4 * (1 + ‖z‖) := by
  have h₁ := norm_fst_le z
  have h₂ := norm_snd_le z
  have hn := norm_nonneg z
  suffices ‖r.onTube z‖ ≤ 1 + 3 * ‖z‖ by linarith
  cases r
  · change max ‖1 - z.1‖ ‖z.2 + 2 * z.1 - 1‖ ≤ _
    apply max_le
    · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    · calc
        _ ≤ ‖z.2 + 2 * z.1‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖z.2‖ + ‖(2 : ℂ)‖ * ‖z.1‖ + ‖(1 : ℂ)‖ := by
          rw [← norm_mul]
          exact add_le_add_left (norm_add_le _ _) _
        _ ≤ _ := by norm_num; linarith
  · change max ‖z.1 + z.2 - 1 / 2‖ ‖1 - z.2‖ ≤ _
    apply max_le
    · calc
        _ ≤ ‖z.1 + z.2‖ + ‖(1 / 2 : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖z.1‖ + ‖z.2‖ + ‖(1 / 2 : ℂ)‖ := add_le_add_left (norm_add_le _ _) _
        _ ≤ _ := by norm_num [norm_div]; linarith
    · exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)

/-- A reflection with a polynomially bounded matrix preserves polynomial
growth on compact subsets of the reflected real base. -/
theorem Reflection.polynomialGrowth_matrixAction [NormedSpace ℂ E] (r : Reflection)
    {U : Set (ℝ × ℝ)} {f : ℂ × ℂ → E} {M : ℂ → (E →L[ℂ] E)}
    (hf : TubePolynomialGrowth f U)
    (hM : TubePolynomialGrowth (fun z => M (r.coordinate z)) r.allowed) :
    TubePolynomialGrowth (fun z => M (r.coordinate z) (f (r.onTube z))) (r.reflectedBase U) := by
  intro K hK hKU
  have hK' : IsCompact (r.onBase '' K) := hK.image (by cases r <;> unfold onBase <;> fun_prop)
  obtain ⟨C, hC, k, hbound⟩ := hf (r.onBase '' K) hK' (by
    rintro _ ⟨p, hp, rfl⟩
    exact (hKU hp).1)
  obtain ⟨A, hA, m, hMbound⟩ := hM K hK (fun _ hp => (hKU hp).2)
  refine ⟨A * (C * 4 ^ k), by positivity, m + k, fun z hz => ?_⟩
  have hzr : r.onTube z ∈ tube (r.onBase '' K) := by
    change centeredReal (r.onTube z) ∈ r.onBase '' K
    rw [r.onBase_centeredReal]
    exact mem_image_of_mem _ hz
  have hfb : ‖f (r.onTube z)‖ ≤ (C * 4 ^ k) * (1 + ‖z‖) ^ k := by
    calc
      _ ≤ C * (1 + ‖r.onTube z‖) ^ k := hbound _ hzr
      _ ≤ C * (4 * (1 + ‖z‖)) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (r.one_add_norm_onTube_le z) _) hC
      _ = _ := by rw [mul_pow, mul_assoc]
  calc
    _ ≤ ‖M (r.coordinate z)‖ * ‖f (r.onTube z)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (A * (1 + ‖z‖) ^ m) * ((C * 4 ^ k) * (1 + ‖z‖) ^ k) :=
      mul_le_mul (hMbound z hz) hfb (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- Bounds on closed sub-strips of the matrix's one complex coordinate give
the corresponding matrix bound on the reflected two-variable tube. -/
theorem Reflection.matrixGrowth_of_coordinate_bounds [NormedSpace ℂ E] (r : Reflection)
    {M : ℂ → (E →L[ℂ] E)}
    (hM : ∀ K : Set ℝ, IsCompact K → K ⊆ Iio (3 / 4 : ℝ) →
      ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ z : ℂ, z.re ∈ K → ‖M z‖ ≤ C * (1 + |z.im|) ^ k) :
    TubePolynomialGrowth (fun z => M (r.coordinate z)) r.allowed := by
  intro K hK hKU
  let R : ℝ × ℝ → ℝ := fun p => r.baseCoordinate p + 1 / 2
  have hR : Continuous R := by cases r <;> unfold R baseCoordinate <;> fun_prop
  obtain ⟨C, hC, k, hbound⟩ := hM (R '' K) (hK.image hR) (by
    rintro _ ⟨p, hp, rfl⟩
    have h : r.baseCoordinate p < 1 / 4 := hKU hp
    change r.baseCoordinate p + 1 / 2 < 3 / 4
    linarith)
  refine ⟨C, hC, k, fun z hz => ?_⟩
  have hre : (r.coordinate z).re ∈ R '' K := by
    refine ⟨centeredReal z, hz, ?_⟩
    dsimp only [R]
    rw [r.coordinate_centeredReal, sub_add_cancel]
  have hcoord : ‖r.coordinate z‖ ≤ ‖z‖ := by
    cases r
    · exact norm_fst_le z
    · exact norm_snd_le z
  have him : |(r.coordinate z).im| ≤ ‖z‖ := (Complex.abs_im_le_norm _).trans hcoord
  exact (hbound _ hre).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right him 1) _) hC)

/-- In addition to the entire continuation, the initial and matrix growth
bounds imply polynomial growth on each bounded real strip. -/
theorem exists_entire_with_growth_of_reflection_germs [NormedSpace ℂ E] [CompleteSpace E]
    (convexify : TubeConvexification E) (scalarConvexify : TubeConvexification ℂ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hconv : Convex ℝ U)
    {f : ℂ × ℂ → E} (hf : AnalyticOnNhd ℂ f (tube U))
    (hGrowth : TubePolynomialGrowth f U)
    {B : ℝ} (hB : 0 ≤ B) (hlarge : ∀ p : ℝ × ℝ, B < p.1 → B < p.2 → p ∈ U)
    {M : Reflection → ℂ → (E →L[ℂ] E)}
    (hM : ∀ r, AnalyticOnNhd ℂ (M r) {u | u.re < 3 / 4})
    (hMGrowth : ∀ r, TubePolynomialGrowth (fun w => M r (r.coordinate w)) r.allowed)
    (z : Reflection → ℂ × ℂ)
    (hz : ∀ r, z r ∈ tube U ∧ r.onTube (z r) ∈ tube U ∧ (r.coordinate (z r)).re < 3 / 4)
    (hFE : ∀ r, f =ᶠ[𝓝 (z r)] fun w => M r (r.coordinate w) (f (r.onTube w))) :
    ∃ H, AnalyticOnNhd ℂ H univ ∧ EqOn H f (tube U) ∧ TubePolynomialGrowth H univ := by
  obtain ⟨H, hH, hext⟩ := exists_entire_of_reflection_germs convexify hU hconv hf hB hlarge
    hM z hz hFE
  have hglobal (r : Reflection) : EqOn H (fun w => M r (r.coordinate w) (H (r.onTube w)))
      (tube (r.reflectedBase univ)) := by
    have hnear : H =ᶠ[𝓝 (z r)] f := hext.eventuallyEq_of_mem ((tube_open hU).mem_nhds (hz r).1)
    have hreflect : f =ᶠ[𝓝 (r.onTube (z r))] H :=
      hext.symm.eventuallyEq_of_mem ((tube_open hU).mem_nhds (hz r).2.1)
    have hreflect' : (fun w => M r (r.coordinate w) (f (r.onTube w))) =ᶠ[𝓝 (z r)]
        (fun w => M r (r.coordinate w) (H (r.onTube w))) := by
      filter_upwards [hreflect.comp_tendsto (r.analyticAt_onTube (z r)).continuousAt] with w hw
      change f (r.onTube w) = H (r.onTube w) at hw
      rw [hw]
    refine (hH.mono (subset_univ _)).eqOn_of_preconnected_of_eventuallyEq
      (r.analyticOnNhd_matrixAction (hM r) (hH.mono (subset_univ _)))
      (tube_convex (r.reflectedBase_convex convex_univ)).isPreconnected ?_
      (hnear.trans ((hFE r).trans hreflect'))
    exact (r.mem_tube_reflectedBase _ _).mpr ⟨by simp [tube], (hz r).2.2⟩
  have step (r : Reflection) {V : Set (ℝ × ℝ)} (hUV : U ⊆ V) (hV : IsOpen V)
      (hVc : Convex ℝ V) (hG : TubePolynomialGrowth H V) :
      TubePolynomialGrowth H (enlarge r V) := by
    have hV' : IsOpen (r.reflectedBase V) := r.reflectedBase_open hV
    have hSeed : centeredReal (z r) ∈ V ∩ r.reflectedBase V := by
      exact ⟨hUV (hz r).1, (r.mem_tube_reflectedBase _ _).mpr ⟨hUV (hz r).2.1, (hz r).2.2⟩⟩
    have hConn : IsConnected (V ∪ r.reflectedBase V) :=
      IsConnected.union ⟨_, hSeed⟩ (hVc.isConnected ⟨_, hSeed.1⟩)
        ((r.reflectedBase_convex hVc).isConnected ⟨_, hSeed.2⟩)
    have hEq : EqOn (fun w => M r (r.coordinate w) (H (r.onTube w))) H
        (tube (r.reflectedBase V)) := by
      apply (hglobal r).symm.mono
      intro w hw
      exact (r.mem_tube_reflectedBase _ _).mpr ⟨by simp [tube],
        ((r.mem_tube_reflectedBase V w).mp hw).2⟩
    exact (hG.union hV hV' ((r.polynomialGrowth_matrixAction hG (hMGrowth r)).congr hEq)).convexification
      scalarConvexify (hV.union hV') hConn (hH.mono (subset_univ _)) (fun _ _ => rfl)
  have openStep (r : Reflection) {V : Set (ℝ × ℝ)} (hV : IsOpen V) : IsOpen (enlarge r V) :=
    (hV.union (r.reflectedBase_open hV)).convexHull
  have h₁ := step .a (Subset.rfl : U ⊆ U) hU hconv (hGrowth.congr hext.symm)
  have h₂ := step .b (subset_enlarge .a U) (openStep .a hU) (convex_convexHull ℝ _) h₁
  have h₃ := step .a ((subset_enlarge .a U).trans (subset_enlarge .b _))
    (openStep .b (openStep .a hU)) (convex_convexHull ℝ _) h₂
  have h₄ := step .b ((subset_enlarge .a U).trans ((subset_enlarge .b _).trans (subset_enlarge .a _)))
    (openStep .a (openStep .b (openStep .a hU))) (convex_convexHull ℝ _) h₃
  exact ⟨H, hH, hext, enlarge_four_eq_univ hB hlarge ▸ h₄⟩

/-- Start the four-step continuation from a connected union of initial
tubes, such as the union of the three convergence regions in Lemma 2.1. -/
theorem exists_entire_with_growth_of_initial_tubes [NormedSpace ℂ E] [CompleteSpace E]
    (convexify : TubeConvexification E) (scalarConvexify : TubeConvexification ℂ)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUc : IsConnected U)
    {f : ℂ × ℂ → E} (hf : AnalyticOnNhd ℂ f (tube U))
    (hGrowth : TubePolynomialGrowth f U)
    {B : ℝ} (hB : 0 ≤ B) (hlarge : ∀ p : ℝ × ℝ, B < p.1 → B < p.2 → p ∈ U)
    {M : Reflection → ℂ → (E →L[ℂ] E)}
    (hM : ∀ r, AnalyticOnNhd ℂ (M r) {u | u.re < 3 / 4})
    (hMGrowth : ∀ r, TubePolynomialGrowth (fun w => M r (r.coordinate w)) r.allowed)
    (z : Reflection → ℂ × ℂ)
    (hz : ∀ r, z r ∈ tube U ∧ r.onTube (z r) ∈ tube U ∧ (r.coordinate (z r)).re < 3 / 4)
    (hFE : ∀ r, f =ᶠ[𝓝 (z r)] fun w => M r (r.coordinate w) (f (r.onTube w))) :
    ∃ H, AnalyticOnNhd ℂ H univ ∧ EqOn H f (tube U) ∧ TubePolynomialGrowth H univ := by
  obtain ⟨g, hg, hgf⟩ := convexify hU hUc hf
  have hV : tube U ⊆ tube (convexHull ℝ U) := preimage_mono (subset_convexHull ℝ _)
  have hFE' (r : Reflection) : g =ᶠ[𝓝 (z r)]
      fun w => M r (r.coordinate w) (g (r.onTube w)) := by
    have hNear := hgf.eventuallyEq_of_mem ((tube_open hU).mem_nhds (hz r).1)
    have hReflected := hgf.symm.eventuallyEq_of_mem ((tube_open hU).mem_nhds (hz r).2.1)
    refine hNear.trans ((hFE r).trans ?_)
    filter_upwards [hReflected.comp_tendsto (r.analyticAt_onTube (z r)).continuousAt] with w hw
    change f (r.onTube w) = g (r.onTube w) at hw
    rw [hw]
  obtain ⟨H, hH, hHg, hbound⟩ := exists_entire_with_growth_of_reflection_germs
    convexify scalarConvexify hU.convexHull (convex_convexHull ℝ _) hg
    (hGrowth.convexification scalarConvexify hU hUc hg hgf) hB
    (fun p h₁ h₂ => subset_convexHull ℝ U (hlarge p h₁ h₂)) hM hMGrowth z
    (fun r => ⟨hV (hz r).1, hV (hz r).2.1, (hz r).2.2⟩) hFE'
  exact ⟨H, hH, (hHg.mono hV).trans hgf, hbound⟩

end

end AbcLFunctions.Continuation
