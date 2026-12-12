import BochnerBridge

/-! The three initial tubes and their two reflection germs in Lemma 2.1. -/

namespace AbcLFunctions.Continuation

open Set Filter
open scoped Topology

noncomputable section

/-- The common right tube where the two initial series can be compared. -/
def characterRightBase : Set (ℝ × ℝ) :=
  Ioi (17 - 1 / 2) ×ˢ Ioi (17 - 1 / 2)

/-- The column tube with `|Re s| < A` and `W < Re w`. -/
def characterEllipticBase (A W : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-A - 1 / 2) (A - 1 / 2) ×ˢ Ioi (W - 1 / 2)

/-- The row tube with `S < Re s` and `|Re w| < A`. -/
def characterDirichletBase (A S : ℝ) : Set (ℝ × ℝ) :=
  Ioi (S - 1 / 2) ×ˢ Ioo (-A - 1 / 2) (A - 1 / 2)

/-- The initial base in the coordinates centered at `(1/2, 1/2)`. -/
def characterInitialBase (A W S : ℝ) : Set (ℝ × ℝ) :=
  (characterRightBase ∪ characterEllipticBase A W) ∪ characterDirichletBase A S

@[simp] theorem mem_tube_characterRightBase (z : ℂ × ℂ) :
    z ∈ tube characterRightBase ↔ 17 < z.1.re ∧ 17 < z.2.re := by
  change (17 - 1 / 2 < z.1.re - 1 / 2 ∧ 17 - 1 / 2 < z.2.re - 1 / 2) ↔ _
  simp only [sub_lt_sub_iff_right]

@[simp] theorem mem_tube_characterEllipticBase (A W : ℝ) (z : ℂ × ℂ) :
    z ∈ tube (characterEllipticBase A W) ↔ |z.1.re| < A ∧ W < z.2.re := by
  change ((-A - 1 / 2 < z.1.re - 1 / 2 ∧ z.1.re - 1 / 2 < A - 1 / 2) ∧
    W - 1 / 2 < z.2.re - 1 / 2) ↔ _
  simp only [sub_lt_sub_iff_right, abs_lt]

@[simp] theorem mem_tube_characterDirichletBase (A S : ℝ) (z : ℂ × ℂ) :
    z ∈ tube (characterDirichletBase A S) ↔ S < z.1.re ∧ |z.2.re| < A := by
  change (S - 1 / 2 < z.1.re - 1 / 2 ∧
    (-A - 1 / 2 < z.2.re - 1 / 2 ∧ z.2.re - 1 / 2 < A - 1 / 2)) ↔ _
  simp only [sub_lt_sub_iff_right, abs_lt]

theorem characterRightBase_open : IsOpen characterRightBase := isOpen_Ioi.prod isOpen_Ioi

theorem characterEllipticBase_open (A W : ℝ) : IsOpen (characterEllipticBase A W) :=
  isOpen_Ioo.prod isOpen_Ioi

theorem characterDirichletBase_open (A S : ℝ) : IsOpen (characterDirichletBase A S) :=
  isOpen_Ioi.prod isOpen_Ioo

theorem characterInitialBase_open (A W S : ℝ) : IsOpen (characterInitialBase A W S) :=
  (characterRightBase_open.union (characterEllipticBase_open A W)).union
    (characterDirichletBase_open A S)

theorem characterInitialBase_connected {A W S : ℝ} (hA : 20 < A) (hW : A ≤ W) (hS : A ≤ S) :
    IsConnected (characterInitialBase A W S) := by
  have hp : (18 - 1 / 2, W + 1 - 1 / 2) ∈ characterRightBase ∩ characterEllipticBase A W := by
    change ((17 - 1 / 2 : ℝ) < 18 - 1 / 2 ∧ 17 - 1 / 2 < W + 1 - 1 / 2) ∧
      ((-A - 1 / 2 < 18 - 1 / 2 ∧ 18 - 1 / 2 < A - 1 / 2) ∧ W - 1 / 2 < W + 1 - 1 / 2)
    exact ⟨⟨by norm_num, by linarith⟩, ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
  have hq : (S + 1 - 1 / 2, 18 - 1 / 2) ∈ characterRightBase ∩ characterDirichletBase A S := by
    change (17 - 1 / 2 < S + 1 - 1 / 2 ∧ (17 - 1 / 2 : ℝ) < 18 - 1 / 2) ∧
      (S - 1 / 2 < S + 1 - 1 / 2 ∧ (-A - 1 / 2 < 18 - 1 / 2 ∧ 18 - 1 / 2 < A - 1 / 2))
    exact ⟨⟨by linarith, by norm_num⟩, ⟨by linarith, ⟨by linarith, by linarith⟩⟩⟩
  have hRight : Convex ℝ characterRightBase := (convex_Ioi _).prod (convex_Ioi _)
  have hElliptic : Convex ℝ (characterEllipticBase A W) := (convex_Ioo _ _).prod (convex_Ioi _)
  have hDirichlet : Convex ℝ (characterDirichletBase A S) := (convex_Ioi _).prod (convex_Ioo _ _)
  exact IsConnected.union ⟨_, Or.inl hq.1, hq.2⟩
    (IsConnected.union ⟨_, hp⟩ (hRight.isConnected ⟨_, hp.1⟩) (hElliptic.isConnected ⟨_, hp.2⟩))
    (hDirichlet.isConnected ⟨_, hq.2⟩)

theorem characterEllipticBase_disjoint_dirichletBase {A W S : ℝ} (hS : A ≤ S) :
    Disjoint (tube (characterEllipticBase A W)) (tube (characterDirichletBase A S)) := by
  rw [disjoint_left]
  intro z hzA hzB
  have ha := (abs_lt.mp ((mem_tube_characterEllipticBase A W z).mp hzA).1).2
  have hb := ((mem_tube_characterDirichletBase A S z).mp hzB).1
  linarith

/-- A real point in each reflection overlap, with the reflected coordinate
equal to `2/3`. The far-right coordinate stays beyond the indicated threshold. -/
def characterReflectionAnchor (W S : ℝ) : Reflection → ℂ × ℂ
  | .a => (1 / 3, ((W + 1 : ℝ) : ℂ))
  | .b => (((S + 1 : ℝ) : ℂ), 1 / 3)

def characterReflectionBase (A W S : ℝ) : Reflection → Set (ℝ × ℝ)
  | .a => characterEllipticBase A W
  | .b => characterDirichletBase A S

theorem characterReflectionAnchor_mem {A W S : ℝ} (hA : 20 < A) (r : Reflection) :
    let z := characterReflectionAnchor W S r
    z ∈ tube (characterReflectionBase A W S r) ∧
      r.onTube z ∈ tube (characterReflectionBase A W S r) ∧ (r.coordinate z).re < 3 / 4 := by
  cases r <;> norm_num [characterReflectionAnchor, characterReflectionBase, Reflection.coordinate,
    Reflection.onTube, LocalFactors.reflectA, LocalFactors.reflectB, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im]
  all_goals exact ⟨by linarith, by linarith, by linarith⟩

theorem characterReflectionBase_subset_initial (A W S : ℝ) (r : Reflection) :
    characterReflectionBase A W S r ⊆ characterInitialBase A W S := by
  cases r
  · exact subset_union_right.trans subset_union_left
  · exact subset_union_right

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Glue the row and column tubes to the common right tube. The growth on
arbitrary compact subsets follows from the open-cover form of the tube bound. -/
theorem exists_character_initial_gluing {A W S : ℝ} (hS : A ≤ S)
    {right elliptic dirichlet : ℂ × ℂ → E}
    (hRight : AnalyticOnNhd ℂ right (tube characterRightBase))
    (hElliptic : AnalyticOnNhd ℂ elliptic (tube (characterEllipticBase A W)))
    (hDirichlet : AnalyticOnNhd ℂ dirichlet (tube (characterDirichletBase A S)))
    (hRightGrowth : TubePolynomialGrowth right characterRightBase)
    (hEllipticGrowth : TubePolynomialGrowth elliptic (characterEllipticBase A W))
    (hDirichletGrowth : TubePolynomialGrowth dirichlet (characterDirichletBase A S))
    (hRightElliptic : EqOn right elliptic (tube characterRightBase ∩ tube (characterEllipticBase A W)))
    (hRightDirichlet : EqOn right dirichlet (tube characterRightBase ∩ tube (characterDirichletBase A S))) :
    ∃ f, AnalyticOnNhd ℂ f (tube (characterInitialBase A W S)) ∧
      EqOn f right (tube characterRightBase) ∧ EqOn f elliptic (tube (characterEllipticBase A W)) ∧
      EqOn f dirichlet (tube (characterDirichletBase A S)) ∧ TubePolynomialGrowth f (characterInitialBase A W S) := by
  have hOpenR := characterRightBase_open
  have hOpenA := characterEllipticBase_open A W
  have hOpenB := characterDirichletBase_open A S
  obtain ⟨g, hg, hgR, hgA⟩ := analytic_glue (tube_open hOpenR) (tube_open hOpenA)
    hRight hElliptic hRightElliptic
  have hgB : EqOn g dirichlet ((tube characterRightBase ∪ tube (characterEllipticBase A W)) ∩
      tube (characterDirichletBase A S)) := by
    rintro z ⟨hzR | hzA, hzB⟩
    · exact (hgR hzR).trans (hRightDirichlet ⟨hzR, hzB⟩)
    · exact False.elim (disjoint_left.mp (characterEllipticBase_disjoint_dirichletBase hS) hzA hzB)
  obtain ⟨f, hf, hfg, hfB⟩ := analytic_glue ((tube_open hOpenR).union (tube_open hOpenA))
    (tube_open hOpenB) hg hDirichlet hgB
  have hfR := (hfg.mono subset_union_left).trans hgR
  have hfA := (hfg.mono subset_union_right).trans hgA
  refine ⟨f, hf, hfR, hfA, hfB, ?_⟩
  exact ((hRightGrowth.congr hfR.symm).union hOpenR hOpenA (hEllipticGrowth.congr hfA.symm)).union
    (hOpenR.union hOpenA) hOpenB (hDirichletGrowth.congr hfB.symm)

/-- Start Bochner convexification and the four reflection steps from the three
initial series domains. Each germ is supplied on its own row or column tube. -/
theorem bochner_character_initial_tubes [CompleteSpace E] {A W S : ℝ}
    (hA : 20 < A) (hW : A ≤ W) (hS : A ≤ S)
    {right elliptic dirichlet : ℂ × ℂ → E}
    (hRight : AnalyticOnNhd ℂ right (tube characterRightBase))
    (hElliptic : AnalyticOnNhd ℂ elliptic (tube (characterEllipticBase A W)))
    (hDirichlet : AnalyticOnNhd ℂ dirichlet (tube (characterDirichletBase A S)))
    (hRightGrowth : TubePolynomialGrowth right characterRightBase)
    (hEllipticGrowth : TubePolynomialGrowth elliptic (characterEllipticBase A W))
    (hDirichletGrowth : TubePolynomialGrowth dirichlet (characterDirichletBase A S))
    (hRightElliptic : EqOn right elliptic (tube characterRightBase ∩ tube (characterEllipticBase A W)))
    (hRightDirichlet : EqOn right dirichlet (tube characterRightBase ∩ tube (characterDirichletBase A S)))
    {M : Reflection → ℂ → (E →L[ℂ] E)}
    (hM : ∀ r, AnalyticOnNhd ℂ (M r) {u | u.re < 3 / 4})
    (hMGrowth : ∀ r, TubePolynomialGrowth (fun z => M r (r.coordinate z)) r.allowed)
    (hFEa : elliptic =ᶠ[𝓝 (characterReflectionAnchor W S .a)] fun z =>
      M .a z.1 (elliptic (Reflection.a.onTube z)))
    (hFEb : dirichlet =ᶠ[𝓝 (characterReflectionAnchor W S .b)] fun z =>
      M .b z.2 (dirichlet (Reflection.b.onTube z))) :
    ∃ H, AnalyticOnNhd ℂ H univ ∧ EqOn H right (tube characterRightBase) ∧
      EqOn H elliptic (tube (characterEllipticBase A W)) ∧ EqOn H dirichlet (tube (characterDirichletBase A S)) ∧
      TubePolynomialGrowth H univ := by
  obtain ⟨f, hf, hfR, hfA, hfB, hfGrowth⟩ := exists_character_initial_gluing hS hRight hElliptic hDirichlet
    hRightGrowth hEllipticGrowth hDirichletGrowth hRightElliptic hRightDirichlet
  let U := characterInitialBase A W S
  let z := characterReflectionAnchor W S
  have hband (r : Reflection) : tube (characterReflectionBase A W S r) ⊆ tube U :=
    preimage_mono (characterReflectionBase_subset_initial A W S r)
  have hz (r : Reflection) : z r ∈ tube U ∧ r.onTube (z r) ∈ tube U ∧ (r.coordinate (z r)).re < 3 / 4 := by
    obtain ⟨h₁,h₂,h₃⟩ := characterReflectionAnchor_mem (W := W) (S := S) hA r
    exact ⟨hband r h₁, hband r h₂, h₃⟩
  have transport (r : Reflection) {g : ℂ × ℂ → E}
      (hg : EqOn f g (tube (characterReflectionBase A W S r)))
      (hG : g =ᶠ[𝓝 (z r)] fun w => M r (r.coordinate w) (g (r.onTube w))) :
      f =ᶠ[𝓝 (z r)] fun w => M r (r.coordinate w) (f (r.onTube w)) := by
    have hOpen : IsOpen (characterReflectionBase A W S r) := by
      cases r
      exacts [characterEllipticBase_open A W, characterDirichletBase_open A S]
    obtain ⟨h₁,h₂,_⟩ := characterReflectionAnchor_mem (W := W) (S := S) hA r
    have hnear := hg.eventuallyEq_of_mem ((tube_open hOpen).mem_nhds h₁)
    have hnear' := hg.symm.eventuallyEq_of_mem ((tube_open hOpen).mem_nhds h₂)
    refine hnear.trans (hG.trans ?_)
    filter_upwards [hnear'.comp_tendsto (r.analyticAt_onTube (z r)).continuousAt] with w hw
    exact congrArg (M r (r.coordinate w)) hw
  have hFE (r : Reflection) : f =ᶠ[𝓝 (z r)] fun w => M r (r.coordinate w) (f (r.onTube w)) := by
    cases r
    exacts [transport .a hfA hFEa, transport .b hfB hFEb]
  have hlarge (p : ℝ × ℝ) (hp : 17 < p.1) (hq : 17 < p.2) : p ∈ U := by
    have h : p ∈ characterRightBase := by
      change (17 - 1 / 2 < p.1 ∧ 17 - 1 / 2 < p.2)
      exact ⟨by linarith, by linarith⟩
    exact Or.inl (Or.inl h)
  obtain ⟨H, hH, heq, hGrowth⟩ := bochner_exists_entire_with_growth_of_initial_tubes
    (characterInitialBase_open A W S) (characterInitialBase_connected hA hW hS) hf hfGrowth
    (by norm_num : (0 : ℝ) ≤ 17) hlarge hM hMGrowth z hz hFE
  exact ⟨H, hH, (heq.mono (preimage_mono (subset_union_left.trans subset_union_left))).trans hfR,
    (heq.mono (hband .a)).trans hfA, (heq.mono (hband .b)).trans hfB, hGrowth⟩

end
end AbcLFunctions.Continuation
