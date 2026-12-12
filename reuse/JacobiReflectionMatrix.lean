import SquareClassGroup
import PrimitiveJacobiTwist
import AbcLFunctions.DirichletReflectionGrowth
import AbcLFunctions.DirichletRowGrowth

/-! The (w)-reflection matrix for the actual characters and summands of the
Jacobi expansion, on the overlap where the series converges. -/

namespace AbcLFunctions.DirichletSide

noncomputable section

variable {m : ℕ} [NeZero m]

local instance : Fintype (UnitSquareClass m) := Fintype.ofFinite _

local instance : DecidableEq (UnitSquareClass m) := Classical.decEq _

local instance (ψ : DirichletCharacter ℂ m) (n : ℕ) :
    NeZero (ψ.conductor * squarefreePart n) :=
  ⟨Nat.mul_ne_zero ψ.conductor_ne_zero (squarefree_squarefreePart n).ne_zero⟩

/-- The (w)-summand using the character for the actual finite square-class
group at modulus `m`. -/
def jacobiSectorTerm (α β c : ℕ → ℂ) (S : Finset ℕ) (s w : ℂ)
    (ψ : ProjectionChar (UnitSquareClass m)) (i : {n : ℕ // n.Coprime m}) : ℂ :=
  let ψ₀ := squareClassDirichletCharacter ψ
  wSectorTerm α β ψ₀ (primitiveJacobiTwist ψ₀ i.val) S (c i.val) i.val s w

omit [NeZero m] in
private theorem nonzero_of_coprime_four_dvd (h4m : 4 ∣ m) (i : {n : ℕ // n.Coprime m}) :
    i.val ≠ 0 := by
  intro hz
  have hc := i.property
  rw [hz, Nat.coprime_zero_left] at hc
  have hd : 4 ∣ 1 := hc ▸ h4m
  omega

/-- The series of genuine primitive rows converges on the right-side tube of
Lemma 2.1, off the possible pole at `w = 1`. -/
theorem jacobiSectorTerm_summable (α β c : ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (h4m : 4 ∣ m) (hc : ∀ n, ‖c n‖ ≤ 1)
    (hα : ∀ n : ℕ, n.Coprime m → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n : ℕ, n.Coprime m → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    (ψ ξ : ProjectionChar (UnitSquareClass m)) (s w : ℂ) {A : ℝ}
    (hw : |w.re| ≤ A) (hw₁ : w ≠ 1) (hs : 6 * A + 20 ≤ s.re) :
    Summable (fun i : {n : ℕ // n.Coprime m} =>
      ξ (Additive.ofMul (natUnitSquareClass i.val i.property)) * jacobiSectorTerm α β c S s w ψ i) := by
  classical
  let ψ₀ := squareClassDirichletCharacter ψ
  let q : ℕ → ℕ := fun n => ψ₀.conductor * squarefreePart n
  have hq : ∀ n, NeZero (q n) := fun n => inferInstanceAs (NeZero (ψ₀.conductor * squarefreePart n))
  let χ : ∀ n, DirichletCharacter ℂ (q n) := primitiveJacobiTwist ψ₀
  let c' : ℕ → ℂ := fun n => if n.Coprime m then c n else 0
  have hc' (n : ℕ) : ‖c' n‖ ≤ 1 := by
    dsimp only [c']
    split_ifs
    · exact hc n
    · simp
  have hcop (n : ℕ) (hn : c' n ≠ 0) : n.Coprime m := by
    by_contra h
    exact hn (by simp [c', h])
  have hm : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4m)
  have hlevel (n : ℕ) (hn : n ≠ 0) : (q n : ℝ) ≤ (ψ₀.conductor : ℝ) * (n : ℝ) := by
    have h := Nat.mul_le_mul_left ψ₀.conductor
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (squarefreePart_dvd n hn))
    exact_mod_cast h
  obtain ⟨F, hF, hrow⟩ := regularizedWRow_normalConvergence_compactStrip_of_support α β ψ₀
    q hq χ S hS c' hc' (fun n hn hcn => primitiveJacobiTwist_isPrimitive ψ₀ hm hn (hcop n hcn))
    (fun n _ _ => primitiveJacobiTwist_quadratic ψ₀ (squareClassDirichletCharacter_isQuadratic ψ) n)
    (fun n hcn => hα n (hcop n hcn)) (fun n hcn => hβ n (hcop n hcn))
    (by positivity) ((abs_nonneg _).trans hw) (norm_nonneg w) hlevel
  have hF' : Summable fun i : {n : ℕ // n.Coprime m} => F i.val :=
    hF.comp_injective Subtype.val_injective
  have hreg : Summable (fun i : {n : ℕ // n.Coprime m} =>
      ξ (Additive.ofMul (natUnitSquareClass i.val i.property)) *
        @regularizedWRow m (q i.val) (hq i.val) α β ψ₀ (χ i.val) S (c' i.val) i.val s w) := by
    apply hF'.of_norm_bounded
    intro i
    have hξ : ‖ξ (Additive.ofMul (natUnitSquareClass i.val i.property))‖ = 1 :=
      AddChar.norm_apply (α := ℂ) (G := Additive (UnitSquareClass m)) ξ
        (Additive.ofMul (natUnitSquareClass i.val i.property))
    rw [norm_mul, hξ, one_mul]
    exact hrow i.val s w hs le_rfl hw
  apply (hreg.mul_left (w - 1)⁻¹).congr
  intro i
  let _ := hq i.val
  rw [regularizedWRow_eq α β ψ₀ (χ i.val) S (c' i.val) (nonzero_of_coprime_four_dvd h4m i) s hw₁,
    mul_left_comm (w - 1)⁻¹, ← mul_assoc (w - 1)⁻¹,
    inv_mul_cancel₀ (sub_ne_zero.mpr hw₁), one_mul]
  simp only [jacobiSectorTerm, c', ite_eq_left i.property]
  rfl

/-- A fixed square-class representative defines a single function of `w`
for each entry of the Dirichlet reflection matrix. -/
def jacobiReflectionEntry (S : Finset ℕ)
    (ψ : ProjectionChar (UnitSquareClass m)) (C : UnitSquareClass m) (w : ℂ) : ℂ :=
  open Classical in
  if h : ∃ i : {n : ℕ // n.Coprime m}, natUnitSquareClass i.val i.property = C then
    let χ := squareClassDirichletCharacter ψ
    reflectionMultiplier (primitiveJacobiTwist χ h.choose.val) S χ.conductor w
  else 0

theorem jacobiReflectionEntry_analytic (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (ψ : ProjectionChar (UnitSquareClass m)) (C : UnitSquareClass m) :
    AnalyticOnNhd ℂ (jacobiReflectionEntry S ψ C) {w | w.re < 1} := by
  classical
  by_cases h : ∃ i : {n : ℕ // n.Coprime m}, natUnitSquareClass i.val i.property = C
  · let χ := squareClassDirichletCharacter ψ
    have he : jacobiReflectionEntry S ψ C =
        reflectionMultiplier (primitiveJacobiTwist χ h.choose.val) S χ.conductor := by
      funext w
      exact dite_eq_left h
    rw [he]
    exact reflectionMultiplier_analyticOnNhd _ S hS
      (squareClassDirichletCharacter ψ).conductor_ne_zero
  · have he : jacobiReflectionEntry S ψ C = fun _ => 0 := by
      funext w
      exact dite_eq_right h
    rw [he]
    exact analyticOnNhd_const

theorem jacobiReflectionEntry_strip_bound (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (ψ : ProjectionChar (UnitSquareClass m)) (C : UnitSquareClass m)
    {a b : ℝ} (hb : b < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ k : ℕ, ∀ w : ℂ, w.re ∈ Set.Icc a b →
      ‖jacobiReflectionEntry S ψ C w‖ ≤ B * (1 + |w.im|) ^ k := by
  classical
  by_cases h : ∃ i : {n : ℕ // n.Coprime m}, natUnitSquareClass i.val i.property = C
  · let χ := squareClassDirichletCharacter ψ
    have he : jacobiReflectionEntry S ψ C =
        reflectionMultiplier (primitiveJacobiTwist χ h.choose.val) S χ.conductor := by
      funext w
      exact dite_eq_left h
    rw [he]
    exact reflectionMultiplier_strip_bound _ S hS (Nat.pos_of_ne_zero χ.conductor_ne_zero) hb
  · refine ⟨0, le_rfl, 0, fun w _ => ?_⟩
    rw [jacobiReflectionEntry, dite_eq_right h, norm_zero, zero_mul]

theorem jacobiReflectionEntry_eq (S : Finset ℕ) (hSdvd : ∀ p ∈ S, 4 * p ∣ m) (h4m : 4 ∣ m)
    (ψ : ProjectionChar (UnitSquareClass m)) (i : {n : ℕ // n.Coprime m}) (w : ℂ) :
    let χ := squareClassDirichletCharacter ψ
    jacobiReflectionEntry S ψ (natUnitSquareClass i.val i.property) w =
      reflectionMultiplier (primitiveJacobiTwist χ i.val) S χ.conductor w := by
  classical
  have h : ∃ j : {n : ℕ // n.Coprime m},
      natUnitSquareClass j.val j.property = natUnitSquareClass i.val i.property := ⟨i, rfl⟩
  have hm : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4m)
  simp only [jacobiReflectionEntry, dite_eq_left h]
  obtain ⟨t, ht, hmod⟩ := natUnitSquareClass_eq_exists h.choose.property i.property h.choose_spec
  exact primitiveJacobiTwist_reflectionMultiplier_of_modEq_mul_sq _
    (squareClassDirichletCharacter_isQuadratic ψ) hm h4m h.choose.property i.property
    ht hmod S hSdvd w

private theorem jacobiSectorSum_reflect_fixed (α β c : ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hSdvd : ∀ p ∈ S, 4 * p ∣ m) (h4m : 4 ∣ m)
    (s : ℂ) {w : ℂ} (hw₀ : 0 < w.re) (hw₁ : w.re < 1)
    (hSum : ∀ ψ ξ : ProjectionChar (UnitSquareClass m),
      Summable (fun i : {n : ℕ // n.Coprime m} =>
        ξ (Additive.ofMul (natUnitSquareClass i.val i.property)) *
          jacobiSectorTerm α β c S (s + w - 1 / 2) (1 - w) ψ i)) :
    ∀ ψ ξ,
      characterIndexedSum (fun i : {n : ℕ // n.Coprime m} => natUnitSquareClass i.val i.property)
        (jacobiSectorTerm α β c S s w) ψ ξ =
      wReflectionMatrix (fun η C => jacobiReflectionEntry S η C w)
        (characterIndexedSum
          (fun i : {n : ℕ // n.Coprime m} => natUnitSquareClass i.val i.property)
          (jacobiSectorTerm α β c S (s + w - 1 / 2) (1 - w))) ψ ξ := by
  classical
  let classOf (i : {n : ℕ // n.Coprime m}) := natUnitSquareClass i.val i.property
  have hm : Even m := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans h4m)
  intro ψ ξ
  apply characterIndexedSum_reflect (unitSquareClass_sq m) classOf _ _ _ _ hSum
  intro η i
  change _ = jacobiReflectionEntry S η (natUnitSquareClass i.val i.property) w * _
  rw [jacobiReflectionEntry_eq S hSdvd h4m η i w]
  exact primitiveJacobiTwist_wSectorTerm_reflect _ (squareClassDirichletCharacter_isQuadratic η)
    hm (nonzero_of_coprime_four_dvd h4m i) i.property α β S hS (c i.val) s hw₀ hw₁

/-- The pointwise character functional equations recombine into the finite
matrix for concrete unit square classes. -/
theorem jacobiSectorSum_reflect (α β c : ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hSdvd : ∀ p ∈ S, 4 * p ∣ m) (h4m : 4 ∣ m)
    (s : ℂ) {w : ℂ} (hw₀ : 0 < w.re) (hw₁ : w.re < 1)
    (hSum : ∀ ψ ξ : ProjectionChar (UnitSquareClass m),
      Summable (fun i : {n : ℕ // n.Coprime m} =>
        ξ (Additive.ofMul (natUnitSquareClass i.val i.property)) *
          jacobiSectorTerm α β c S (s + w - 1 / 2) (1 - w) ψ i)) :
    ∃ A : ProjectionChar (UnitSquareClass m) → UnitSquareClass m → ℂ,
      (∀ ψ (i : {n : ℕ // n.Coprime m}),
        let χ := squareClassDirichletCharacter ψ
        A ψ (natUnitSquareClass i.val i.property) =
          reflectionMultiplier (primitiveJacobiTwist χ i.val) S χ.conductor w) ∧
      ∀ ψ ξ,
        characterIndexedSum (fun i : {n : ℕ // n.Coprime m} => natUnitSquareClass i.val i.property)
          (jacobiSectorTerm α β c S s w) ψ ξ =
        wReflectionMatrix A
          (characterIndexedSum
            (fun i : {n : ℕ // n.Coprime m} => natUnitSquareClass i.val i.property)
            (jacobiSectorTerm α β c S (s + w - 1 / 2) (1 - w))) ψ ξ :=
  ⟨fun ψ C => jacobiReflectionEntry S ψ C w,
    fun ψ i => jacobiReflectionEntry_eq S hSdvd h4m ψ i w,
    jacobiSectorSum_reflect_fixed α β c S hS hSdvd h4m s hw₀ hw₁ hSum⟩

/-- The actual primitive row series satisfies its matrix reflection
on a right-side overlap of the two domains. -/
theorem jacobiSectorSum_reflect_right (α β c : ℕ → ℂ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (hSdvd : ∀ p ∈ S, 4 * p ∣ m) (h4m : 4 ∣ m)
    (hc : ∀ n, ‖c n‖ ≤ 1)
    (hα : ∀ n : ℕ, n.Coprime m → ∀ p ∈ n.primeFactors, ‖α p‖ ≤ 1)
    (hβ : ∀ n : ℕ, n.Coprime m → ∀ p ∈ n.primeFactors, ‖β p‖ ≤ 1)
    (s : ℂ) {w : ℂ} (hw₀ : 0 < w.re) (hw₁ : w.re < 1)
    (hs : 27 ≤ s.re) (ψ ξ : ProjectionChar (UnitSquareClass m)) :
    characterIndexedSum (fun i : {n : ℕ // n.Coprime m} => natUnitSquareClass i.val i.property)
      (jacobiSectorTerm α β c S s w) ψ ξ =
    wReflectionMatrix (fun η C => jacobiReflectionEntry S η C w)
      (characterIndexedSum
        (fun i : {n : ℕ // n.Coprime m} => natUnitSquareClass i.val i.property)
        (jacobiSectorTerm α β c S (s + w - 1 / 2) (1 - w))) ψ ξ := by
  apply jacobiSectorSum_reflect_fixed α β c S hS hSdvd h4m s hw₀ hw₁ _ ψ ξ
  intro η η'
  apply jacobiSectorTerm_summable α β c S hS h4m hc hα hβ η η' _ _ (A := 1)
  · simp only [Complex.sub_re, Complex.one_re]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    have he := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re] at he
    linarith
  · simp only [Complex.sub_re, Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    linarith

end

end AbcLFunctions.DirichletSide

#print axioms AbcLFunctions.DirichletSide.jacobiSectorSum_reflect
#print axioms AbcLFunctions.DirichletSide.jacobiReflectionEntry_analytic
#print axioms AbcLFunctions.DirichletSide.jacobiReflectionEntry_strip_bound
#print axioms AbcLFunctions.DirichletSide.jacobiSectorTerm_summable
#print axioms AbcLFunctions.DirichletSide.jacobiSectorSum_reflect_right
