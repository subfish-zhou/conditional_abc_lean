import AbcLFunctions.FreyConductor
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Data.Set.Card

namespace AbcLFunctions

open WeierstrassCurve

private theorem primePow_dvd_int_iff {p n : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    (p : ℤ) ^ n ∣ x ↔ n ≤ x.natAbs.factorization p := by
  rw [← Int.natCast_pow, Int.natCast_dvd]
  exact hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hx)

private theorem squarefree_dvd_valuation {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) (hpd : (p : ℤ) ∣ d) : d.natAbs.factorization p = 1 := by
  apply le_antisymm
  · exact (Nat.squarefree_iff_factorization_le_one (Int.natAbs_ne_zero.mpr hd)).mp hs p
  · apply (primePow_dvd_int_iff hp hd).mp
    simpa using hpd

/-- The discriminant of the monic cubic in the completed-square equation. -/
theorem freyTwistIntegralModel_cubic_discr (t : AbcTriple) (d : ℤ) :
    (Cubic.mk 1 (freyTwistIntegralModel t d).a₂ (freyTwistIntegralModel t d).a₄
      (freyTwistIntegralModel t d).a₆).discr =
      d ^ 6 * ((t.a : ℤ) * t.b * t.c) ^ 2 := by
  simp only [freyTwistIntegralModel, Cubic.discr, ← t.add_eq, Nat.cast_add]
  ring

/-- The integral twist at an odd prime dividing the squarefree twist parameter and coprime
to `abc` satisfies the coefficient divisibilities and discriminant test for type `I₀*`. -/
theorem freyTwist_IStar_zero_tests (t : AbcTriple) {d : ℤ} (hd : d ≠ 0)
    (hs : Squarefree d.natAbs) {p : ℕ} (hp : p.Prime) (hpd : (p : ℤ) ∣ d)
    (hgood : ¬p ∣ t.a * t.b * t.c) :
    let W := freyTwistIntegralModel t d
    (p : ℤ) ∣ W.a₁ ∧ (p : ℤ) ∣ W.a₂ ∧ (p : ℤ) ^ 2 ∣ W.a₃ ∧
      (p : ℤ) ^ 2 ∣ W.a₄ ∧ (p : ℤ) ^ 3 ∣ W.a₆ ∧
      ¬(p : ℤ) ^ 7 ∣ (Cubic.mk 1 W.a₂ W.a₄ W.a₆).discr := by
  dsimp only
  refine ⟨dvd_zero _, dvd_mul_of_dvd_left hpd _, dvd_zero _, ?_, dvd_zero _, ?_⟩
  · exact dvd_neg.mpr (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hpd 2) _)
  · rw [freyTwistIntegralModel_cubic_discr]
    let n := t.a * t.b * t.c
    have hn : n ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero t.a_pos.ne' t.b_pos.ne') t.c_pos.ne'
    have hdn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
    have hpow : ¬p ^ 7 ∣ d.natAbs ^ 6 * n ^ 2 := by
      rw [hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero _ hdn) (pow_ne_zero _ hn)),
        Nat.factorization_mul (pow_ne_zero _ hdn) (pow_ne_zero _ hn), Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        squarefree_dvd_valuation hp hd hs hpd, Nat.factorization_eq_zero_of_not_dvd hgood]
      decide
    change ¬(p : ℤ) ^ 7 ∣ d ^ 6 * ((t.a : ℤ) * t.b * t.c) ^ 2
    rw [← Int.natCast_pow, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow]
    simpa [n, Int.natAbs_mul] using hpow

/-- At a good prime of the underlying Frey curve, the residue cubic of a ramified
squarefree twist has three distinct roots. -/
theorem freyTwist_residue_cubic_root_count (t : AbcTriple) {d q : ℤ} {p : ℕ}
    [Fact p.Prime] (hs : Squarefree d.natAbs) (hq : d = (p : ℤ) * q)
    (hgood : ¬p ∣ t.a * t.b * t.c) :
    {x : ZMod p | x ^ 3 + ((q : ZMod p) * ((t.b : ZMod p) - t.a)) * x ^ 2 -
      ((q : ZMod p) ^ 2 * ((t.a : ZMod p) * t.b)) * x = 0}.ncard = 3 := by
  let a : ZMod p := t.a
  let b : ZMod p := t.b
  let q₀ : ZMod p := q
  have ha : a ≠ 0 := by
    intro h
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ((ZMod.natCast_eq_zero_iff _ _).mp h) _) _)
  have hb : b ≠ 0 := by
    intro h
    exact hgood (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp h) _) _)
  have hc : a + b ≠ 0 := by
    change (t.a : ZMod p) + (t.b : ZMod p) ≠ 0
    rw [← Nat.cast_add, t.add_eq]
    exact fun h => hgood (dvd_mul_of_dvd_right ((ZMod.natCast_eq_zero_iff _ _).mp h) _)
  have hq₀ : q₀ ≠ 0 := by
    intro h
    obtain ⟨r, hr⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mp h
    apply (Nat.squarefree_iff_prime_squarefree.mp hs) p Fact.out
    rw [hq, hr, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
    exact ⟨r.natAbs, by ring⟩
  have h₁ : q₀ * a ≠ 0 := mul_ne_zero hq₀ ha
  have h₂ : -(q₀ * b) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hq₀ hb)
  have h₃ : q₀ * a ≠ -(q₀ * b) := by
    intro h
    apply mul_ne_zero hq₀ hc
    rw [mul_add, h, neg_add_cancel]
  have hroots :
      {x : ZMod p | x ^ 3 + q₀ * (b - a) * x ^ 2 - q₀ ^ 2 * (a * b) * x = 0} =
        {0, q₀ * a, -(q₀ * b)} := by
    ext x
    change (x ^ 3 + q₀ * (b - a) * x ^ 2 - q₀ ^ 2 * (a * b) * x = 0) ↔ _
    rw [show x ^ 3 + q₀ * (b - a) * x ^ 2 - q₀ ^ 2 * (a * b) * x =
        x * (x - q₀ * a) * (x + q₀ * b) by ring]
    simp only [mul_eq_zero, sub_eq_zero, ← eq_neg_iff_add_eq_zero, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    tauto
  change {x : ZMod p | x ^ 3 + q₀ * (b - a) * x ^ 2 - q₀ ^ 2 * (a * b) * x = 0}.ncard = 3
  rw [hroots, Set.ncard_insert_of_notMem, Set.ncard_pair h₃]
  simp [h₁.symm, h₂.symm]

/-- The split equation with roots `0`, `d A` and `-d B`, allowing signed roots. -/
def splitFreyModel (A B d : ℤ) : WeierstrassCurve ℤ :=
  ⟨0, d * (B - A), 0, -(d ^ 2 * (A * B)), 0⟩

theorem freyTwistIntegralModel_eq_split (t : AbcTriple) (d : ℤ) :
    freyTwistIntegralModel t d = splitFreyModel t.a t.b d := rfl

theorem splitFreyModel_swap (A B d : ℤ) :
    splitFreyModel (-B) (-A) d = splitFreyModel A B d := by
  ext <;> simp only [splitFreyModel] <;> ring

/-- Move the root `-d B` to the origin. -/
def splitFreyRootTranslation (B d : ℤ) : VariableChange ℤ :=
  ⟨1, -(d * B), 0, 0⟩

theorem splitFreyModel_translate (A B d : ℤ) :
    splitFreyRootTranslation B d • splitFreyModel A B d =
      splitFreyModel (A + B) (-B) d := by
  ext <;> simp [splitFreyModel, splitFreyRootTranslation, variableChange_def] <;> ring

theorem splitFreyModel_Δ (A B d : ℤ) :
    (splitFreyModel A B d).Δ = 16 * d ^ 6 * (A * B * (A + B)) ^ 2 := by
  simp [splitFreyModel, Δ, b₂, b₄, b₆, b₈]
  ring

private theorem int_prime_factorization_mul {p : ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).natAbs.factorization p = a.natAbs.factorization p + b.natAbs.factorization p := by
  rw [Int.natAbs_mul, Nat.factorization_mul (Int.natAbs_ne_zero.mpr ha)
    (Int.natAbs_ne_zero.mpr hb), Finsupp.add_apply]

private theorem int_prime_factorization_pow {p n : ℕ} (a : ℤ) :
    (a ^ n).natAbs.factorization p = n * a.natAbs.factorization p := by
  rw [Int.natAbs_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- Divisibility of the signed Frey discriminant is determined by its three root differences. -/
theorem splitFreyModel_discriminant_factorization {A B d : ℤ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hAB : A + B ≠ 0) (hd : d ≠ 0) (p : ℕ) :
    (splitFreyModel A B d).Δ.natAbs.factorization p =
      (16 : ℕ).factorization p + 6 * d.natAbs.factorization p +
        2 * (A.natAbs.factorization p + B.natAbs.factorization p +
          (A + B).natAbs.factorization p) := by
  rw [splitFreyModel_Δ, int_prime_factorization_mul (mul_ne_zero (by norm_num) (pow_ne_zero _ hd))
    (pow_ne_zero _ (mul_ne_zero (mul_ne_zero hA hB) hAB)),
    int_prime_factorization_mul (by norm_num : (16 : ℤ) ≠ 0) (pow_ne_zero _ hd),
    int_prime_factorization_pow, int_prime_factorization_pow,
    int_prime_factorization_mul (mul_ne_zero hA hB) hAB, int_prime_factorization_mul hA hB]
  rfl

private theorem int_prime_factorization_eq_zero {p : ℕ} {x : ℤ}
    (h : ¬(p : ℤ) ∣ x) : x.natAbs.factorization p = 0 :=
  Nat.factorization_eq_zero_of_not_dvd (fun H => h (Int.natCast_dvd.mpr H))

private theorem int_prime_factorization_neg (x : ℤ) (p : ℕ) :
    (-x).natAbs.factorization p = x.natAbs.factorization p := by rw [Int.natAbs_neg]

/-- Coefficient tests for the even stage of type `I*` when exactly one of the two
nonzero roots collides with the root at zero modulo the prime. -/
theorem splitFreyModel_evenStar_tests {A B d : ℤ} {p k : ℕ} (hp : p.Prime)
    (hA : A ≠ 0) (hB : B ≠ 0) (hd : d ≠ 0) (hs : Squarefree d.natAbs)
    (hpd : (p : ℤ) ∣ d) (hpk : A.natAbs.factorization p = k + 1)
    (hunit : ¬(p : ℤ) ∣ B) :
    let W := splitFreyModel A B d
    (p : ℤ) ∣ W.a₁ ∧ (p : ℤ) ∣ W.a₂ ∧ ¬(p : ℤ) ^ 2 ∣ W.a₂ ∧
      (p : ℤ) ^ (k + 3) ∣ W.a₃ ∧ (p : ℤ) ^ (k + 3) ∣ W.a₄ ∧
      (p : ℤ) ^ (2 * k + 5) ∣ W.a₆ ∧
      ¬(p : ℤ) ^ (2 * k + 7) ∣ discrim W.a₂ W.a₄ W.a₆ := by
  have hpA : (p : ℤ) ∣ A := by
    have h := (primePow_dvd_int_iff hp hA (n := 1)).mpr (by rw [hpk]; omega)
    simpa using h
  have hpBA : ¬(p : ℤ) ∣ B - A := by
    intro h
    exact hunit (sub_add_cancel B A ▸ dvd_add h hpA)
  have hBA : B - A ≠ 0 := fun h => hpBA (h ▸ dvd_zero (p : ℤ))
  have hdv := squarefree_dvd_valuation hp hd hs hpd
  have ha₂ : (d * (B - A)).natAbs.factorization p = 1 := by
    rw [int_prime_factorization_mul hd hBA, hdv, int_prime_factorization_eq_zero hpBA, add_zero]
  have ha₄ : (-(d ^ 2 * (A * B))).natAbs.factorization p = k + 3 := by
    rw [int_prime_factorization_neg, int_prime_factorization_mul (pow_ne_zero _ hd)
      (mul_ne_zero hA hB), int_prime_factorization_pow, int_prime_factorization_mul hA hB,
      hdv, hpk, int_prime_factorization_eq_zero hunit]
    omega
  have ha₄ne := neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hd) (mul_ne_zero hA hB))
  have hdisc : discrim (d * (B - A)) (-(d ^ 2 * (A * B))) 0 =
      (-(d ^ 2 * (A * B))) ^ 2 := by simp [discrim]
  refine ⟨dvd_zero _, dvd_mul_of_dvd_left hpd _, ?_, dvd_zero _, ?_, dvd_zero _, ?_⟩
  · change ¬(p : ℤ) ^ 2 ∣ d * (B - A)
    rw [primePow_dvd_int_iff hp (mul_ne_zero hd hBA), ha₂]
    decide
  · exact (primePow_dvd_int_iff hp ha₄ne).mpr ha₄.ge
  · change ¬(p : ℤ) ^ (2 * k + 7) ∣ discrim (d * (B - A)) (-(d ^ 2 * (A * B))) 0
    rw [hdisc, primePow_dvd_int_iff hp (pow_ne_zero 2 ha₄ne), int_prime_factorization_pow, ha₄]
    omega

/-- At a prime dividing `abc`, there is an integral coordinate system in which
the two roots that agree modulo that prime are zero and the first signed root. -/
theorem freyTwist_collidingRoots (t : AbcTriple) (d : ℤ) {p : ℕ} (hp : p.Prime)
    (hbad : p ∣ t.a * t.b * t.c) :
    ∃ A B : ℤ, ∃ C : VariableChange ℤ, C • freyTwistIntegralModel t d = splitFreyModel A B d ∧
      (p : ℤ) ∣ A ∧ ¬(p : ℤ) ∣ B ∧ ¬(p : ℤ) ∣ A + B ∧ A ≠ 0 ∧ B ≠ 0 ∧ A + B ≠ 0 := by
  have hsum : (t.a : ℤ) + t.b = t.c := by exact_mod_cast t.add_eq
  have ha : (t.a : ℤ) ≠ 0 := by exact_mod_cast t.a_pos.ne'
  have hb : (t.b : ℤ) ≠ 0 := by exact_mod_cast t.b_pos.ne'
  have hc : (t.c : ℤ) ≠ 0 := by exact_mod_cast t.c_pos.ne'
  have other {m n : ℕ} (hmn : m.Coprime n) (hm : p ∣ m) : ¬(p : ℤ) ∣ (n : ℤ) := by
    intro hn
    exact hp.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd hm (by exact_mod_cast hn))
  rcases hp.dvd_mul.mp hbad with hab | hc'
  · rcases hp.dvd_mul.mp hab with ha' | hb'
    · refine ⟨t.a, t.b, 1, by simp [freyTwistIntegralModel_eq_split], ?_,
        other t.coprime_ab ha', ?_, ha, hb, hsum.symm ▸ hc⟩
      · exact_mod_cast ha'
      · exact hsum.symm ▸ other t.coprime_ac ha'
    · refine ⟨-(t.b : ℤ), -(t.a : ℤ), 1, ?_, ?_, ?_, ?_, neg_ne_zero.mpr hb,
        neg_ne_zero.mpr ha, ?_⟩
      · simp [freyTwistIntegralModel_eq_split, splitFreyModel_swap]
      · rw [dvd_neg]; exact_mod_cast hb'
      · exact fun h => other t.coprime_ab.symm hb' (dvd_neg.mp h)
      · rw [← neg_add, add_comm (t.b : ℤ), hsum, dvd_neg]
        exact other t.coprime_bc hb'
      · rw [← neg_add, add_comm (t.b : ℤ), hsum]
        exact neg_ne_zero.mpr hc
  · refine ⟨t.c, -(t.b : ℤ), splitFreyRootTranslation t.b d, ?_, ?_, ?_, ?_, hc,
      neg_ne_zero.mpr hb, ?_⟩
    · rw [freyTwistIntegralModel_eq_split, splitFreyModel_translate, hsum]
    · exact_mod_cast hc'
    · exact fun h => other t.coprime_bc.symm hc' (dvd_neg.mp h)
    · rw [← hsum, add_neg_cancel_right]
      exact other t.coprime_ac.symm hc'
    · rwa [← hsum, add_neg_cancel_right]

end AbcLFunctions
