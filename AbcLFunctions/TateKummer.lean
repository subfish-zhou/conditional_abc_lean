import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! The cyclic-period quotient calculation behind residual Tate monodromy. -/

namespace AbcLFunctions

open QuotientGroup

variable {U : Type*} [CommGroup U]

/-- In the Tate parameter quotient, the root of unity and the root of the
period give independent cyclic classes. -/
theorem tateQuotient_coordinate_relation_iff (q ζ u : U) (n : ℕ)
    (hq : ¬ IsOfFinOrder q) (hζ : orderOf ζ = n) (hu : u ^ n = q)
    (a b : ℤ) :
    (mk' (Subgroup.zpowers q) ζ) ^ a * (mk' (Subgroup.zpowers q) u) ^ b = 1 ↔
      (n : ℤ) ∣ a ∧ (n : ℤ) ∣ b := by
  let π := mk' (Subgroup.zpowers q)
  have hζn : ζ ^ (n : ℤ) = 1 := by
    rw [zpow_natCast, ← hζ, pow_orderOf_eq_one]
  have hun : u ^ (n : ℤ) = q := by simpa only [zpow_natCast] using hu
  have hπq : π q = 1 := (eq_one_iff q).mpr (Subgroup.mem_zpowers q)
  have hqinf : orderOf q = 0 := (orderOf_eq_zero_iff).mpr hq
  constructor
  · intro h
    have hh : π (ζ ^ a * u ^ b) = 1 := by simpa only [map_mul, map_zpow, π] using h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp ((eq_one_iff _).mp hh)
    have heq := congrArg (fun x : U => x ^ (n : ℤ)) hk
    rw [← zpow_mul, mul_zpow, ← zpow_mul, ← zpow_mul,
      mul_comm a (n : ℤ), mul_comm b (n : ℤ), zpow_mul ζ, zpow_mul u,
      hζn, hun, one_zpow, one_mul] at heq
    have hd := (orderOf_dvd_sub_iff_zpow_eq_zpow (x := q)).mpr heq
    rw [hqinf, Nat.cast_zero, zero_dvd_iff] at hd
    have hb : b = (n : ℤ) * k := by
      rw [mul_comm]
      exact (sub_eq_zero.mp hd).symm
    have hub : u ^ b = q ^ k := by rw [hb, zpow_mul, hun]
    have hk' : (1 : U) * q ^ k = ζ ^ a * q ^ k := by simpa only [one_mul, hub] using hk
    have ha := (orderOf_dvd_iff_zpow_eq_one (x := ζ)).mpr (mul_right_cancel hk').symm
    exact ⟨by simpa only [hζ] using ha, ⟨k, hb⟩⟩
  · rintro ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩
    change π ζ ^ ((n : ℤ) * a') * π u ^ ((n : ℤ) * b') = 1
    have hπζn : π ζ ^ (n : ℤ) = 1 := by rw [← map_zpow, hζn, map_one]
    have hπun : π u ^ (n : ℤ) = 1 := by rw [← map_zpow, hun, hπq]
    rw [zpow_mul, zpow_mul, hπζn, hπun, one_zpow, one_zpow, one_mul]

/-- The two Kummer coordinates generate the whole torsion of the period quotient. -/
theorem tateQuotient_torsion_coordinates (q ζ u : U) {n : ℕ}
    (hu : u ^ n = q) (hgen : ∀ t : U, t ^ n = 1 → ∃ a : ℤ, t = ζ ^ a)
    (x : U ⧸ Subgroup.zpowers q) (hx : x ^ n = 1) :
    ∃ a b : ℤ, x = (mk' (Subgroup.zpowers q) ζ) ^ a * (mk' (Subgroup.zpowers q) u) ^ b := by
  let π := mk' (Subgroup.zpowers q)
  obtain ⟨r, rfl⟩ := mk'_surjective (Subgroup.zpowers q) x
  have h : π (r ^ n) = 1 := by simpa only [map_pow, π] using hx
  obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp ((eq_one_iff _).mp h)
  let s := r * (u ^ b)⁻¹
  have hub : (u ^ b) ^ n = q ^ b := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hu]
  have hs : s ^ n = 1 := by
    dsimp [s]
    rw [mul_pow, inv_pow, hub, hb, mul_inv_cancel]
  obtain ⟨a, ha⟩ := hgen s hs
  have hr : r = ζ ^ a * u ^ b := by
    calc
      r = s * u ^ b := by simp [s]
      _ = ζ ^ a * u ^ b := by rw [ha]
  refine ⟨a, b, ?_⟩
  have hπr := congrArg π hr
  simpa only [map_mul, map_zpow, π] using hπr

/-- Descent of a map fixing the Tate period. -/
def tateQuotientMap (q : U) (φ : U →* U) (hq : φ q = q) :
    (U ⧸ Subgroup.zpowers q) →* (U ⧸ Subgroup.zpowers q) :=
  QuotientGroup.map _ _ φ <| by
    intro x hx
    obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    change φ (q ^ a) ∈ Subgroup.zpowers q
    rw [map_zpow, hq]
    exact Subgroup.zpow_mem_zpowers q a

/-- The root-of-unity column and the Kummer column of the inertia action in the
two cyclic coordinates of the Tate parameter quotient. -/
theorem tateQuotient_kummer_action (q ζ u : U) (φ : U →* U)
    (hq : φ q = q) (hζ : φ ζ = ζ) {a : ℤ} (hu : φ u = ζ ^ a * u) :
    tateQuotientMap q φ hq (mk' (Subgroup.zpowers q) ζ) = mk' (Subgroup.zpowers q) ζ ∧
    tateQuotientMap q φ hq (mk' (Subgroup.zpowers q) u) =
      (mk' (Subgroup.zpowers q) ζ) ^ a * mk' (Subgroup.zpowers q) u := by
  simp [tateQuotientMap, hζ, hu]

/-- Inertia acts on the Tate torsion coordinates by `(a,b) ↦ (a + c*b,b)`. -/
theorem tateQuotient_kummer_action_coordinates (q ζ u : U) (φ : U →* U)
    (hq : φ q = q) (hζ : φ ζ = ζ) {c : ℤ} (hu : φ u = ζ ^ c * u) (a b : ℤ) :
    tateQuotientMap q φ hq
        ((mk' (Subgroup.zpowers q) ζ) ^ a * (mk' (Subgroup.zpowers q) u) ^ b) =
      (mk' (Subgroup.zpowers q) ζ) ^ (a + c * b) * (mk' (Subgroup.zpowers q) u) ^ b := by
  obtain ⟨h₁, h₂⟩ := tateQuotient_kummer_action q ζ u φ hq hζ hu
  rw [map_mul, map_zpow, map_zpow, h₁, h₂, mul_zpow, ← zpow_mul, ← mul_assoc, ← zpow_add]

/-- The ratio of two roots of the Tate period is a power of a primitive root
of unity. Moving the root is equivalent to a nonzero Kummer exponent. -/
theorem tateQuotient_kummer_exponent (q ζ u : U) {n : ℕ} (φ : U →* U)
    (hφq : φ q = q) (hζ : orderOf ζ = n) (hu : u ^ n = q)
    (hgen : ∀ t : U, t ^ n = 1 → ∃ a : ℤ, t = ζ ^ a) :
    ∃ c : ℤ, φ u = ζ ^ c * u ∧ (φ u = u ↔ (n : ℤ) ∣ c) := by
  have h : (φ u / u) ^ n = 1 := by
    rw [div_pow, ← map_pow, hu, hφq, div_self']
  obtain ⟨c, hc⟩ := hgen (φ u / u) h
  have hφu : φ u = ζ ^ c * u := by
    simpa only [div_mul_cancel] using congrArg (· * u) hc
  refine ⟨c, hφu, ?_⟩
  rw [hφu]
  constructor
  · intro heq
    have hc' : ζ ^ c = 1 := mul_right_cancel (heq.trans (one_mul u).symm)
    simpa only [hζ] using (orderOf_dvd_iff_zpow_eq_one (x := ζ)).mpr hc'
  · intro hc'
    have hz := (orderOf_dvd_iff_zpow_eq_one (x := ζ)).mp (by simpa only [hζ] using hc')
    rw [show ζ ^ c = 1 from hz, one_mul]

/-- A nonzero inertia Kummer exponent gives a nontrivial transvection in
the quotient torsion even before choosing a linear basis. -/
theorem tateQuotient_kummer_action_nontrivial (q ζ u : U) {n : ℕ} (φ : U →* U)
    (hφq : φ q = q) (hφζ : φ ζ = ζ) {a : ℤ} (hφu : φ u = ζ ^ a * u)
    (hq : ¬ IsOfFinOrder q) (hζ : orderOf ζ = n) (hu : u ^ n = q) (ha : ¬ (n : ℤ) ∣ a) :
    tateQuotientMap q φ hφq (mk' (Subgroup.zpowers q) u) ≠ mk' (Subgroup.zpowers q) u := by
  intro h
  rw [(tateQuotient_kummer_action q ζ u φ hφq hφζ hφu).2] at h
  let π := mk' (Subgroup.zpowers q)
  have hζa : π ζ ^ a = 1 := mul_right_cancel (h.trans (one_mul _).symm)
  apply ha
  exact ((tateQuotient_coordinate_relation_iff q ζ u n hq hζ hu a 0).mp
    (by simpa only [zpow_zero, mul_one, π] using hζa)).1

/-- For a Tate period of norm below one, moving a root of the period gives
a nontrivial action on torsion. Primitivity supplies the roots-of-unity
generation premise, and the norm excludes finite order of the period. -/
theorem tateQuotient_kummer_action_nontrivial_of_moved_root
    {K : Type*} [NormedField K] {n : ℕ} [NeZero n]
    (q ζ u : Kˣ) (φ : Kˣ →* Kˣ) (hφq : φ q = q) (hφζ : φ ζ = ζ)
    (hq : ‖(q : K)‖ < 1) (hζ : IsPrimitiveRoot ζ n) (hu : u ^ n = q) (hmove : φ u ≠ u) :
    tateQuotientMap q φ hφq (mk' (Subgroup.zpowers q) u) ≠ mk' (Subgroup.zpowers q) u := by
  have hq' : ¬ IsOfFinOrder q := by
    intro h
    exact hq.ne ((Units.coeHom K).isOfFinOrder h).norm_eq_one
  have hgen (t : Kˣ) (ht : t ^ n = 1) : ∃ a : ℤ, t = ζ ^ a := by
    obtain ⟨a, _, ha⟩ := hζ.eq_pow_of_mem_rootsOfUnity ((mem_rootsOfUnity n t).2 ht)
    refine ⟨a, ?_⟩
    rw [zpow_natCast]
    exact ha.symm
  obtain ⟨c, hc, hdiv⟩ := tateQuotient_kummer_exponent q ζ u φ hφq hζ.eq_orderOf.symm hu hgen
  exact tateQuotient_kummer_action_nontrivial q ζ u φ hφq hφζ hc hq' hζ.eq_orderOf.symm hu
    (fun h => hmove (hdiv.mpr h))

end AbcLFunctions
