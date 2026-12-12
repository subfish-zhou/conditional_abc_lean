import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Local generating functions and folded reflections

Polynomial and rational identities from §2 of *L-Functions and the ABC Conjecture*.
-/

namespace AbcLFunctions.LocalFactors

section RationalIdentities

variable {K : Type*} [Field K]

/-- Numerator of the Chinta–Gunnells factor in (2.1). -/
def localNumerator (p x y z : K) : K :=
  1 - x * y - y * z + x * y * z + p * x * y ^ 2 * z
    - p * x ^ 2 * y ^ 2 * z - p * x * y ^ 2 * z ^ 2 + p * x ^ 2 * y ^ 3 * z ^ 2

/-- Denominator of the Chinta–Gunnells factor in (2.1). -/
def localDenominator (p x y z : K) : K :=
  (1 - x) * (1 - y) * (1 - z) * (1 - p * x ^ 2 * y ^ 2) *
    (1 - p * y ^ 2 * z ^ 2) * (1 - p ^ 2 * x ^ 2 * y ^ 2 * z ^ 2)

/-- The Chinta–Gunnells rational function \(F_p(x,y,z)\). -/
def localFactor (p x y z : K) : K :=
  localNumerator p x y z / localDenominator p x y z

/-- The common denominator, after symmetrizing the \(y\) variable. -/
def yDenominator (p x y z : K) : K :=
  (1 - y ^ 2) * (1 - p * x ^ 2 * y ^ 2) * (1 - p * y ^ 2 * z ^ 2) *
    (1 - p ^ 2 * x ^ 2 * y ^ 2 * z ^ 2)

@[simp] theorem localFactor_at_zero (p x z : K) :
    localFactor p x 0 z = 1 / ((1 - x) * (1 - z)) := by
  simp [localFactor, localNumerator, localDenominator]

private theorem localFactor_mul_symmetric_y (p x y z : K)
    (h : localDenominator p x y z ≠ 0) :
    localFactor p x y z * ((1 - x) * (1 - z) * yDenominator p x y z) =
      localNumerator p x y z * (1 + y) := by
  have heq : (1 - x) * (1 - z) * yDenominator p x y z =
      localDenominator p x y z * (1 + y) := by
    unfold yDenominator localDenominator
    ring
  rw [localFactor, heq, ← mul_assoc, div_mul_cancel₀ _ h]

private theorem yDenominator_neg (p x y z : K) :
    yDenominator p x (-y) z = yDenominator p x y z := by
  unfold yDenominator
  ring

section

variable [CharZero K]

/-- The even projection in \(y\), normalized by the constant term of \(F_p\).
The formula precedes the Satake specialization in (2.2). -/
theorem localFactor_y_even (p x y z : K)
    (hpos : localDenominator p x y z ≠ 0)
    (hneg : localDenominator p x (-y) z ≠ 0)
    (hD : yDenominator p x y z ≠ 0) :
    ((localFactor p x y z + localFactor p x (-y) z) * ((1 - x) * (1 - z))) / 2 =
      ((1 + p * x * z * y ^ 2) * (1 + x * z * y ^ 2) -
        (x + z) * (1 + p * x * z) * y ^ 2) / yDenominator p x y z := by
  have h₁ := localFactor_mul_symmetric_y p x y z hpos
  have h₂ := localFactor_mul_symmetric_y p x (-y) z hneg
  rw [yDenominator_neg] at h₂
  apply (eq_div_iff hD).2
  rw [div_mul_eq_mul_div, mul_assoc, add_mul, h₁, h₂]
  apply (div_eq_iff (two_ne_zero : (2 : K) ≠ 0)).2
  unfold localNumerator
  ring

/-- The odd projection in \(y\). The equality retains the factor \(y\), so
the right-hand side specializes at \(y=0\) without a division by \(y\). -/
theorem localFactor_y_odd (p x y z : K)
    (hpos : localDenominator p x y z ≠ 0)
    (hneg : localDenominator p x (-y) z ≠ 0)
    (hD : yDenominator p x y z ≠ 0) :
    (localFactor p x y z - localFactor p x (-y) z) / 2 =
      y * (1 + p * x * z * y ^ 2) / yDenominator p x y z := by
  have h₁ := localFactor_mul_symmetric_y p x y z hpos
  have h₂ := localFactor_mul_symmetric_y p x (-y) z hneg
  rw [yDenominator_neg] at h₂
  have houter : (1 - x) * (1 - z) ≠ 0 := by
    intro h
    rcases mul_eq_zero.mp h with h | h
    · exact hpos (by simp [localDenominator, h])
    · exact hpos (by simp [localDenominator, h])
  apply (eq_div_iff hD).2
  apply mul_right_cancel₀ houter
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
  rw [mul_comm (yDenominator p x y z), sub_mul, h₁, h₂]
  apply (div_eq_iff (two_ne_zero : (2 : K) ≠ 0)).2
  unfold localNumerator
  ring

end

/-- The Satake-normalized numerator in (2.2). Here \(q^2=p\) when evaluating
at a prime, and \(\lambda\) is the sum of the Satake parameters. -/
def correctionNumerator (q trace γ u v : K) : K :=
  (1 + u ^ 2 * v) * (1 + (γ * u / q) ^ 2 * v) -
    γ * trace * u / q * (1 + u ^ 2) * v

/-- The denominator in (2.2). -/
def correctionDenominator (α β u v : K) : K :=
  (1 - v) * (1 - α ^ 2 * u ^ 2 * v) * (1 - β ^ 2 * u ^ 2 * v) * (1 - u ^ 4 * v)

/-- The correction generating function from (2.2). -/
def correctionFactor (q α β γ u v : K) : K :=
  correctionNumerator q (α + β) γ u v / correctionDenominator α β u v

theorem correctionNumerator_reciprocal (q trace γ u v : K) (hu : u ≠ 0) :
    correctionNumerator q trace γ u⁻¹ (u ^ 4 * v) = correctionNumerator q trace γ u v := by
  have h₁ : u⁻¹ ^ 2 * (u ^ 4 * v) = u ^ 2 * v := by
    field_simp
  have h₂ : (γ * u⁻¹ / q) ^ 2 * (u ^ 4 * v) = (γ * u / q) ^ 2 * v := by
    simp only [div_pow, mul_pow]
    linear_combination (γ ^ 2 / q ^ 2) * h₁
  have h₃ : u⁻¹ * (1 + u⁻¹ ^ 2) * (u ^ 4 * v) = u * (1 + u ^ 2) * v := by
    field_simp
    ring
  unfold correctionNumerator
  rw [h₁, h₂]
  linear_combination -(γ * trace / q) * h₃

theorem correctionDenominator_reciprocal (α β u v : K) (hu : u ≠ 0) :
    correctionDenominator α β u⁻¹ (u ^ 4 * v) = correctionDenominator α β u v := by
  have h₁ : u⁻¹ ^ 2 * (u ^ 4 * v) = u ^ 2 * v := by
    field_simp
  have h₂ : u⁻¹ ^ 4 * (u ^ 4 * v) = v := by
    field_simp
  unfold correctionDenominator
  rw [h₂, mul_assoc (α ^ 2), mul_assoc (β ^ 2), h₁]
  ring

/-- The substitution \((u,v)\mapsto(u^{-1},u^4v)\) fixes (2.2). -/
theorem correctionFactor_reciprocal (q α β γ u v : K) (hu : u ≠ 0) :
    correctionFactor q α β γ u⁻¹ (u ^ 4 * v) = correctionFactor q α β γ u v := by
  unfold correctionFactor
  rw [correctionNumerator_reciprocal _ _ _ _ _ hu, correctionDenominator_reciprocal _ _ _ _ hu]

private theorem correction_y_coordinates (q α β γ u : K) (hq : q ≠ 0)
    (hSatake : α * β = 1) (hSign : γ ^ 2 = 1) :
    let x := γ * α * (u / q)
    let z := γ * β * (u / q)
    x * z = (γ * u / q) ^ 2 ∧ q ^ 2 * x * z = u ^ 2 ∧
      q ^ 2 * x ^ 2 = α ^ 2 * u ^ 2 ∧ q ^ 2 * z ^ 2 = β ^ 2 * u ^ 2 ∧
      x + z = γ * (α + β) * u / q := by
  dsimp
  have h₁ : (γ * α * (u / q)) * (γ * β * (u / q)) =
      (α * β) * (γ * u / q) ^ 2 := by ring
  have h₂ : q ^ 2 * (γ * u / q) ^ 2 = u ^ 2 := by
    field_simp
    rw [hSign, one_mul]
  refine ⟨by simpa only [hSatake, one_mul] using h₁, ?_, ?_, ?_, by ring⟩
  · rw [mul_assoc, h₁, hSatake, one_mul, h₂]
  · calc
      _ = α ^ 2 * (q ^ 2 * (γ * u / q) ^ 2) := by ring
      _ = _ := by rw [h₂]
  · calc
      _ = β ^ 2 * (q ^ 2 * (γ * u / q) ^ 2) := by ring
      _ = _ := by rw [h₂]

private theorem correction_y_denominator (q α β γ u y : K) (hq : q ≠ 0)
    (hSatake : α * β = 1) (hSign : γ ^ 2 = 1) :
    yDenominator (q ^ 2) (γ * α * (u / q)) y (γ * β * (u / q)) =
      correctionDenominator α β u (y ^ 2) := by
  let x := γ * α * (u / q)
  let z := γ * β * (u / q)
  obtain ⟨_, hprod, hx, hz, _⟩ := correction_y_coordinates q α β γ u hq hSatake hSign
  change yDenominator (q ^ 2) x y z = correctionDenominator α β u (y ^ 2)
  change q ^ 2 * x * z = u ^ 2 at hprod
  change q ^ 2 * x ^ 2 = α ^ 2 * u ^ 2 at hx
  change q ^ 2 * z ^ 2 = β ^ 2 * u ^ 2 at hz
  have h₁ : q ^ 2 * y ^ 2 * z ^ 2 = β ^ 2 * u ^ 2 * y ^ 2 := by
    linear_combination y ^ 2 * hz
  have h₂ : (q ^ 2) ^ 2 * x ^ 2 * y ^ 2 * z ^ 2 = u ^ 4 * y ^ 2 := by
    calc
      _ = (q ^ 2 * x * z) ^ 2 * y ^ 2 := by ring
      _ = _ := by rw [hprod, pow_mul u 2 2]
  unfold yDenominator correctionDenominator
  rw [hx, h₁, h₂]

/-- The \(\gamma=\pm1\) specialization of the even \(y\)-projection in (2.2). -/
theorem correctionFactor_y_even [CharZero K] (q α β γ u y : K) (hq : q ≠ 0)
    (hSatake : α * β = 1) (hSign : γ ^ 2 = 1)
    (hpos : localDenominator (q ^ 2) (γ * α * (u / q)) y (γ * β * (u / q)) ≠ 0)
    (hneg : localDenominator (q ^ 2) (γ * α * (u / q)) (-y) (γ * β * (u / q)) ≠ 0)
    (hD : correctionDenominator α β u (y ^ 2) ≠ 0) :
    let x := γ * α * (u / q)
    let z := γ * β * (u / q)
    (localFactor (q ^ 2) x y z + localFactor (q ^ 2) x (-y) z) *
        ((1 - x) * (1 - z)) / 2 = correctionFactor q α β γ u (y ^ 2) := by
  obtain ⟨hprod, hscaled, _, _, hsum⟩ :=
    correction_y_coordinates q α β γ u hq hSatake hSign
  have hden := correction_y_denominator q α β γ u y hq hSatake hSign
  dsimp
  rw [localFactor_y_even _ _ _ _ hpos hneg (hden ▸ hD), hden]
  unfold correctionFactor correctionNumerator
  rw [hscaled, hprod, hsum]

/-- The ramified \(\gamma=0\) specialization of the odd \(y\)-projection in (2.2). -/
theorem correctionFactor_y_odd [CharZero K] (q α β u y : K) (hq : q ≠ 0)
    (hSatake : α * β = 1)
    (hpos : localDenominator (q ^ 2) (α * (u / q)) y (β * (u / q)) ≠ 0)
    (hneg : localDenominator (q ^ 2) (α * (u / q)) (-y) (β * (u / q)) ≠ 0)
    (hD : correctionDenominator α β u (y ^ 2) ≠ 0) :
    (localFactor (q ^ 2) (α * (u / q)) y (β * (u / q)) -
      localFactor (q ^ 2) (α * (u / q)) (-y) (β * (u / q))) / 2 =
        y * correctionFactor q α β 0 u (y ^ 2) := by
  have hden := correction_y_denominator q α β 1 u y hq hSatake (by simp)
  simp only [one_mul] at hden
  have hscaled : q ^ 2 * (α * (u / q)) * (β * (u / q)) = u ^ 2 := by
    simpa only [one_mul] using
      (correction_y_coordinates q α β 1 u hq hSatake (by simp)).2.1
  rw [localFactor_y_odd _ _ _ _ hpos hneg (hden ▸ hD), hden, hscaled]
  simp [correctionFactor, correctionNumerator, mul_div_assoc]

/-- The common denominator of the generating functions for \(U_{p,k}\) in §2.3. -/
def uDenominator (p α β u v : K) : K :=
  (1 - p * u * v) * (1 - α ^ 2 * u) * (1 - β ^ 2 * u) *
    (1 - α ^ 2 * v) * (1 - β ^ 2 * v)

/-- The even generating function for \(U_{p,2j}\) in §2.3. -/
def uEven (p α β u v z : K) : K :=
  ((1 + u) * (1 + v) * (1 + z) - (α + β) ^ 2 * z * (1 + p * z)) /
    uDenominator p α β u v

/-- The odd generating function for \(U_{p,2j+1}\) in §2.3. -/
def uOdd (p α β u v : K) : K :=
  (α + β) * (1 - u * v) / uDenominator p α β u v

private def xDenominator (p x y z : K) : K :=
  (1 - x ^ 2) * (1 - z ^ 2) * (1 - p * x ^ 2 * y ^ 2) *
    (1 - p * y ^ 2 * z ^ 2) * (1 - p ^ 2 * x ^ 2 * y ^ 2 * z ^ 2)

private theorem xDenominator_neg (p x y z : K) :
    xDenominator p (-x) y (-z) = xDenominator p x y z := by
  simp only [xDenominator, neg_sq]

private theorem localFactor_mul_symmetric_x (p x y z : K)
    (h : localDenominator p x y z ≠ 0) :
    localFactor p x y z * ((1 - y) * xDenominator p x y z) =
      localNumerator p x y z * (1 + x) * (1 + z) := by
  have heq : (1 - y) * xDenominator p x y z =
      localDenominator p x y z * (1 + x) * (1 + z) := by
    unfold xDenominator localDenominator
    ring
  rw [localFactor, heq, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ h]

private theorem xDenominator_satake (p α β X Y : K) (hSatake : α * β = 1) :
    xDenominator p (α * X) Y (β * X) = uDenominator p α β (X ^ 2) (p * X ^ 2 * Y ^ 2) := by
  have hprod : (α * X) * (β * X) = X ^ 2 := by
    linear_combination X ^ 2 * hSatake
  have h : p ^ 2 * (α * X) ^ 2 * Y ^ 2 * (β * X) ^ 2 = p * X ^ 2 * (p * X ^ 2 * Y ^ 2) := by
    calc
      _ = p ^ 2 * ((α * X) * (β * X)) ^ 2 * Y ^ 2 := by ring
      _ = _ := by rw [hprod]; ring
  unfold xDenominator uDenominator
  rw [h]
  ring

/-- The even \(X\)-part of \((1-Y)F_p(\alpha X,Y,\beta X)\) in §2.3. -/
theorem localFactor_u_even [CharZero K] (p α β X Y : K) (hSatake : α * β = 1)
    (hpos : localDenominator p (α * X) Y (β * X) ≠ 0)
    (hneg : localDenominator p (-(α * X)) Y (-(β * X)) ≠ 0)
    (hD : uDenominator p α β (X ^ 2) (p * X ^ 2 * Y ^ 2) ≠ 0) :
    (localFactor p (α * X) Y (β * X) + localFactor p (-(α * X)) Y (-(β * X))) *
        (1 - Y) / 2 = uEven p α β (X ^ 2) (p * X ^ 2 * Y ^ 2) (X ^ 2 * Y) := by
  have h₁ := localFactor_mul_symmetric_x p (α * X) Y (β * X) hpos
  have h₂ := localFactor_mul_symmetric_x p (-(α * X)) Y (-(β * X)) hneg
  rw [xDenominator_neg] at h₂
  rw [xDenominator_satake _ _ _ _ _ hSatake] at h₁ h₂
  unfold uEven
  apply (eq_div_iff hD).2
  rw [div_mul_eq_mul_div, mul_assoc, add_mul, h₁, h₂]
  apply (div_eq_iff (two_ne_zero : (2 : K) ≠ 0)).2
  have hp : (α * X) * (β * X) = X ^ 2 := by linear_combination X ^ 2 * hSatake
  have hEven : ∀ x z : K, localNumerator p x Y z * (1 + x) * (1 + z) +
      localNumerator p (-x) Y (-z) * (1 + -x) * (1 + -z) =
    ((1 + x * z) * (1 + p * (x * z) * Y ^ 2) * (1 + x * z * Y) -
      (x + z) ^ 2 * Y * (1 + p * (x * z * Y))) * 2 := by
    intro x z
    unfold localNumerator
    ring
  rw [hEven, hp]
  ring

/-- The odd \(X\)-part of \(F_p(\alpha X,Y,\beta X)\) in §2.3. -/
theorem localFactor_u_odd [CharZero K] (p α β X Y : K) (hSatake : α * β = 1)
    (hpos : localDenominator p (α * X) Y (β * X) ≠ 0)
    (hneg : localDenominator p (-(α * X)) Y (-(β * X)) ≠ 0)
    (hD : uDenominator p α β (X ^ 2) (p * X ^ 2 * Y ^ 2) ≠ 0) :
    (localFactor p (α * X) Y (β * X) - localFactor p (-(α * X)) Y (-(β * X))) / 2 =
      X * uOdd p α β (X ^ 2) (p * X ^ 2 * Y ^ 2) := by
  have h₁ := localFactor_mul_symmetric_x p (α * X) Y (β * X) hpos
  have h₂ := localFactor_mul_symmetric_x p (-(α * X)) Y (-(β * X)) hneg
  have hY : 1 - Y ≠ 0 := by
    intro h
    exact hpos (by simp [localDenominator, h])
  rw [xDenominator_neg] at h₂
  rw [xDenominator_satake _ _ _ _ _ hSatake] at h₁ h₂
  unfold uOdd
  rw [← mul_div_assoc]
  apply (eq_div_iff hD).2
  apply mul_right_cancel₀ hY
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc]
  rw [mul_comm (uDenominator p α β (X ^ 2) (p * X ^ 2 * Y ^ 2)), sub_mul, h₁, h₂]
  apply (div_eq_iff (two_ne_zero : (2 : K) ≠ 0)).2
  have hOdd : ∀ x z : K, localNumerator p x Y z * (1 + x) * (1 + z) -
      localNumerator p (-x) Y (-z) * (1 + -x) * (1 + -z) =
    ((x + z) * (1 - p * (x * z) ^ 2 * Y ^ 2) * (1 - Y)) * 2 := by
    intro x z
    unfold localNumerator
    ring
  have hp : (α * X) * (β * X) = X ^ 2 := by linear_combination X ^ 2 * hSatake
  rw [hOdd, hp]
  ring

theorem uDenominator_swap (p α β u v : K) :
    uDenominator p α β v u = uDenominator p α β u v := by
  unfold uDenominator
  ring

theorem uEven_swap (p α β u v z : K) :
    uEven p α β v u z = uEven p α β u v z := by
  unfold uEven
  rw [uDenominator_swap]
  congr 1
  ring

theorem uOdd_swap (p α β u v : K) :
    uOdd p α β v u = uOdd p α β u v := by
  unfold uOdd
  rw [uDenominator_swap, mul_comm v u]

/-- The change of \((X,Y)\) preceding (2.11) interchanges \(u,v\) and fixes \(z\). -/
theorem uCoordinates_inversion (q X Y : K) (hq : q ≠ 0) (hY : Y ≠ 0) :
    let p := q ^ 2
    let X' := q * Y * X
    let Y' := (p * Y)⁻¹
    (X' ^ 2, p * X' ^ 2 * Y' ^ 2, X' ^ 2 * Y') =
      (p * X ^ 2 * Y ^ 2, X ^ 2, X ^ 2 * Y) := by
  dsimp
  simp only [Prod.mk.injEq]
  exact ⟨by ring, by field_simp, by field_simp⟩

end RationalIdentities

section Coefficients

open PowerSeries

variable {K : Type*} [Field K]

private noncomputable def linearSeries (a : K) : PowerSeries K := C a * X

private noncomputable def geometricSeries (a : K) : PowerSeries K :=
  PowerSeries.mk (fun n => a ^ n)

private noncomputable def geometricSquareSeries (a : K) : PowerSeries K :=
  PowerSeries.mk (fun n => if 2 ∣ n then a ^ (n / 2) else 0)

private theorem rescale_constant (a b : K) : rescale a (C b) = C b := by
  ext n
  cases n <;> simp

private theorem rescale_linearSeries (a b : K) :
    rescale a (linearSeries b) = linearSeries (a * b) := by
  rw [linearSeries, map_mul, rescale_constant, rescale_X, linearSeries,
    ← mul_assoc, ← map_mul, mul_comm b a]

private theorem rescale_geometricSeries (a b : K) :
    rescale a (geometricSeries b) = geometricSeries (a * b) := by
  ext n
  simp [geometricSeries, mul_pow]

private theorem geometricSeries_mul_linear (a : K) :
    geometricSeries a * (1 - linearSeries a) = 1 := by
  have hOne : (PowerSeries.mk 1 : PowerSeries K) = geometricSeries 1 := by
    ext n
    simp [geometricSeries]
  have h := congrArg (rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one K)
  simpa only [hOne, map_mul, map_sub, map_one, rescale_X, rescale_geometricSeries,
    mul_one, linearSeries] using h

private theorem rescale_geometricSquareSeries (a b : K) :
    rescale a (geometricSquareSeries b) = geometricSquareSeries (a ^ 2 * b) := by
  ext n
  simp only [geometricSquareSeries, coeff_rescale, coeff_mk]
  split
  · rename_i h
    obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left k (by decide : 0 < 2), pow_mul, mul_pow]
  · simp

/-- The formal expansion of (2.2) in \(v\). Each geometric series is the
expansion of the corresponding denominator factor \(1/(1-av)\). -/
noncomputable def correctionSeries (q α β γ u : K) : PowerSeries K :=
  ((1 + linearSeries (u ^ 2)) * (1 + linearSeries ((γ * u / q) ^ 2)) -
    linearSeries (γ * (α + β) * u / q * (1 + u ^ 2))) *
  (geometricSeries 1 * geometricSeries (α ^ 2 * u ^ 2) *
    geometricSeries (β ^ 2 * u ^ 2) * geometricSeries (u ^ 4))

/-- The geometric expansions agree with the formal quotient of (2.2). -/
theorem correctionSeries_eq_invOfUnit (p : ℕ) (α β γ u : ℂ) :
    correctionSeries (Real.sqrt p : ℂ) α β γ u =
      let v : PowerSeries ℂ := X
      let C := C (R := ℂ)
      let numerator :=
        (1 + C (u ^ 2) * v) * (1 + C (γ ^ 2 * u ^ 2 / p) * v) -
          C (γ * (α + β) * u * (1 + u ^ 2) / (Real.sqrt p : ℂ)) * v
      let denominator :=
        (1 - v) * (1 - C (α ^ 2 * u ^ 2) * v) * (1 - C (β ^ 2 * u ^ 2) * v) *
          (1 - C (u ^ 4) * v)
      numerator * invOfUnit denominator 1 := by
  let a := α ^ 2 * u ^ 2
  let b := β ^ 2 * u ^ 2
  let c := u ^ 4
  let D := (1 - linearSeries 1) * (1 - linearSeries a) *
    (1 - linearSeries b) * (1 - linearSeries c)
  let G := geometricSeries 1 * geometricSeries a * geometricSeries b * geometricSeries c
  have hconst : constantCoeff D = (1 : ℂ) := by simp [D, linearSeries]
  have hGD : G * D = 1 := by
    dsimp [G, D]
    calc
      _ = (geometricSeries 1 * (1 - linearSeries 1)) *
          (geometricSeries a * (1 - linearSeries a)) *
          (geometricSeries b * (1 - linearSeries b)) *
          (geometricSeries c * (1 - linearSeries c)) := by ac_rfl
      _ = _ := by simp only [geometricSeries_mul_linear, mul_one]
  have hG : G = invOfUnit D 1 := by
    calc
      G = G * (D * invOfUnit D 1) := by rw [PowerSeries.mul_invOfUnit D 1 hconst, mul_one]
      _ = (G * D) * invOfUnit D 1 := (mul_assoc G D _).symm
      _ = _ := by rw [hGD, one_mul]
  have hsq : (γ * u / (Real.sqrt p : ℂ)) ^ 2 = γ ^ 2 * u ^ 2 / (p : ℂ) := by
    rw [div_pow, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p),
      Complex.ofReal_natCast]
  have hlin : γ * (α + β) * u / (Real.sqrt p : ℂ) * (1 + u ^ 2) =
      γ * (α + β) * u * (1 + u ^ 2) / (Real.sqrt p : ℂ) := by ring
  dsimp only
  unfold correctionSeries
  rw [hsq, hlin]
  change _ * G = _ * _
  rw [hG]
  simp only [D, a, b, c, linearSeries, map_one, one_mul]

theorem correctionSeries_reciprocal (q α β γ u : K) (hu : u ≠ 0) :
    rescale (u ^ 4) (correctionSeries q α β γ u⁻¹) = correctionSeries q α β γ u := by
  have h₂ : u ^ 4 * u⁻¹ ^ 2 = u ^ 2 := by field_simp
  have h₄ : u ^ 4 * u⁻¹ ^ 4 = 1 := by field_simp
  have hγ : u ^ 4 * (γ * u⁻¹ / q) ^ 2 = (γ * u / q) ^ 2 := by
    simp only [div_pow, mul_pow]
    linear_combination (γ ^ 2 / q ^ 2) * h₂
  have htrace : u ^ 4 * (u⁻¹ * (1 + u⁻¹ ^ 2)) = u * (1 + u ^ 2) := by
    field_simp
    ring
  have hlin : u ^ 4 * (γ * (α + β) * u⁻¹ / q * (1 + u⁻¹ ^ 2)) =
      γ * (α + β) * u / q * (1 + u ^ 2) := by
    linear_combination (γ * (α + β) / q) * htrace
  have halpha : u ^ 4 * (α ^ 2 * u⁻¹ ^ 2) = α ^ 2 * u ^ 2 := by
    linear_combination α ^ 2 * h₂
  have hbeta : u ^ 4 * (β ^ 2 * u⁻¹ ^ 2) = β ^ 2 * u ^ 2 := by
    linear_combination β ^ 2 * h₂
  simp only [correctionSeries, map_mul, map_add, map_sub, map_one, rescale_linearSeries,
    rescale_geometricSeries, h₂, h₄, hγ, hlin, halpha, hbeta, mul_one]
  ac_rfl

/-- The local coefficient equality underlying (2.3). -/
theorem correctionCoeff_reciprocal (q α β γ u : K) (hu : u ≠ 0) (j : ℕ) :
    coeff j (correctionSeries q α β γ u) =
      u ^ (4 * j) * coeff j (correctionSeries q α β γ u⁻¹) := by
  have h := congrArg (coeff j) (correctionSeries_reciprocal q α β γ u hu).symm
  simpa only [coeff_rescale, pow_mul] using h

private noncomputable def uSeriesDenominatorInverse (p α β Y : K) : PowerSeries K :=
  geometricSquareSeries (p ^ 2 * Y ^ 2) * geometricSeries (α ^ 2) * geometricSeries (β ^ 2) *
    geometricSeries (α ^ 2 * (p * Y ^ 2)) * geometricSeries (β ^ 2 * (p * Y ^ 2))

/-- The even \(U\) generating function in the variable \(u=X^2\). -/
noncomputable def uEvenSeries (p α β Y : K) : PowerSeries K :=
  ((1 + linearSeries 1) * (1 + linearSeries (p * Y ^ 2)) *
    (1 + linearSeries Y) - linearSeries ((α + β) ^ 2 * Y) * (1 + linearSeries (p * Y))) *
      uSeriesDenominatorInverse p α β Y

/-- The odd \(U\) generating function in the variable \(u=X^2\). -/
noncomputable def uOddSeries (p α β Y : K) : PowerSeries K :=
  C (α + β) * (1 - linearSeries 1 * linearSeries (p * Y ^ 2)) *
    uSeriesDenominatorInverse p α β Y

private theorem uSeriesDenominatorInverse_reciprocal (p α β Y : K) (hp : p ≠ 0) (hY : Y ≠ 0) :
    rescale (p * Y ^ 2) (uSeriesDenominatorInverse p α β (p * Y)⁻¹) =
      uSeriesDenominatorInverse p α β Y := by
  have h : (p * Y ^ 2) * (p * (p * Y)⁻¹ ^ 2) = 1 := by field_simp
  have hquad : (p * Y ^ 2) ^ 2 * (p ^ 2 * (p * Y)⁻¹ ^ 2) = p ^ 2 * Y ^ 2 := by
    field_simp
  have hα : (p * Y ^ 2) * (α ^ 2 * (p * (p * Y)⁻¹ ^ 2)) = α ^ 2 := by
    linear_combination α ^ 2 * h
  have hβ : (p * Y ^ 2) * (β ^ 2 * (p * (p * Y)⁻¹ ^ 2)) = β ^ 2 := by
    linear_combination β ^ 2 * h
  simp only [uSeriesDenominatorInverse, map_mul, rescale_geometricSeries,
    rescale_geometricSquareSeries, hquad, hα, hβ]
  rw [mul_comm (p * Y ^ 2) (α ^ 2), mul_comm (p * Y ^ 2) (β ^ 2)]
  ac_rfl

theorem uEvenSeries_reciprocal (p α β Y : K) (hp : p ≠ 0) (hY : Y ≠ 0) :
    rescale (p * Y ^ 2) (uEvenSeries p α β (p * Y)⁻¹) = uEvenSeries p α β Y := by
  have h₁ : (p * Y ^ 2) * (p * (p * Y)⁻¹ ^ 2) = 1 := by field_simp
  have hY' : (p * Y ^ 2) * (p * Y)⁻¹ = Y := by field_simp
  have htrace : (p * Y ^ 2) * ((α + β) ^ 2 * (p * Y)⁻¹) = (α + β) ^ 2 * Y := by
    linear_combination (α + β) ^ 2 * hY'
  have hpY : (p * Y ^ 2) * (p * (p * Y)⁻¹) = p * Y := by
    linear_combination p * hY'
  simp only [uEvenSeries, map_mul, map_add, map_sub, map_one, rescale_linearSeries,
    uSeriesDenominatorInverse_reciprocal _ _ _ _ hp hY, mul_one, h₁, hY', htrace, hpY]
  rw [mul_comm (1 + linearSeries (p * Y ^ 2)) (1 + linearSeries 1)]

theorem uOddSeries_reciprocal (p α β Y : K) (hp : p ≠ 0) (hY : Y ≠ 0) :
    rescale (p * Y ^ 2) (uOddSeries p α β (p * Y)⁻¹) = uOddSeries p α β Y := by
  have h : (p * Y ^ 2) * (p * (p * Y)⁻¹ ^ 2) = 1 := by field_simp
  simp only [uOddSeries, map_mul, map_sub, map_one, rescale_constant, rescale_linearSeries,
    uSeriesDenominatorInverse_reciprocal _ _ _ _ hp hY, mul_one, h]
  rw [mul_comm (linearSeries (p * Y ^ 2)) (linearSeries 1)]

/-- The coefficient \(U_{p,k}(Y)\), with the first index in the even or odd
generating function obtained by dividing \(k\) by two. -/
noncomputable def uCoeff (p α β Y : K) (k : ℕ) : K :=
  coeff (k / 2) (if Even k then uEvenSeries p α β Y else uOddSeries p α β Y)

/-- The local coefficient equality underlying (2.11). -/
theorem uCoeff_reciprocal (p α β Y : K) (hp : p ≠ 0) (hY : Y ≠ 0) (k : ℕ) :
    uCoeff p α β Y k = (p * Y ^ 2) ^ (k / 2) * uCoeff p α β (p * Y)⁻¹ k := by
  unfold uCoeff
  split_ifs
  · have h := congrArg (coeff (k / 2)) (uEvenSeries_reciprocal p α β Y hp hY).symm
    simpa only [coeff_rescale] using h
  · have h := congrArg (coeff (k / 2)) (uOddSeries_reciprocal p α β Y hp hY).symm
    simpa only [coeff_rescale] using h

end Coefficients

section EulerProducts

open PowerSeries

private theorem natProduct_cpow (S : Finset ℕ) (j : ℕ → ℕ) (t : ℂ) :
    ((↑(∏ p ∈ S, p ^ j p) : ℂ) ^ t) = ∏ p ∈ S, (p : ℂ) ^ (t * j p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih, Nat.cast_pow, mul_comm t (j p : ℂ),
      Complex.natCast_cpow_natCast_mul]

theorem correctionCoeff_cpow (p q α β γ s : ℂ) (hp : p ≠ 0) (j : ℕ) :
    coeff j (correctionSeries q α β γ (p ^ ((1 / 2 : ℂ) - s))) =
      p ^ ((2 * (1 - 2 * s)) * j) *
        coeff j (correctionSeries q α β γ (p ^ ((1 / 2 : ℂ) - (1 - s)))) := by
  have hu : p ^ ((1 / 2 : ℂ) - s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  have hf : (p ^ ((1 / 2 : ℂ) - s))⁻¹ = p ^ ((1 / 2 : ℂ) - (1 - s)) := by
    rw [← Complex.cpow_neg]
    congr 1
    ring
  have hpow : (p ^ ((1 / 2 : ℂ) - s)) ^ (4 * j) =
      p ^ ((2 * (1 - 2 * s)) * j) := by
    rw [← Complex.cpow_mul_nat]
    congr 1
    push_cast
    ring
  rw [correctionCoeff_reciprocal _ _ _ _ _ hu, hf, hpow]

/-- Equation (2.3) for a finite Euler product with the factorization
\(m = \prod_{p\in S}p^{j_p}\) and the indicated local parameters. -/
theorem correctionProduct_functionalEquation (S : Finset ℕ)
    (q α β γ : ℕ → ℂ) (j : ℕ → ℕ) (s : ℂ) (hp : ∀ p ∈ S, p ≠ 0) :
    (∏ p ∈ S, coeff (j p) (correctionSeries (q p) (α p) (β p) (γ p)
      ((p : ℂ) ^ ((1 / 2 : ℂ) - s)))) =
    (↑(∏ p ∈ S, p ^ j p) : ℂ) ^ (2 * (1 - 2 * s)) *
      (∏ p ∈ S, coeff (j p) (correctionSeries (q p) (α p) (β p) (γ p)
        ((p : ℂ) ^ ((1 / 2 : ℂ) - (1 - s))))) := by
  classical
  rw [natProduct_cpow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp'
  exact correctionCoeff_cpow _ _ _ _ _ _ (Nat.cast_ne_zero.mpr (hp p hp')) _

theorem uCoeff_cpow (p α β e w : ℂ) (hp : p ≠ 0) (he : e ^ 2 = 1) (k : ℕ) :
    uCoeff p α β (e * p ^ (-w)) k =
      p ^ ((1 - 2 * w) * ((k / 2 : ℕ) : ℂ)) *
        uCoeff p α β (e * p ^ (-(1 - w))) k := by
  have he' : e ≠ 0 := by
    intro h
    simp [h] at he
  have hY : e * p ^ (-w) ≠ 0 := mul_ne_zero he'
    (Complex.cpow_ne_zero_iff.mpr (Or.inl hp))
  have hY_inv : (p * (e * p ^ (-w)))⁻¹ = e * p ^ (-(1 - w)) := by
    have h : p * (e * p ^ (-w)) = e * p ^ (1 - w) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hp, Complex.cpow_one]
      ring
    have hv : p ^ (1 - w) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
    rw [h, Complex.cpow_neg]
    field_simp
    rw [he]
  have hpow : p * (e * p ^ (-w)) ^ 2 = p ^ (1 - 2 * w) := by
    rw [mul_pow, he, one_mul, ← Complex.cpow_mul_nat]
    have h : 1 - 2 * w = 1 + (-w) * ((2 : ℕ) : ℂ) := by
      norm_num
      ring
    rw [h, Complex.cpow_add _ _ hp, Complex.cpow_one]
  rw [uCoeff_reciprocal _ _ _ _ hp hY, hY_inv, hpow, ← Complex.cpow_mul_nat]

/-- Equation (2.11) for a finite Euler product with
\(n_1 = \prod_{p\in S}p^{\lfloor k_p/2\rfloor}\) and signs \(e_p=\pm1\). -/
theorem uProduct_functionalEquation (S : Finset ℕ)
    (α β e : ℕ → ℂ) (k : ℕ → ℕ) (w : ℂ)
    (hp : ∀ p ∈ S, p ≠ 0) (he : ∀ p ∈ S, e p ^ 2 = 1) :
    (∏ p ∈ S, uCoeff (p : ℂ) (α p) (β p) (e p * (p : ℂ) ^ (-w)) (k p)) =
    (↑(∏ p ∈ S, p ^ (k p / 2)) : ℂ) ^ (1 - 2 * w) *
      (∏ p ∈ S, uCoeff (p : ℂ) (α p) (β p) (e p * (p : ℂ) ^ (-(1 - w))) (k p)) := by
  classical
  rw [natProduct_cpow S (fun p => k p / 2), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp'
  exact uCoeff_cpow _ _ _ _ _ (Nat.cast_ne_zero.mpr (hp p hp')) (he p hp') _

end EulerProducts

section Reflections

noncomputable section

/-- The folded reflection corresponding to \(\sigma_1\sigma_3\) in (2.4). -/
def reflectA (P : ℂ × ℂ) : ℂ × ℂ :=
  (1 - P.1, P.2 + 2 * P.1 - 1)

/-- The folded reflection corresponding to \(\sigma_2\) in (2.4). -/
def reflectB (P : ℂ × ℂ) : ℂ × ℂ :=
  (P.1 + P.2 - 1 / 2, 1 - P.2)

def reflect₁ (P : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (-P.1, P.2.1 + P.1, P.2.2)

def reflect₂ (P : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (P.1 + P.2.1, -P.2.1, P.2.2 + P.2.1)

def reflect₃ (P : ℂ × ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (P.1, P.2.1 + P.2.2, -P.2.2)

/-- The plane \(s_1=s_3\) embedded in the centered \(A_3\) coordinates. -/
def diagonalPlane (P : ℂ × ℂ) : ℂ × ℂ × ℂ :=
  (P.1 - 1 / 2, P.2 - 1 / 2, P.1 - 1 / 2)

theorem fold_reflect₁_reflect₃ (P : ℂ × ℂ) :
    reflect₁ (reflect₃ (diagonalPlane P)) = diagonalPlane (reflectA P) := by
  simp only [reflect₁, reflect₃, diagonalPlane, reflectA, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem fold_reflect₂ (P : ℂ × ℂ) :
    reflect₂ (diagonalPlane P) = diagonalPlane (reflectB P) := by
  simp only [reflect₂, diagonalPlane, reflectB, Prod.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

def polarCoordinate (P : ℂ × ℂ) : ℂ := 2 * P.1 + P.2 - 1

/-- Coordinates \((v-\tfrac12,w-\tfrac12)\) of §2.1. -/
def foldedCoordinates (P : ℂ × ℂ) : ℂ × ℂ :=
  (polarCoordinate P - 1 / 2, P.2 - 1 / 2)

theorem foldedCoordinates_A (P : ℂ × ℂ) :
    foldedCoordinates (reflectA P) = (foldedCoordinates P).swap := by
  simp only [foldedCoordinates, polarCoordinate, reflectA, Prod.swap, Prod.mk.injEq]
  constructor <;> ring

theorem foldedCoordinates_B (P : ℂ × ℂ) :
    foldedCoordinates (reflectB P) = ((foldedCoordinates P).1, -(foldedCoordinates P).2) := by
  simp only [foldedCoordinates, polarCoordinate, reflectB, Prod.mk.injEq]
  constructor <;> ring

def foldedCoordinatesEquiv : (ℂ × ℂ) ≃ (ℂ × ℂ) where
  toFun := foldedCoordinates
  invFun P := ((P.1 - P.2) / 2 + 1 / 2, P.2 + 1 / 2)
  left_inv P := by
    rcases P with ⟨s, w⟩
    simp only [foldedCoordinates, polarCoordinate, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩
  right_inv P := by
    rcases P with ⟨v, w⟩
    simp only [foldedCoordinates, polarCoordinate, Prod.mk.injEq]
    exact ⟨by ring, by ring⟩

def signedValue (negative : Bool) (x : ℂ) : ℂ := if negative then -x else x

/-- The eight signed permutations of two coordinates. -/
def signedPermutation (flags : Bool × Bool × Bool) (P : ℂ × ℂ) : ℂ × ℂ :=
  let Q := if flags.1 then P.swap else P
  (signedValue flags.2.1 Q.1, signedValue flags.2.2 Q.2)

def centeredWord : List Bool → (ℂ × ℂ) → (ℂ × ℂ)
  | [], P => P
  | true :: word, P => (centeredWord word P).swap
  | false :: word, P => ((centeredWord word P).1, -(centeredWord word P).2)

theorem centeredWord_signed (word : List Bool) :
    ∃ flags, centeredWord word = signedPermutation flags := by
  induction word with
  | nil => exact ⟨(false, false, false), rfl⟩
  | cons a word ih =>
    obtain ⟨⟨sw, negX, negY⟩, h⟩ := ih
    cases a with
    | false =>
      refine ⟨(sw, negX, !negY), ?_⟩
      funext P
      cases negY <;> simp [centeredWord, h, signedPermutation, signedValue]
    | true =>
      refine ⟨(!sw, negY, negX), ?_⟩
      funext P
      cases sw <;> (simp only [centeredWord, h]; rfl)

theorem signedPermutation_generated (flags : Bool × Bool × Bool) :
    ∃ word, centeredWord word = signedPermutation flags := by
  obtain ⟨sw, negX, negY⟩ := flags
  cases sw <;> cases negX <;> cases negY
  · exact ⟨[], rfl⟩
  · exact ⟨[false], rfl⟩
  · exact ⟨[true, false, true], rfl⟩
  · exact ⟨[false, true, false, true], rfl⟩
  · exact ⟨[true], rfl⟩
  · exact ⟨[false, true], rfl⟩
  · exact ⟨[true, false], rfl⟩
  · exact ⟨[false, true, false], rfl⟩

theorem signedPermutation_injective : Function.Injective signedPermutation := by
  rintro ⟨s, x, y⟩ ⟨s', x', y'⟩ h
  have he := congrFun h ((1 : ℂ), (2 : ℂ))
  cases s <;> cases x <;> cases y <;> cases s' <;> cases x' <;> cases y' <;>
    first | rfl | (exfalso; norm_num [signedPermutation, signedValue, Prod.swap, Prod.mk.injEq] at he)

/-- There are exactly eight transformations generated by the folded reflections. -/
theorem centeredWord_card : (Set.range centeredWord).ncard = 8 := by
  have h : Set.range centeredWord = Set.range signedPermutation := by
    ext f
    constructor
    · rintro ⟨w, rfl⟩
      obtain ⟨flags, h⟩ := centeredWord_signed w
      exact ⟨flags, h.symm⟩
    · rintro ⟨flags, rfl⟩
      exact signedPermutation_generated flags
  rw [h, Set.ncard_range_of_injective signedPermutation_injective]
  simp [Nat.card_eq_fintype_card]

/-- The factor used to remove the four potential polar hyperplanes in Lemma 2.1. -/
def polarFactor (P : ℂ × ℂ) : ℂ :=
  P.2 * (1 - P.2) * polarCoordinate P * (1 - polarCoordinate P)

theorem polarFactor_A (P : ℂ × ℂ) : polarFactor (reflectA P) = polarFactor P := by
  unfold polarFactor polarCoordinate reflectA
  dsimp
  ring

theorem polarFactor_B (P : ℂ × ℂ) : polarFactor (reflectB P) = polarFactor P := by
  unfold polarFactor polarCoordinate reflectB
  dsimp
  ring

end

end Reflections

end AbcLFunctions.LocalFactors
