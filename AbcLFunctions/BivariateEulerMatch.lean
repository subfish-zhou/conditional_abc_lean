import AbcLFunctions.DirichletRearrangement
import Mathlib.RingTheory.PowerSeries.Expand

/-! The two coefficient extractions at a good prime in §2. -/

open scoped Polynomial
open PowerSeries

namespace AbcLFunctions.BivariateEulerMatch

noncomputable section

private def linear {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.C a * PowerSeries.X

private def geometric {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun n => a ^ n

private theorem map_linear {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) :
    PowerSeries.map f (linear a) = linear (f a) := by
  simp [linear, PowerSeries.map_C, PowerSeries.map_X]

private theorem map_geometric {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) :
    PowerSeries.map f (geometric a) = geometric (f a) := by
  ext k
  simp [geometric, PowerSeries.coeff_map]

private theorem geometric_cancel {R : Type*} [CommRing R] (a : R) :
    (1 - linear a) * geometric a = 1 := by
  ext n
  simp only [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    simp [geometric, linear, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [linear, mul_assoc, PowerSeries.coeff_C_mul]
    have h : PowerSeries.coeff (n + 1) (PowerSeries.X * geometric a) =
        PowerSeries.coeff n (geometric a) := by
      simpa only [pow_one] using PowerSeries.coeff_X_pow_mul (geometric a) 1 n
    rw [h]
    simp [geometric, pow_succ']

private def squareExpand {R : Type*} [CommRing R] :
    PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.expand 2 (by decide)

private def geometricSquare {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  PowerSeries.mk fun k => if 2 ∣ k then a ^ (k / 2) else 0

private theorem geometricSquare_eq_expand {R : Type*} [CommRing R] (a : R) :
    geometricSquare a = squareExpand (geometric a) := by
  ext n
  simp [geometricSquare, squareExpand, PowerSeries.coeff_expand, geometric]

private theorem squareExpand_linear {R : Type*} [CommRing R] (a : R) :
    squareExpand (linear a) = PowerSeries.C a * PowerSeries.X ^ 2 := by
  simp [squareExpand, linear, PowerSeries.expand_C]

private def rowDenominator (p α β : ℂ) : PowerSeries ℂ[X] :=
  let C := Polynomial.C (R := ℂ)
  let Y := Polynomial.X (R := ℂ)
  geometricSquare (C p ^ 2 * Y ^ 2) * geometric (C α ^ 2) * geometric (C β ^ 2) *
    geometric (C α ^ 2 * (C p * Y ^ 2)) * geometric (C β ^ 2 * (C p * Y ^ 2))

private def rowEven (p α β : ℂ) : PowerSeries ℂ[X] :=
  let C := Polynomial.C (R := ℂ)
  let Y := Polynomial.X (R := ℂ)
  ((1 + linear 1) * (1 + linear (C p * Y ^ 2)) * (1 + linear Y) -
    linear ((C α + C β) ^ 2 * Y) * (1 + linear (C p * Y))) * rowDenominator p α β

private def rowOdd (p α β : ℂ) : PowerSeries ℂ[X] :=
  let C := Polynomial.C (R := ℂ)
  let Y := Polynomial.X (R := ℂ)
  PowerSeries.C (C α + C β) * (1 - linear 1 * linear (C p * Y ^ 2)) *
    rowDenominator p α β

private theorem row_coefficient (p α β : ℂ) (k : ℕ) :
    DirichletSide.uPolynomial p α β k =
      PowerSeries.coeff (k / 2) (if Even k then rowEven p α β else rowOdd p α β) := rfl

private abbrev Bivariate := PowerSeries (PowerSeries ℂ)

private def transposeFun (f : Bivariate) : Bivariate :=
  PowerSeries.mk fun j => PowerSeries.mk fun i =>
    PowerSeries.coeff j (PowerSeries.coeff i f)

@[simp] private theorem coeff_transposeFun (f : Bivariate) (i j : ℕ) :
    PowerSeries.coeff i (PowerSeries.coeff j (transposeFun f)) =
      PowerSeries.coeff j (PowerSeries.coeff i f) := by
  simp [transposeFun]

private def transpose : Bivariate →+* Bivariate where
  toFun := transposeFun
  map_zero' := by ext i j; simp
  map_one' := by
    ext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp only [coeff_transposeFun, PowerSeries.coeff_one, hi, hj, ite_true, ite_false, map_zero]
  map_add' f g := by ext i j; simp
  map_mul' f g := by
    ext i j
    simp only [coeff_transposeFun, PowerSeries.coeff_mul, map_sum]
    exact Finset.sum_comm

private def doubleC : ℂ →+* Bivariate :=
  PowerSeries.C.comp PowerSeries.C

@[simp] private theorem transpose_X : transpose PowerSeries.X =
    PowerSeries.C (PowerSeries.X (R := ℂ)) := by
  change transposeFun (PowerSeries.X (R := PowerSeries ℂ)) = _
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 1 <;>
    simp only [coeff_transposeFun, PowerSeries.coeff_X, PowerSeries.coeff_C,
      hi, hj, ite_true, ite_false, map_zero, PowerSeries.coeff_one]

@[simp] private theorem transpose_C_X :
    transpose (PowerSeries.C (PowerSeries.X (R := ℂ))) = PowerSeries.X := by
  change transposeFun (PowerSeries.C (PowerSeries.X (R := ℂ))) = _
  ext i j
  by_cases hi : i = 1 <;> by_cases hj : j = 0 <;>
    simp only [coeff_transposeFun, PowerSeries.coeff_X, PowerSeries.coeff_C,
      hi, hj, ite_true, ite_false, map_zero, PowerSeries.coeff_one]

@[simp] private theorem transpose_doubleC (a : ℂ) : transpose (doubleC a) = doubleC a := by
  change transposeFun (doubleC a) = _
  ext i j
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
    simp only [coeff_transposeFun, doubleC, RingHom.comp_apply, PowerSeries.coeff_C,
      hi, hj, ite_true, ite_false, map_zero]

private def liftPolynomial : PowerSeries ℂ[X] →+* Bivariate :=
  PowerSeries.map Polynomial.coeToPowerSeries.ringHom

private def Xb : Bivariate := PowerSeries.X

private def Yb : Bivariate := PowerSeries.C (PowerSeries.X (R := ℂ))

private def fold (e o : Bivariate) : Bivariate :=
  squareExpand e + Xb * squareExpand o

private theorem coeff_shift (s : Bivariate) (n : ℕ) :
    PowerSeries.coeff (n + 1) (Xb * s) = PowerSeries.coeff n s := by
  simpa only [Xb, pow_one] using PowerSeries.coeff_X_pow_mul s 1 n

private theorem coeff_fold (e o : Bivariate) (k : ℕ) :
    PowerSeries.coeff k (fold e o) =
      if Even k then PowerSeries.coeff (k / 2) e else PowerSeries.coeff (k / 2) o := by
  rcases Nat.even_or_odd k with h | h
  · obtain ⟨n, rfl⟩ := even_iff_two_dvd.mp h
    have hmod : Even (2 * n) := even_iff_two_dvd.mpr (dvd_mul_right ..)
    have hzero : PowerSeries.coeff (2 * n) (Xb * squareExpand o) = 0 := by
      cases n with
      | zero => simp [Xb, PowerSeries.coeff_zero_eq_constantCoeff]
      | succ n =>
        have hin : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
        rw [hin, coeff_shift]
        exact PowerSeries.coeff_expand_of_not_dvd 2 (by decide) o (by omega)
    rw [fold, map_add, hzero, add_zero, ite_eq_left hmod]
    simp [squareExpand]
  · obtain ⟨n, rfl⟩ := h
    have hmod : ¬Even (2 * n + 1) := by
      rw [even_iff_two_dvd]
      omega
    have hzero : PowerSeries.coeff (2 * n + 1) (squareExpand e) = 0 :=
      PowerSeries.coeff_expand_of_not_dvd 2 (by decide) e (by omega)
    rw [fold, map_add, hzero, zero_add, coeff_shift, ite_eq_right hmod]
    rw [show (2 * n + 1) / 2 = n by omega]
    exact PowerSeries.coeff_expand_mul 2 (by decide) o n

private def rowEvenNumerator {R : Type*} [CommRing R] (p trace x y : R) : R :=
  (1 + x ^ 2) * (1 + p * x ^ 2 * y ^ 2) * (1 + x ^ 2 * y) -
    trace ^ 2 * x ^ 2 * y * (1 + p * x ^ 2 * y)

private def rowOddNumerator {R : Type*} [CommRing R] (p trace x y : R) : R :=
  trace * (1 - p * x ^ 4 * y ^ 2)

private def columnEvenNumerator {R : Type*} [CommRing R] (p trace x y : R) : R :=
  (1 + p * x ^ 2 * y ^ 2) * (1 + x ^ 2 * y ^ 2) -
    trace * x * (1 + p * x ^ 2) * y ^ 2

private def columnOddNumerator {R : Type*} [CommRing R] (p x y : R) : R :=
  1 + p * x ^ 2 * y ^ 2

private theorem crossMultiply {R : Type*} [CommRing R] (p α β x y : R)
    (hSatake : α * β = 1) :
    rowEvenNumerator p (α + β) x y * (1 + y) +
      x * rowOddNumerator p (α + β) x y * (1 - y ^ 2) =
    columnEvenNumerator p (α + β) x y * ((1 + α * x) * (1 + β * x)) +
      y * columnOddNumerator p x y * ((1 - α ^ 2 * x ^ 2) * (1 - β ^ 2 * x ^ 2)) := by
  have hplus : (1 + α * x) * (1 + β * x) = 1 + (α + β) * x + x ^ 2 := by
    linear_combination x ^ 2 * hSatake
  have hminus : (1 - α ^ 2 * x ^ 2) * (1 - β ^ 2 * x ^ 2) =
      (1 + x ^ 2) ^ 2 - (α + β) ^ 2 * x ^ 2 := by
    linear_combination ((α * β + 1) * x ^ 4 + 2 * x ^ 2) * hSatake
  rw [hplus, hminus]
  generalize α + β = trace
  unfold rowEvenNumerator rowOddNumerator columnEvenNumerator columnOddNumerator
  ring

private def scalar (a : ℂ) : PowerSeries ℂ := PowerSeries.C a

private def geo₂ {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  squareExpand (geometric a)

private def geo₄ {R : Type*} [CommRing R] (a : R) : PowerSeries R :=
  squareExpand (geo₂ a)

private theorem squareExpand_geometric {R : Type*} [CommRing R] (a : R) :
    squareExpand (geometric a) = geo₂ a := rfl

private theorem squareExpand_geo₂ {R : Type*} [CommRing R] (a : R) :
    squareExpand (geo₂ a) = geo₄ a := rfl

private theorem squareExpand_C {R : Type*} [CommRing R] (a : R) :
    squareExpand (PowerSeries.C a) = PowerSeries.C a :=
  PowerSeries.expand_C 2 (by decide) a

private theorem geo₂_cancel {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X ^ 2) * geo₂ a = 1 := by
  have h := congrArg squareExpand (geometric_cancel a)
  simpa only [map_mul, map_sub, map_one, squareExpand_linear, geo₂] using h

private theorem geo₄_cancel {R : Type*} [CommRing R] (a : R) :
    (1 - PowerSeries.C a * PowerSeries.X ^ 4) * geo₄ a = 1 := by
  have h := congrArg squareExpand (geo₂_cancel a)
  have hX : squareExpand (PowerSeries.X (R := R)) = PowerSeries.X ^ 2 :=
    PowerSeries.expand_X 2 (by decide)
  simpa only [map_mul, map_sub, map_one, map_pow, squareExpand_C, hX, ← pow_mul,
    squareExpand_geo₂] using h

private theorem inverse_unique {R : Type*} [CommRing R] {a f g : R}
    (hf : a * f = 1) (hg : a * g = 1) : f = g := by
  calc
    f = f * (a * g) := by rw [hg, mul_one]
    _ = (a * f) * g := by ac_rfl
    _ = g := by rw [hf, one_mul]

private theorem factor_inverse {R : Type*} [CommRing R] {a f g : R}
    (hf : (1 - a) * f = 1) (hg : (1 - a ^ 2) * g = 1) : f = (1 + a) * g := by
  apply inverse_unique hf
  rw [← mul_assoc, show (1 - a) * (1 + a) = 1 - a ^ 2 by ring, hg]

private def rowXDen (α β : ℂ) : Bivariate :=
  geo₂ (scalar α ^ 2) * geo₂ (scalar β ^ 2)

private def rowYDen : Bivariate := PowerSeries.C (geometric (1 : ℂ))

private def rowMixed (p α β : ℂ) : Bivariate :=
  geo₄ (scalar p ^ 2 * PowerSeries.X ^ 2) *
    geo₂ (scalar α ^ 2 * (scalar p * PowerSeries.X ^ 2)) *
    geo₂ (scalar β ^ 2 * (scalar p * PowerSeries.X ^ 2))

private def rowSeries (p α β : ℂ) : Bivariate :=
  squareExpand (liftPolynomial (rowEven p α β)) * rowYDen +
    Xb * squareExpand (liftPolynomial (rowOdd p α β))

private theorem map_geometricSquare {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a : R) :
    PowerSeries.map f (geometricSquare a) = geo₂ (f a) := by
  rw [geometricSquare_eq_expand]
  simp [squareExpand, geo₂, map_geometric]

set_option linter.unusedSimpArgs false in
private theorem rowSeries_formula (p α β : ℂ) :
    rowSeries p α β =
      (rowEvenNumerator (doubleC p) (doubleC α + doubleC β) Xb Yb * rowYDen +
        Xb * rowOddNumerator (doubleC p) (doubleC α + doubleC β) Xb Yb) *
      rowXDen α β * rowMixed p α β := by
  unfold rowSeries rowEven rowOdd rowDenominator
  change squareExpand (PowerSeries.map _ _) * _ + _ * squareExpand (PowerSeries.map _ _) = _
  simp only [map_mul, map_add, map_sub, map_pow, map_one,
    map_linear, map_geometric, PowerSeries.map_C, squareExpand_linear,
    map_geometricSquare, squareExpand_C, squareExpand_geometric, squareExpand_geo₂,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X,
    rowXDen, rowMixed, rowEvenNumerator, rowOddNumerator, doubleC, RingHom.comp_apply,
    scalar, Xb, Yb]
  ring

private theorem coeff_scaledFold (e o : Bivariate) (g : PowerSeries ℂ) (k : ℕ) :
    PowerSeries.coeff k
      (squareExpand e * PowerSeries.C g + Xb * squareExpand o) =
      if Even k then PowerSeries.coeff (k / 2) e * g
        else PowerSeries.coeff (k / 2) o := by
  have h : squareExpand e * PowerSeries.C g = squareExpand (e * PowerSeries.C g) := by
    rw [map_mul, squareExpand_C]
  rw [h, ← fold, coeff_fold]
  by_cases hk : Even k <;> simp [hk, PowerSeries.coeff_mul_C]

/-- The row of (2.10) at p to the kth power, including its degree-one Euler factor. -/
def rowCoefficients (p α β : ℂ) (k : ℕ) : PowerSeries ℂ :=
  if Even k then
    (DirichletSide.uPolynomial p α β k : PowerSeries ℂ) * geometric 1
  else (DirichletSide.uPolynomial p α β k : PowerSeries ℂ)

private theorem coeff_rowSeries (p α β : ℂ) (k : ℕ) :
    PowerSeries.coeff k (rowSeries p α β) = rowCoefficients p α β k := by
  rw [rowSeries, rowYDen, coeff_scaledFold, rowCoefficients, row_coefficient]
  by_cases h : Even k <;>
    simp [h, liftPolynomial, PowerSeries.coeff_map]

private def correctionGen (p α β γ : ℂ) : PowerSeries ℂ[X] :=
  let C := Polynomial.C (R := ℂ)
  let X := Polynomial.X (R := ℂ)
  ((1 + linear (C p * X ^ 2)) * (1 + linear ((C γ * X) ^ 2)) -
    linear (C γ * (C α + C β) * X * (1 + C p * X ^ 2))) *
    (geometric 1 * geometric (C α ^ 2 * (C p * X ^ 2)) *
      geometric (C β ^ 2 * (C p * X ^ 2)) * geometric (C p ^ 2 * X ^ 4))

/-- The correction polynomial in (2.9), after setting (u=\sqrt p X). -/
def correctionPolynomial (p α β γ : ℂ) (j : ℕ) : ℂ[X] :=
  PowerSeries.coeff j (correctionGen p α β γ)

@[simp] theorem correctionPolynomial_zero (p α β γ : ℂ) :
    correctionPolynomial p α β γ 0 = 1 := by
  simp [correctionPolynomial, correctionGen, linear, geometric,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- Specializing the column polynomial gives the coefficient of (2.2) with its stated
normalization. -/
theorem eval_correctionPolynomial (p q α β γ x : ℂ) (hq : q ≠ 0)
    (hq2 : q ^ 2 = p) (j : ℕ) :
    (correctionPolynomial p α β γ j).eval x =
      PowerSeries.coeff j (LocalFactors.correctionSeries q α β γ (q * x)) := by
  let f := Polynomial.evalRingHom x
  have hC (a : ℂ) : f (Polynomial.C a) = a := Polynomial.eval_C
  have hX : f Polynomial.X = x := Polynomial.eval_X
  unfold correctionPolynomial
  change f (PowerSeries.coeff j _) = _
  rw [← PowerSeries.coeff_map]
  congr 1
  simp only [correctionGen, map_mul, map_add, map_sub, map_one, map_pow, map_linear,
    map_geometric, hC, hX]
  unfold LocalFactors.correctionSeries
  have h₁ : (q * x) ^ 2 = p * x ^ 2 := by rw [mul_pow, hq2]
  have h₂ : (q * x) ^ 4 = p ^ 2 * x ^ 4 := by
    calc
      (q * x) ^ 4 = ((q * x) ^ 2) ^ 2 := by ring
      _ = p ^ 2 * x ^ 4 := by rw [h₁, mul_pow, ← pow_mul]
  have h₃ : γ * (q * x) / q = γ * x := by
    field_simp
  have h₄ : γ * (α + β) * (q * x) / q = γ * (α + β) * x := by
    field_simp
  rw [h₁, h₂, h₃, h₄]
  rfl

/-- A sign twist of the local coordinate replaces the sign in (2.2). In particular
the ramified correction is fixed by negation. -/
theorem correctionPolynomial_comp (p α β γ e : ℂ) (he : e ^ 2 = 1) (j : ℕ) :
    (correctionPolynomial p α β γ j).comp (Polynomial.C e * Polynomial.X) =
      correctionPolynomial p α β (γ * e) j := by
  let f := Polynomial.compRingHom (Polynomial.C e * Polynomial.X)
  have hC (a : ℂ) : f (Polynomial.C a) = Polynomial.C a := Polynomial.C_comp
  have hX : f Polynomial.X = Polynomial.C e * Polynomial.X := Polynomial.X_comp
  change f (PowerSeries.coeff j (correctionGen p α β γ)) = _
  rw [← PowerSeries.coeff_map]
  apply congrArg (PowerSeries.coeff j)
  have h₂ : (Polynomial.C e * Polynomial.X) ^ 2 = Polynomial.X ^ 2 := by
    rw [mul_pow, ← map_pow, he, map_one, one_mul]
  have h₄ : (Polynomial.C e * Polynomial.X) ^ 4 = Polynomial.X ^ 4 := by
    calc
      _ = ((Polynomial.C e * Polynomial.X) ^ 2) ^ 2 := by ring
      _ = _ := by rw [h₂, ← pow_mul]
  have hγ : Polynomial.C γ * (Polynomial.C e * Polynomial.X) =
      Polynomial.C (γ * e) * Polynomial.X := by rw [map_mul, mul_assoc]
  have htrace : Polynomial.C γ * (Polynomial.C α + Polynomial.C β) *
        (Polynomial.C e * Polynomial.X) =
      Polynomial.C (γ * e) * (Polynomial.C α + Polynomial.C β) * Polynomial.X := by
    rw [map_mul]
    ring
  simp only [correctionGen, map_mul, map_add, map_sub, map_one, map_pow, map_linear,
    map_geometric, hC, hX, h₂, h₄, hγ, htrace]

/-- The inverse degree-two Satake polynomial at an unramified prime. -/
def columnXFactor (α β : ℂ) : PowerSeries ℂ := geometric α * geometric β

theorem coeff_columnXFactor (α β : ℂ) (k : ℕ) :
    PowerSeries.coeff k (columnXFactor α β) =
      ∑ ij ∈ Finset.antidiagonal k, α ^ ij.1 * β ^ ij.2 := by
  simp [columnXFactor, PowerSeries.coeff_mul, geometric]

private theorem rescale_geometric (e a : ℂ) :
    PowerSeries.rescale e (geometric a) = geometric (e * a) := by
  ext n
  simp [PowerSeries.coeff_rescale, geometric, mul_pow]

private theorem rescale_correction (p α β γ e : ℂ) (he : e ^ 2 = 1) (j : ℕ) :
    PowerSeries.rescale e (correctionPolynomial p α β γ j : PowerSeries ℂ) =
      (correctionPolynomial p α β (γ * e) j : PowerSeries ℂ) := by
  rw [← correctionPolynomial_comp p α β γ e he]
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.comp_C_mul_X_coeff, mul_comm]

/-- The column of (2.9) at p to the lth power, including its degree-two Euler factor. -/
def columnCoefficients (p α β : ℂ) (l : ℕ) : PowerSeries ℂ :=
  if Even l then
    (correctionPolynomial p α β 1 (l / 2) : PowerSeries ℂ) * columnXFactor α β
  else (correctionPolynomial p α β 0 (l / 2) : PowerSeries ℂ)

/-- The signed even column twists both Satake parameters. The odd column is fixed. -/
theorem rescale_columnCoefficients (p α β e : ℂ) (he : e ^ 2 = 1) (l : ℕ) :
    PowerSeries.rescale e (columnCoefficients p α β l) =
      if Even l then
        (correctionPolynomial p α β e (l / 2) : PowerSeries ℂ) *
          columnXFactor (e * α) (e * β)
      else (correctionPolynomial p α β 0 (l / 2) : PowerSeries ℂ) := by
  by_cases h : Even l <;>
    simp [columnCoefficients, h, columnXFactor, rescale_geometric, rescale_correction, he]

private def columnMixed (p α β : ℂ) : Bivariate :=
  geo₂ (scalar p ^ 2 * PowerSeries.X ^ 4) *
    geo₂ (scalar α ^ 2 * (scalar p * PowerSeries.X ^ 2)) *
    geo₂ (scalar β ^ 2 * (scalar p * PowerSeries.X ^ 2))

private def columnYDen : Bivariate := geo₂ 1

private def columnXDen (α β : ℂ) : Bivariate := PowerSeries.C (columnXFactor α β)

private def columnSeries (p α β : ℂ) : Bivariate :=
  squareExpand (liftPolynomial (correctionGen p α β 1)) * columnXDen α β +
    Xb * squareExpand (liftPolynomial (correctionGen p α β 0))

private theorem coeff_columnSeries (p α β : ℂ) (l : ℕ) :
    PowerSeries.coeff l (columnSeries p α β) = columnCoefficients p α β l := by
  rw [columnSeries, columnXDen, coeff_scaledFold, columnCoefficients]
  by_cases h : Even l <;>
    simp [h, liftPolynomial, PowerSeries.coeff_map, correctionPolynomial]

set_option linter.unusedSimpArgs false in
private theorem columnSeries_formula (p α β : ℂ) :
    columnSeries p α β =
      (columnEvenNumerator (doubleC p) (doubleC α + doubleC β) Yb Xb * columnXDen α β +
        Xb * columnOddNumerator (doubleC p) Yb Xb) *
      columnYDen * columnMixed p α β := by
  unfold columnSeries correctionGen
  change squareExpand (PowerSeries.map _ _) * _ + _ * squareExpand (PowerSeries.map _ _) = _
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_zero,
    map_linear, map_geometric, squareExpand_linear, Polynomial.coeToPowerSeries.ringHom_apply,
    squareExpand_geometric, Polynomial.coe_one, Polynomial.coe_zero, Polynomial.coe_C,
    Polynomial.coe_X, columnYDen, columnMixed,
    columnEvenNumerator, columnOddNumerator, doubleC, RingHom.comp_apply, scalar, Xb, Yb]
  ring

@[simp] private theorem transpose_Xb : transpose Xb = Yb := transpose_X

@[simp] private theorem transpose_Yb : transpose Yb = Xb := transpose_C_X

private def mixedD (p α β x y : Bivariate) : Bivariate :=
  (1 - p ^ 2 * x ^ 4 * y ^ 2) *
    (1 - α ^ 2 * p * x ^ 2 * y ^ 2) *
    (1 - β ^ 2 * p * x ^ 2 * y ^ 2)

private theorem product_inv {R : Type*} [CommRing R] {a b f g : R}
    (ha : a * f = 1) (hb : b * g = 1) : (a * b) * (f * g) = 1 := by
  calc
    _ = (a * f) * (b * g) := by ac_rfl
    _ = _ := by rw [ha, hb, mul_one]

private theorem mixed_monomial (a : PowerSeries ℂ) (n m : ℕ) :
    PowerSeries.C a * Xb ^ n * Yb ^ m =
      PowerSeries.C (a * PowerSeries.X ^ m) * PowerSeries.X ^ n := by
  rw [map_mul, map_pow]
  change PowerSeries.C a * Xb ^ n * Yb ^ m = PowerSeries.C a * Yb ^ m * Xb ^ n
  rw [mul_right_comm]

private theorem mixed_monomial_swap (a : PowerSeries ℂ) (n m : ℕ) :
    PowerSeries.C a * Yb ^ n * Xb ^ m =
      PowerSeries.C (a * PowerSeries.X ^ n) * PowerSeries.X ^ m := by
  rw [mul_right_comm]
  exact mixed_monomial a m n

private theorem doubleC_sq (p : ℂ) : doubleC p ^ 2 = PowerSeries.C (scalar p ^ 2) :=
  (map_pow (PowerSeries.C (R := PowerSeries ℂ)) (scalar p) 2).symm

private theorem doubleC_sq_mul (a p : ℂ) :
    doubleC a ^ 2 * doubleC p = PowerSeries.C (scalar a ^ 2 * scalar p) := by
  rw [doubleC_sq, map_mul]
  rfl

private theorem rowMixed_cancel (p α β : ℂ) :
    mixedD (doubleC p) (doubleC α) (doubleC β) Xb Yb * rowMixed p α β = 1 := by
  rw [mixedD, doubleC_sq_mul α p, doubleC_sq_mul β p, doubleC_sq p, rowMixed]
  simp only [mixed_monomial]
  rw [mul_assoc (scalar α ^ 2) (scalar p) (PowerSeries.X ^ 2),
    mul_assoc (scalar β ^ 2) (scalar p) (PowerSeries.X ^ 2)]
  exact product_inv (R := Bivariate)
    (product_inv (R := Bivariate) (geo₄_cancel (R := PowerSeries ℂ) _)
      (geo₂_cancel (R := PowerSeries ℂ) _)) (geo₂_cancel (R := PowerSeries ℂ) _)

private theorem columnMixed_cancel (p α β : ℂ) :
    mixedD (doubleC p) (doubleC α) (doubleC β) Yb Xb * columnMixed p α β = 1 := by
  rw [mixedD, doubleC_sq_mul α p, doubleC_sq_mul β p, doubleC_sq p, columnMixed]
  simp only [mixed_monomial_swap]
  rw [mul_assoc (scalar α ^ 2) (scalar p) (PowerSeries.X ^ 2),
    mul_assoc (scalar β ^ 2) (scalar p) (PowerSeries.X ^ 2)]
  exact product_inv (R := Bivariate)
    (product_inv (R := Bivariate) (geo₂_cancel (R := PowerSeries ℂ) _)
      (geo₂_cancel (R := PowerSeries ℂ) _)) (geo₂_cancel (R := PowerSeries ℂ) _)

set_option maxHeartbeats 800000 in
private theorem match_mixed (p α β : ℂ) :
    rowMixed p α β = transpose (columnMixed p α β) := by
  apply inverse_unique (rowMixed_cancel p α β)
  simpa only [mixedD, map_mul, map_sub, map_one, map_pow, transpose_doubleC,
    transpose_Xb, transpose_Yb] using
    congrArg transpose (columnMixed_cancel p α β)

private theorem rowY_cancel : (1 - Yb) * rowYDen = 1 := by
  have h := congrArg (PowerSeries.C (R := PowerSeries ℂ)) (geometric_cancel (1 : ℂ))
  simpa [rowYDen, Yb, linear] using h

private theorem columnY_cancel : (1 - Yb ^ 2) * transpose columnYDen = 1 := by
  have h : (1 - Xb ^ 2) * columnYDen = 1 := by
    simpa [Xb, columnYDen] using geo₂_cancel (1 : PowerSeries ℂ)
  simpa only [map_mul, map_sub, map_one, map_pow, transpose_Xb] using congrArg transpose h

private theorem rowX_cancel (α : ℂ) :
    (1 - (doubleC α * Xb) ^ 2) * geo₂ (scalar α ^ 2) = 1 := by
  rw [mul_pow, doubleC_sq]
  exact geo₂_cancel (R := PowerSeries ℂ) (scalar α ^ 2)

set_option maxHeartbeats 800000 in
private theorem columnX_cancel (α : ℂ) :
    (1 - doubleC α * Xb) * transpose (PowerSeries.C (geometric α)) = 1 := by
  have h : (1 - doubleC α * Yb) * PowerSeries.C (geometric α) = 1 := by
    simpa only [map_mul, map_sub, map_one, linear, Yb, doubleC, RingHom.comp_apply] using
      congrArg (PowerSeries.C (R := PowerSeries ℂ)) (geometric_cancel α)
  calc
    _ = transpose ((1 - doubleC α * Yb) * PowerSeries.C (geometric α)) := by
      simp only [map_mul, map_sub, map_one, transpose_doubleC, transpose_Yb]
    _ = 1 := by rw [h, map_one]

set_option maxHeartbeats 900000 in
private theorem core_match {R : Type*} [CommRing R] (p α β x y fy gy fa fb ga gb : R)
    (hSatake : α * β = 1) (hy : (1 - y) * fy = 1) (hyy : (1 - y ^ 2) * gy = 1)
    (ha : (1 - α * x) * fa = 1) (hb : (1 - β * x) * fb = 1)
    (haa : (1 - (α * x) ^ 2) * ga = 1) (hbb : (1 - (β * x) ^ 2) * gb = 1) :
    (rowEvenNumerator p (α + β) x y * fy + x * rowOddNumerator p (α + β) x y) * (ga * gb) =
      (columnEvenNumerator p (α + β) x y * (fa * fb) + y * columnOddNumerator p x y) * gy := by
  have hxx := product_inv haa hbb
  simp only [mul_pow] at hxx
  rw [factor_inverse hy hyy, factor_inverse ha haa, factor_inverse hb hbb]
  calc
    _ = (rowEvenNumerator p (α + β) x y * (1 + y) +
        x * rowOddNumerator p (α + β) x y * (1 - y ^ 2)) * gy * (ga * gb) := by
      linear_combination -(x * rowOddNumerator p (α + β) x y * (ga * gb)) * hyy
    _ = (columnEvenNumerator p (α + β) x y * ((1 + α * x) * (1 + β * x)) +
        y * columnOddNumerator p x y * ((1 - α ^ 2 * x ^ 2) * (1 - β ^ 2 * x ^ 2))) *
          gy * (ga * gb) := by rw [crossMultiply _ _ _ _ _ hSatake]
    _ = _ := by linear_combination (y * columnOddNumerator p x y * gy) * hxx

private theorem transpose_columnEvenNumerator (p a b : ℂ) :
    transpose (columnEvenNumerator (doubleC p) (doubleC a + doubleC b) Yb Xb) =
      columnEvenNumerator (doubleC p) (doubleC a + doubleC b) Xb Yb := by
  simp [columnEvenNumerator]

private theorem transpose_columnOddNumerator (p : ℂ) :
    transpose (columnOddNumerator (doubleC p) Yb Xb) =
      columnOddNumerator (doubleC p) Xb Yb := by
  simp [columnOddNumerator]

private theorem series_match (p α β : ℂ) (hSatake : α * β = 1) :
    rowSeries p α β = transpose (columnSeries p α β) := by
  rw [rowSeries_formula, columnSeries_formula]
  simp only [map_add, map_mul, transpose_Xb, transpose_columnEvenNumerator,
    transpose_columnOddNumerator, ← match_mixed]
  apply congrArg (· * rowMixed p α β)
  have h : doubleC α * doubleC β = 1 := by rw [← map_mul, hSatake, map_one]
  simpa only [rowXDen, columnXDen, columnXFactor, map_mul] using
    core_match (doubleC p) (doubleC α) (doubleC β) Xb Yb rowYDen (transpose columnYDen)
      (transpose (PowerSeries.C (geometric α))) (transpose (PowerSeries.C (geometric β)))
      (geo₂ (scalar α ^ 2)) (geo₂ (scalar β ^ 2)) h rowY_cancel columnY_cancel
      (columnX_cancel α) (columnX_cancel β) (rowX_cancel α) (rowX_cancel β)

/-- The coefficient of the same prime powers is identical in the two expansions. -/
theorem local_bivariate_coefficients (p α β : ℂ) (hSatake : α * β = 1) (k l : ℕ) :
    PowerSeries.coeff l (rowCoefficients p α β k) =
      PowerSeries.coeff k (columnCoefficients p α β l) := by
  rw [← coeff_rowSeries, ← coeff_columnSeries, series_match _ _ _ hSatake]
  change PowerSeries.coeff l (PowerSeries.coeff k (transposeFun (columnSeries p α β))) = _
  exact coeff_transposeFun _ l k

/-- The mixed coefficient array has the normalized constant term. -/
theorem coeff_rowCoefficients_zero_zero (p α β : ℂ) :
    PowerSeries.coeff 0 (rowCoefficients p α β 0) = 1 := by
  simp [rowCoefficients, row_coefficient, rowEven, rowDenominator, geometric, geometricSquare,
    linear, PowerSeries.coeff_zero_eq_constantCoeff]

end

end AbcLFunctions.BivariateEulerMatch
