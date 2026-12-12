import AbcLFunctions.ActualRankinSelberg
import Mathlib.Data.Nat.Factorization.Induction

/-! The weight-3/2 Hecke eigenrelation and the Waldspurger comparison in §3.4. -/

namespace AbcLFunctions.RankinSelberg
open Complex
noncomputable section

/-- Restriction of the Fourier-coefficient action of T(p²) to the
indices D m². At p ∤ m the previous coefficient is absent, including
when p divides a fundamental discriminant exactly once. -/
structure HalfIntegralHeckeRows {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) (D : ℕ) (b : ℕ → ℂ) : Prop where
  first : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → ∀ m, ¬ p ∣ m →
    b (D*(p*m)^2) = ((Real.sqrt p : ℂ)*(P.alpha E p+P.beta E p)-jacobiSym d p)*b (D*m^2)
  next : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → ∀ m,
    b (D*(p^2*m)^2) = (Real.sqrt p : ℂ)*(P.alpha E p+P.beta E p)*b (D*(p*m)^2)
      - (p:ℂ)*b (D*m^2)

/-- The usual Fourier-coefficient formula for the eigenvalue of T(p²)
gives both rows. Away from 2N the negative discriminant has valuation
zero or one and its quadratic symbol agrees with that of d. -/
theorem halfIntegralHeckeRows_of_eigenrelation {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) (d : ℤ) (D : ℕ) (b : ℕ → ℂ)
    (hD : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → ¬p^2 ∣ D)
    (hχ : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → jacobiSym (-(D:ℤ)) p = jacobiSym d p)
    (h : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → ∀ n : ℕ,
      b (p^2*n) + (jacobiSym (-(n:ℤ)) p : ℂ)*b n +
        (if p^2 ∣ n then (p:ℂ)*b (n/p^2) else 0) =
          (Real.sqrt p : ℂ)*(P.alpha E p+P.beta E p)*b n) :
    HalfIntegralHeckeRows P E d D b := by
  constructor
  · intro p hp hc m hm
    have cop := hp.coprime_iff_not_dvd.mpr hm
    have hg : (m:ℤ).gcd p = 1 := by rw [Int.gcd_natCast_natCast]; exact cop.symm
    have hd : ¬p^2 ∣ D*m^2 := fun hh => hD p hp hc
      (((cop.pow_left 2).pow_right 2).dvd_of_dvd_mul_right hh)
    have H := h p hp hc (D*m^2)
    rw [ite_eq_right hd,Nat.cast_mul,Nat.cast_pow,←neg_mul,jacobiSym.mul_left,
      jacobiSym.sq_one' hg,mul_one,hχ p hp hc] at H
    rw [show D*(p*m)^2=p^2*(D*m^2) by ring]
    linear_combination H
  · intro p hp hc m
    let n := D*m^2
    have hpz : jacobiSym (p:ℤ) p = 0 := by
      apply jacobiSym.eq_zero_iff.mpr
      exact ⟨hp.ne_zero,by simpa using hp.ne_one⟩
    have H := h p hp hc (p^2*n)
    rw [ite_eq_left (dvd_mul_right ..),Nat.mul_div_cancel_left _ (pow_pos hp.pos _),Nat.cast_mul,
      Nat.cast_pow,neg_mul_eq_mul_neg,jacobiSym.mul_left,jacobiSym.pow_left,hpz] at H
    rw [show D*(p^2*m)^2=p^2*(p^2*n) by dsimp [n]; ring,
      show D*(p*m)^2=p^2*n by dsimp [n]; ring]
    simp only [zero_pow (by decide : 2 ≠ 0),zero_mul,Int.cast_zero,add_zero] at H
    exact eq_sub_of_add_eq H

private theorem satake_sub_previous_recurrence (α β γ : ℂ) (hab : α*β=1) (j : ℕ) :
    let L := satakeCoefficient α β
    let f := fun n => L n - γ * previousHecke L n
    f (j+2) = (α+β)*f (j+1) - f j := by
  dsimp only
  rw [satakeCoefficient_hecke_recurrence α β hab]
  cases j with
  | zero => simp [previousHecke,satakeCoefficient_succ]; ring
  | succ j =>
    simp only [previousHecke]
    rw [satakeCoefficient_hecke_recurrence α β hab j]
    ring

/-- Iterating T(p²) for every exponent, with the local symbol allowed to be zero. -/
theorem HalfIntegralHeckeRows.prime_power {I : CurveInvariants} {P : DirichletInputs I}
    {E d D b} (h : HalfIntegralHeckeRows P E d D b) {p m : ℕ} (hp : p.Prime)
    (hc : p.Coprime (2*I.conductor E)) (hm : ¬p ∣ m) (j : ℕ) :
    let L := satakeCoefficient (P.alpha E p) (P.beta E p)
    b (D*(p^j*m)^2) = b (D*m^2)*(Real.sqrt p : ℂ)^j*
      (L j - (jacobiSym d p : ℂ)/(Real.sqrt p : ℂ)*previousHecke L j) := by
  let u : ℂ := Real.sqrt p
  let a := P.alpha E p + P.beta E p
  let γ := (jacobiSym d p : ℂ)/u
  let L := satakeCoefficient (P.alpha E p) (P.beta E p)
  let f := fun j => L j - γ * previousHecke L j
  change b (D*(p^j*m)^2) = b (D*m^2)*u^j*f j
  have hu : u ≠ 0 := by dsimp [u]; exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)).ne'
  have hu₂ : u^2 = (p:ℂ) := by dsimp [u]; exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg p)
  have hf := satake_sub_previous_recurrence (P.alpha E p) (P.beta E p) γ (P.satake_product E p hp hc)
  induction j using Nat.twoStepInduction with
  | zero => simp [f,L,previousHecke]
  | one =>
    simp only [pow_one]
    rw [h.first p hp hc m hm]
    simp [f,L,satakeCoefficient_succ,previousHecke,γ]
    change (u * _ - _) * _ = _
    field_simp
  | more j h₀ h₁ =>
    have he := h.next p hp hc (p^j*m)
    rw [show p^2*(p^j*m)=p^(j+2)*m by ring,
      show p*(p^j*m)=p^(j+1)*m by ring,h₀,h₁] at he
    rw [he,show f (j+2) = a*f (j+1)-f j from hf j,←hu₂]
    change u*a*_ - _ = _
    ring

/-- The global coefficient-square identity, for exactly the integers
coprime to the omitted primes. No nonvanishing of b(D) is required. -/
theorem HalfIntegralHeckeRows.weight {I : CurveInvariants} {P : DirichletInputs I}
    {E d D b} (h : HalfIntegralHeckeRows P E d D b) (m : ℕ) (hm : m ≠ 0)
    (hc : m.Coprime (2*I.conductor E)) :
    ‖b (D*m^2)‖^2 = ‖b D‖^2 * (m:ℝ) * lastSquareWeight P E d m := by
  let L := fun p j => (satakeCoefficient (P.alpha E p) (P.beta E p) j).re
  let t := fun p : ℕ => (jacobiSym d p : ℝ)/Real.sqrt p
  let q := fun p => lastCorrection (L p) (t p)
  change _ = _*_*primePowerProduct q m
  induction m using Nat.recOnPrimePow with
  | zero => exact (hm rfl).elim
  | one => simp [(primePowerProduct_multiplicative q).map_one]
  | prime_pow_mul m p j hp hpm hj ih =>
    have hcm := Nat.Coprime.of_dvd_left (dvd_mul_left m _) hc
    have hcp := Nat.Coprime.of_dvd_left ((dvd_pow_self p hj.ne').trans (dvd_mul_right _ _)) hc
    have hr := h.prime_power hp hcp hpm j
    have hab := P.satake_product E p hp hcp
    have hα := (P.satake_norm E p hp hcp).1
    have hl (i) : (L p i : ℂ) = satakeCoefficient (P.alpha E p) (P.beta E p) i :=
      satakeCoefficient_real _ _ hab hα i
    have hprev : ((previousHecke (L p) j:ℝ):ℂ) =
        previousHecke (satakeCoefficient (P.alpha E p) (P.beta E p)) j := by
      cases j <;> simp [previousHecke,hl]
    have hweight : ((L p j - t p * previousHecke (L p) j:ℝ):ℂ) =
        satakeCoefficient (P.alpha E p) (P.beta E p) j -
        (jacobiSym d p:ℂ)/(Real.sqrt p:ℂ)*previousHecke (satakeCoefficient (P.alpha E p) (P.beta E p)) j := by
      rw [Complex.ofReal_sub,Complex.ofReal_mul,hl,hprev]
      simp [t]
    dsimp only at hr
    rw [←hweight] at hr
    have hn : m ≠ 0 := right_ne_zero_of_mul hm
    have he := ih hn hcm
    rw [hr,norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,
      sq_abs,he,(primePowerProduct_multiplicative q).map_mul_of_coprime
        ((hp.coprime_iff_not_dvd.mpr hpm).pow_left j),
      primePowerProduct_prime_pow q (fun p => by simp [q,lastCorrection,L,previousHecke]) hp j,
      Nat.cast_mul,Nat.cast_pow]
    rw [←pow_mul,Nat.mul_comm j 2,pow_mul,Real.sq_sqrt (Nat.cast_nonneg p)]
    dsimp only [q,lastCorrection]
    ring

/-- Substitution of Waldspurger's formula on a single local square class.
The class constant is allowed to depend on both the form and the curve. -/
theorem HalfIntegralHeckeRows.waldspurger {I : CurveInvariants} {P : DirichletInputs I}
    {E d D b} (h : HalfIntegralHeckeRows P E d D b) (hD : 0 < D)
    {c V : ℝ} (hW : ‖b D‖^2 / Real.sqrt D = c*V) (m : ℕ) (hm : m ≠ 0)
    (hc : m.Coprime (2*I.conductor E)) :
    ‖b (D*m^2)‖^2 / Real.sqrt (D*m^2 : ℕ) = c*V*lastSquareWeight P E d m := by
  rw [h.weight m hm hc,←hW,Nat.cast_mul,Nat.cast_pow,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (Nat.cast_nonneg _)]
  have h₁ : Real.sqrt (D:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hD)).ne'
  have h₂ : (m:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  field_simp

/-- Absolute fundamental discriminant attached to the negative squarefree integer -a. -/
def negativeTwistDiscriminantAbs (a : ℕ) : ℕ :=
  if (-(a:ℤ)) % 4 = 1 then a else 4*a

/-- The coefficient comparison for a negative squarefree twist, with its actual
central value. Both possible discriminants, of absolute value a and 4a,
give the same good-prime Jacobi symbols. -/
theorem negative_twist_waldspurger_weight {I : CurveInvariants} (P : DirichletInputs I)
    (E : RationalCurve) {a : ℕ} (ha : Squarefree a) (b : ℕ → ℂ) {c : ℝ}
    (hT : ∀ p, p.Prime → p.Coprime (2*I.conductor E) → ∀ n : ℕ,
      b (p^2*n) + (jacobiSym (-(n:ℤ)) p : ℂ)*b n +
        (if p^2 ∣ n then (p:ℂ)*b (n/p^2) else 0) =
          (Real.sqrt p : ℂ)*(P.alpha E p+P.beta E p)*b n)
    (hW : ‖b (negativeTwistDiscriminantAbs a)‖^2 / Real.sqrt (negativeTwistDiscriminantAbs a) =
      c*I.centralValue (twistAt E (-(a:ℤ)))) (m : ℕ) (hm : m ≠ 0)
    (hc : m.Coprime (2*I.conductor E)) :
    let D := negativeTwistDiscriminantAbs a
    ‖b (D*m^2)‖^2/Real.sqrt (D*m^2:ℕ) =
      c*I.centralValue (twistAt E (-(a:ℤ)))*lastSquareWeight P E (-(a:ℤ)) m := by
  let D := negativeTwistDiscriminantAbs a
  have hd : D = a ∨ D = 4*a := by unfold D negativeTwistDiscriminantAbs; split <;> simp
  have hpos : 0 < D := by rcases hd with h | h <;> rw [h] <;> have := Nat.pos_of_ne_zero ha.ne_zero <;> omega
  have rows := halfIntegralHeckeRows_of_eigenrelation P E (-(a:ℤ)) D b (fun p hp hc => by
    have hs : ¬p^2 ∣ a := by simpa [pow_two] using Nat.squarefree_iff_prime_squarefree.mp ha p hp
    rcases hd with h | h
    · rwa [h]
    · rw [h]
      have hp4 : (p^2).Coprime 4 := ((Nat.coprime_mul_iff_right.mp hc).1.pow_left 2).pow_right 2
      exact fun hh => hs (hp4.dvd_of_dvd_mul_left hh)) (fun p _ hc => by
    rcases hd with h | h
    · rw [h]
    · rw [h, Nat.cast_mul,neg_mul_eq_mul_neg,jacobiSym.mul_left]
      have h2 : (2:ℤ).gcd p = 1 := (Nat.coprime_mul_iff_right.mp hc).1.symm
      have h4 : jacobiSym (4:ℤ) p = 1 := jacobiSym.sq_one' h2
      rw [show ((4:ℕ):ℤ) = 4 by rfl,h4,one_mul]) hT
  exact rows.waldspurger hpos hW m hm hc

end
end AbcLFunctions.RankinSelberg
