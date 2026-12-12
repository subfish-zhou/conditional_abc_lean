import AbcLFunctions.TameStarConductor
open Lean Elab Tactic Meta
namespace WeierstrassCurve
/-- Divide the integral coefficients of a normalized polynomial. -/
elab "tate_coeff_dvd" : tactic => withMainContext do
  let_expr Dvd.dvd _ _ a b := ← getMainTarget | throwError "expected divisibility"
  let_expr OfNat.ofNat _ dd _ := a | throwError "expected a numeral"
  let some d ← getNatValue? dd | throwError "expected a positive numeral"
  let_expr OfNat.ofNat _ nn _ := b | throwError "expected a numeral"
  let some n ← getNatValue? nn | throwError "expected a numeral"
  unless d ≠ 0 && n % d == 0 do throwError "inexact division"
  let q := Syntax.mkNumLit (toString (n/d))
  evalTactic (← `(tactic|exact ⟨$q, by norm_num⟩))
macro "tate_dvd" : tactic => `(tactic|(
  ring_nf
  repeat' first | apply dvd_add | apply dvd_sub | apply dvd_neg.mpr
  all_goals first | exact dvd_zero _ | exact dvd_refl _ | tate_coeff_dvd
                  | apply dvd_mul_of_dvd_right; tate_coeff_dvd))

open IsDiscreteValuationRing
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Splitting an element into its two possible residue classes at the rational dyadic place. -/
def DyadicParity (R : Type*) [CommRing R] : Prop :=
  ∀ x : R, ∃ y : R, x = 2*y ∨ x = 1+2*y

private theorem not_dvd_at_leading_bit (hp : Irreducible (2:R)) (k m : ℕ) (hm : k < m)
    (x : R) (hx : (2:R)^m ∣ x) (hb : (2:R)^(k+1) ∣ x-2^k) : False := by
  have hd := dvd_sub ((pow_dvd_pow (2:R) hm).trans hx) hb
  rw [sub_sub_cancel] at hd
  have hv := addVal_le_iff_dvd.mpr hd
  rw [hp.addVal_pow,hp.addVal_pow] at hv
  exact (by omega : ¬ k+1 ≤ k) (ENat.natCast_le_natCast.mp hv)


def dyadicOddDelta (a b c d e u : R) : R :=
  let A := 2*a^2+4*b
  let B := a*c+2*d
  let C := c^2+4*e
  let D := 2*a^2*e+4*b*e-2*a*c*d+b*c^2-2*d^2
  (-A^2*D-32*u*B^3-54*u^2*C^2+18*u*A*B*C)

def dyadicEvenDelta (a b c d e u : R) : R :=
  let A := 2*a^2+4*b
  let B := 2*a*c+2*d
  let C := 2*c^2+4*e
  let D := 2*a^2*e+4*b*e-2*a*c*d+2*b*c^2-d^2
  (-A^2*D-16*u*B^3-108*u^2*C^2+18*u*A*B*C)

macro "tate_polynomial_dvd" : tactic => `(tactic|(
  try dsimp only [Δ,b₂,b₄,b₆,b₈,Cubic.discr,dyadicOddDelta,dyadicEvenDelta]
  tate_dvd))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertII (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e : R)
    (h0 : ¬ (2:R)^2 ∣ 2*e)
    : ¬ (2:R)^9 ∣ (⟨2*a, b, 2*c, 2*d, 2*e⟩ : WeierstrassCurve R).Δ := by
  intro h1
  obtain ⟨c',h | h⟩ := par c <;> subst c
  · obtain ⟨a',h | h⟩ := par a <;> subst a
    · obtain ⟨b',h | h⟩ := par b <;> subst b
      · obtain ⟨e',h | h⟩ := par e <;> subst e
        · exact h0 (by tate_polynomial_dvd)
        · exact not_dvd_at_leading_bit hp 6 _ (by decide) _ h1 (by tate_polynomial_dvd)
      · obtain ⟨e',h | h⟩ := par e <;> subst e
        · exact h0 (by tate_polynomial_dvd)
        · obtain ⟨d',h | h⟩ := par d <;> subst d
          · exact not_dvd_at_leading_bit hp 6 _ (by decide) _ h1 (by tate_polynomial_dvd)
          · exact not_dvd_at_leading_bit hp 7 _ (by decide) _ h1 (by tate_polynomial_dvd)
    · obtain ⟨d',h | h⟩ := par d <;> subst d
      · obtain ⟨e',h | h⟩ := par e <;> subst e
        · exact h0 (by tate_polynomial_dvd)
        · exact not_dvd_at_leading_bit hp 6 _ (by decide) _ h1 (by tate_polynomial_dvd)
      · obtain ⟨b',h | h⟩ := par b <;> subst b
        · obtain ⟨e',h | h⟩ := par e <;> subst e
          · exact h0 (by tate_polynomial_dvd)
          · exact not_dvd_at_leading_bit hp 7 _ (by decide) _ h1 (by tate_polynomial_dvd)
        · obtain ⟨e',h | h⟩ := par e <;> subst e
          · exact h0 (by tate_polynomial_dvd)
          · exact not_dvd_at_leading_bit hp 6 _ (by decide) _ h1 (by tate_polynomial_dvd)
  · exact not_dvd_at_leading_bit hp 4 _ (by decide) _ h1 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertIII (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e : R)
    (h0 : ¬ (2:R)^3 ∣ (⟨2*a, b, 2*c, 2*d, 4*e⟩ : WeierstrassCurve R).b₈)
    : ¬ (2:R)^10 ∣ (⟨2*a, b, 2*c, 2*d, 4*e⟩ : WeierstrassCurve R).Δ := by
  intro h1
  obtain ⟨c',h | h⟩ := par c <;> subst c
  · obtain ⟨a',h | h⟩ := par a <;> subst a
    · obtain ⟨d',h | h⟩ := par d <;> subst d
      · exact h0 (by tate_polynomial_dvd)
      · obtain ⟨b',h | h⟩ := par b <;> subst b
        · obtain ⟨c'',h | h⟩ := par c' <;> subst c'
          · obtain ⟨b'',h | h⟩ := par b' <;> subst b'
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
          · obtain ⟨b'',h | h⟩ := par b' <;> subst b'
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
        · exact not_dvd_at_leading_bit hp 6 _ (by decide) _ h1 (by tate_polynomial_dvd)
    · obtain ⟨d',h | h⟩ := par d <;> subst d
      · exact h0 (by tate_polynomial_dvd)
      · obtain ⟨b',h | h⟩ := par b <;> subst b
        · exact not_dvd_at_leading_bit hp 6 _ (by decide) _ h1 (by tate_polynomial_dvd)
        · obtain ⟨c'',h | h⟩ := par c' <;> subst c'
          · obtain ⟨b'',h | h⟩ := par b' <;> subst b'
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
          · obtain ⟨b'',h | h⟩ := par b' <;> subst b'
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · obtain ⟨e',h | h⟩ := par e <;> subst e
              · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
              · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
  · exact not_dvd_at_leading_bit hp 4 _ (by decide) _ h1 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertIV (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e : R)
    (h0 : (2:R)^3 ∣ (⟨2*a, b, 2*c, 2*d, 4*e⟩ : WeierstrassCurve R).b₈)
    (h1 : ¬ (2:R)^3 ∣ (⟨2*a, b, 2*c, 2*d, 4*e⟩ : WeierstrassCurve R).b₆)
    : ¬ (2:R)^11 ∣ (⟨2*a, b, 2*c, 2*d, 4*e⟩ : WeierstrassCurve R).Δ := by
  intro h2
  obtain ⟨c',h | h⟩ := par c <;> subst c
  · exact h1 (by tate_polynomial_dvd)
  · exact not_dvd_at_leading_bit hp 4 _ (by decide) _ h2 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertI0Star (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e : R)
    (h0 : ¬ (2:R)^7 ∣ (Cubic.mk 1 (2*b) (4*d) (8*e)).discr)
    : ¬ (2:R)^13 ∣ (⟨2*a, 2*b, 4*c, 4*d, 8*e⟩ : WeierstrassCurve R).Δ := by
  intro h1
  obtain ⟨a',h | h⟩ := par a <;> subst a
  · obtain ⟨c',h | h⟩ := par c <;> subst c
    · obtain ⟨d',h | h⟩ := par d <;> subst d
      · obtain ⟨e',h | h⟩ := par e <;> subst e
        · exact h0 (by tate_polynomial_dvd)
        · exact not_dvd_at_leading_bit hp 10 _ (by decide) _ h1 (by tate_polynomial_dvd)
      · obtain ⟨b',h | h⟩ := par b <;> subst b
        · obtain ⟨e',h | h⟩ := par e <;> subst e
          · exact h0 (by tate_polynomial_dvd)
          · exact not_dvd_at_leading_bit hp 10 _ (by decide) _ h1 (by tate_polynomial_dvd)
        · obtain ⟨e',h | h⟩ := par e <;> subst e
          · exact not_dvd_at_leading_bit hp 10 _ (by decide) _ h1 (by tate_polynomial_dvd)
          · exact h0 (by tate_polynomial_dvd)
    · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
  · obtain ⟨c',h | h⟩ := par c <;> subst c
    · obtain ⟨d',h | h⟩ := par d <;> subst d
      · obtain ⟨e',h | h⟩ := par e <;> subst e
        · exact h0 (by tate_polynomial_dvd)
        · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
      · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
    · obtain ⟨d',h | h⟩ := par d <;> subst d
      · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)
      · obtain ⟨b',h | h⟩ := par b <;> subst b
        · obtain ⟨e',h | h⟩ := par e <;> subst e
          · exact h0 (by tate_polynomial_dvd)
          · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
        · obtain ⟨e',h | h⟩ := par e <;> subst e
          · exact not_dvd_at_leading_bit hp 9 _ (by decide) _ h1 (by tate_polynomial_dvd)
          · exact h0 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertIVStar (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e : R)
    (h0 : ¬ (2:R)^5 ∣ (⟨2*a, 4*b, 4*c, 8*d, 16*e⟩ : WeierstrassCurve R).b₆)
    : ¬ (2:R)^15 ∣ (⟨2*a, 4*b, 4*c, 8*d, 16*e⟩ : WeierstrassCurve R).Δ := by
  intro h1
  obtain ⟨c',h | h⟩ := par c <;> subst c
  · exact h0 (by tate_polynomial_dvd)
  · exact not_dvd_at_leading_bit hp 8 _ (by decide) _ h1 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertIIIStar (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e : R)
    (h0 : ¬ (2:R)^4 ∣ 8*d)
    : ¬ (2:R)^16 ∣ (⟨2*a, 4*b, 8*c, 8*d, 32*e⟩ : WeierstrassCurve R).Δ := by
  intro h1
  obtain ⟨a',h | h⟩ := par a <;> subst a
  · obtain ⟨c',h | h⟩ := par c <;> subst c
    · obtain ⟨d',h | h⟩ := par d <;> subst d
      · exact h0 (by tate_polynomial_dvd)
      · obtain ⟨a'',h | h⟩ := par a' <;> subst a'
        · obtain ⟨b',h | h⟩ := par b <;> subst b
          · obtain ⟨e',h | h⟩ := par e <;> subst e
            · exact not_dvd_at_leading_bit hp 15 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · exact not_dvd_at_leading_bit hp 14 _ (by decide) _ h1 (by tate_polynomial_dvd)
          · obtain ⟨e',h | h⟩ := par e <;> subst e
            · exact not_dvd_at_leading_bit hp 14 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · exact not_dvd_at_leading_bit hp 15 _ (by decide) _ h1 (by tate_polynomial_dvd)
        · obtain ⟨b',h | h⟩ := par b <;> subst b
          · obtain ⟨e',h | h⟩ := par e <;> subst e
            · exact not_dvd_at_leading_bit hp 14 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · exact not_dvd_at_leading_bit hp 15 _ (by decide) _ h1 (by tate_polynomial_dvd)
          · obtain ⟨e',h | h⟩ := par e <;> subst e
            · exact not_dvd_at_leading_bit hp 15 _ (by decide) _ h1 (by tate_polynomial_dvd)
            · exact not_dvd_at_leading_bit hp 14 _ (by decide) _ h1 (by tate_polynomial_dvd)
    · exact not_dvd_at_leading_bit hp 12 _ (by decide) _ h1 (by tate_polynomial_dvd)
  · obtain ⟨d',h | h⟩ := par d <;> subst d
    · exact h0 (by tate_polynomial_dvd)
    · exact not_dvd_at_leading_bit hp 10 _ (by decide) _ h1 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertIIStar (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e : R)
    (h0 : ¬ (2:R)^6 ∣ 32*e)
    : ¬ (2:R)^17 ∣ (⟨2*a, 4*b, 8*c, 16*d, 32*e⟩ : WeierstrassCurve R).Δ := by
  intro h1
  obtain ⟨a',h | h⟩ := par a <;> subst a
  · obtain ⟨c',h | h⟩ := par c <;> subst c
    · obtain ⟨e',h | h⟩ := par e <;> subst e
      · exact h0 (by tate_polynomial_dvd)
      · exact not_dvd_at_leading_bit hp 14 _ (by decide) _ h1 (by tate_polynomial_dvd)
    · exact not_dvd_at_leading_bit hp 12 _ (by decide) _ h1 (by tate_polynomial_dvd)
  · obtain ⟨c',h | h⟩ := par c <;> subst c
    · obtain ⟨e',h | h⟩ := par e <;> subst e
      · exact h0 (by tate_polynomial_dvd)
      · exact not_dvd_at_leading_bit hp 11 _ (by decide) _ h1 (by tate_polynomial_dvd)
    · obtain ⟨e',h | h⟩ := par e <;> subst e
      · exact h0 (by tate_polynomial_dvd)
      · exact not_dvd_at_leading_bit hp 11 _ (by decide) _ h1 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertOddStar (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e u : R)
    (h0 : ¬ (2:R)^1 ∣ b)
    (h1 : ¬ (2:R)^1 ∣ c)
    : ¬ (2:R)^7 ∣ dyadicOddDelta a b c d e u := by
  intro h2
  obtain ⟨c',h | h⟩ := par c <;> subst c
  · exact h1 (by tate_polynomial_dvd)
  · obtain ⟨a',h | h⟩ := par a <;> subst a
    · obtain ⟨u',h | h⟩ := par u <;> subst u
      · obtain ⟨b',h | h⟩ := par b <;> subst b
        · exact h0 (by tate_polynomial_dvd)
        · obtain ⟨u'',h | h⟩ := par u' <;> subst u'
          · exact not_dvd_at_leading_bit hp 4 _ (by decide) _ h2 (by tate_polynomial_dvd)
          · exact not_dvd_at_leading_bit hp 3 _ (by decide) _ h2 (by tate_polynomial_dvd)
      · exact not_dvd_at_leading_bit hp 1 _ (by decide) _ h2 (by tate_polynomial_dvd)
    · obtain ⟨u',h | h⟩ := par u <;> subst u
      · obtain ⟨b',h | h⟩ := par b <;> subst b
        · exact h0 (by tate_polynomial_dvd)
        · exact not_dvd_at_leading_bit hp 2 _ (by decide) _ h2 (by tate_polynomial_dvd)
      · exact not_dvd_at_leading_bit hp 1 _ (by decide) _ h2 (by tate_polynomial_dvd)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 12000000 in
theorem dyadicCertEvenStar (hp : Irreducible (2:R)) (par : DyadicParity R) (a b c d e u : R)
    (h0 : ¬ (2:R)^1 ∣ b)
    (h1 : ¬ (2:R)^1 ∣ d)
    : ¬ (2:R)^7 ∣ dyadicEvenDelta a b c d e u := by
  intro h2
  obtain ⟨a',h | h⟩ := par a <;> subst a
  · obtain ⟨c',h | h⟩ := par c <;> subst c
    · obtain ⟨b',h | h⟩ := par b <;> subst b
      · exact h0 (by tate_polynomial_dvd)
      · obtain ⟨d',h | h⟩ := par d <;> subst d
        · exact h1 (by tate_polynomial_dvd)
        · exact not_dvd_at_leading_bit hp 4 _ (by decide) _ h2 (by tate_polynomial_dvd)
    · obtain ⟨b',h | h⟩ := par b <;> subst b
      · exact h0 (by tate_polynomial_dvd)
      · obtain ⟨d',h | h⟩ := par d <;> subst d
        · exact h1 (by tate_polynomial_dvd)
        · obtain ⟨u',h | h⟩ := par u <;> subst u
          · exact not_dvd_at_leading_bit hp 4 _ (by decide) _ h2 (by tate_polynomial_dvd)
          · exact not_dvd_at_leading_bit hp 5 _ (by decide) _ h2 (by tate_polynomial_dvd)
  · obtain ⟨d',h | h⟩ := par d <;> subst d
    · exact h1 (by tate_polynomial_dvd)
    · exact not_dvd_at_leading_bit hp 2 _ (by decide) _ h2 (by tate_polynomial_dvd)

end WeierstrassCurve


