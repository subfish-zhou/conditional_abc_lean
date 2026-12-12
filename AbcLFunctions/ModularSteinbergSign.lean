import AbcLFunctions.ModularLevelRecovery

/-! Recover the local newform coefficient from a multiplicative Frobenius eigenvalue. -/

namespace AbcLFunctions

open HeckeRing.GL2 UpperHalfPlane WeierstrassCurve Polynomial

/-- At multiplicative reduction the coefficient of the elliptic L-function is a sign,
including at 2 and 3. -/
theorem rationalLFunction_prime_sq_eq_one_of_exact_dvd (E : RationalCurve) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ curveAlgorithmicConductor E) (hs : ¬ p ^ 2 ∣ curveAlgorithmicConductor E) :
    E.val.LFunction p ^ 2 = 1 := by
  have hN := curveAlgorithmicConductor_ne_zero E
  rw [hp.dvd_iff_one_le_factorization hN] at hd
  rw [hp.pow_dvd_iff_le_factorization hN] at hs
  have hex : (curveAlgorithmicConductor E).factorization p = 1 := by omega
  obtain ⟨v, rfl⟩ := rationalPlacePrime_cover p hp
  let _ : E.val.IsElliptic := E.property
  rw [curveAlgorithmicConductor_factorization E hp, ← rationalPlace_algorithmicOggExponent_eq E v] at hex
  have hm := (algorithmicOggExponent_eq_one_iff _).mp hex
  rw [rationalLFunction_prime]
  unfold rationalPlacePolynomial localPolynomial
  rw [ite_eq_right (fun h => hm.badReduction.ne h.goodReduction)]
  split_ifs <;> simp_all [Polynomial.coeff_one]

/-- In weight two both possible Steinberg coefficients are rational integers. -/
theorem newform_prime_sq_eq_one_of_exact_dvd {N p : ℕ} [NeZero N]
    (f : Newform N 2) (hχ : f.χ = 1) (hp : p.Prime) (hd : p ∣ N) (hs : ¬ p ^ 2 ∣ N) :
    (qExpansion 1 f.toCuspForm).coeff p ^ 2 = 1 := by
  have hex := TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hd hs
  have hc : f.χ = (1 : (ZMod (N / p))ˣ →* ℂˣ).comp
      (ZMod.unitsMap (Nat.div_dvd_of_dvd hd)) := by rw [hχ]; rfl
  simpa using f.qExpansion_coeff_prime_sq_of_isExactDivisor hp hex hc

/-- One characteristic suffices at a multiplicative prime. Suppose the modular
Frobenius polynomial has its usual factors with roots `b` and `p*b`, where `b`
lifts the modular coefficient. If its reduction has the elliptic sign as a root,
the two signs are equal in characteristic zero. This includes residue fields of
odd characteristic not dividing `p+1`, as well as characteristic-zero fields. -/
theorem newform_prime_eq_of_steinberg_root (E : RationalCurve) {N p : ℕ} [NeZero N]
    (f : Newform N 2) (hχ : f.χ = 1) (hp : p.Prime) (hd : p ∣ N) (hs : ¬ p ^ 2 ∣ N)
    (hdE : p ∣ curveAlgorithmicConductor E) (hsE : ¬ p ^ 2 ∣ curveAlgorithmicConductor E)
    {O K : Type*} [CommRing O] [IsDomain O] [CommRing K] [IsDomain K]
    (ι : O →+* ℂ) (hι : Function.Injective ι) (φ : O →+* K) (b : O)
    (hb : ι b = (qExpansion 1 f.toCuspForm).coeff p)
    (h₂ : (2 : K) ≠ 0) (hq : (p : K) + 1 ≠ 0)
    (hroot : IsRoot ((X - C (φ b)) * (X - C ((p : K) * φ b))) (E.val.LFunction p : K)) :
    (qExpansion 1 f.toCuspForm).coeff p = (E.val.LFunction p : ℂ) := by
  have hb2 : b ^ 2 = 1 := hι (by
    rw [map_pow, map_one, hb, newform_prime_sq_eq_one_of_exact_dvd f hχ hp hd hs])
  have hE := sq_eq_one_iff.mp (rationalLFunction_prime_sq_eq_one_of_exact_dvd E hp hdE hsE)
  rw [IsRoot, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero] at hroot
  rw [← hb]
  rcases sq_eq_one_iff.mp hb2 with h | h <;> rcases hE with h' | h' <;>
    simp [h, h'] at hroot ⊢
  all_goals
    exfalso
    rcases hroot with he | he
    · apply h₂
      first | linear_combination he | linear_combination -he
    · apply hq
      first | linear_combination he | linear_combination -he

end AbcLFunctions
