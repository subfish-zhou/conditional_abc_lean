import AbcLFunctions.Remark42SUnits
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.Data.Nat.Factorization.Induction

namespace AbcLFunctions.AbcTriple
open NumberField Height

/-- Normalized finite places of the rationals indexed by their residue characteristic. -/
noncomputable def ridoutPlacePrime : FinitePlace ℚ ≃ Nat.Primes :=
  FinitePlace.equivHeightOneSpectrum.trans Rat.HeightOneSpectrum.primesEquiv

private theorem ridout_place_prime_ne (v : FinitePlace ℚ) (p : Nat.Primes)
    (h : ridoutPlacePrime v ≠ p) : v (p.val : ℚ) = 1 := by
  have hd : ¬ Rat.HeightOneSpectrum.natGenerator v.maximalIdeal ∣ p.val := by
    intro hd
    exact h (Subtype.ext ((Nat.prime_dvd_prime_iff_eq
      (Rat.HeightOneSpectrum.prime_natGenerator v.maximalIdeal) p.prop).mp hd))
  have hn := mt (Rat.HeightOneSpectrum.natGenerator_dvd_iff v.maximalIdeal).mpr hd
  have hm : (p.val : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := by
    intro hm
    apply hn
    simpa only [map_natCast] using (Ideal.apply_mem_of_equiv_iff
      (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).mpr hm
  have H := (FinitePlace.norm_eq_one_iff_notMem ℚ v.maximalIdeal (p.val : 𝓞 ℚ)).mpr hm
  rw [map_natCast (algebraMap (𝓞 ℚ) ℚ), FinitePlace.norm_embedding_eq] at H
  exact H

private theorem ridout_place_prime_self (p : Nat.Primes) :
    (ridoutPlacePrime.symm p) (p.val : ℚ) = (p.val : ℝ)⁻¹ := by
  have hprod := FinitePlace.prod_eq_inv_abs_norm (K := ℚ) (x := (p.val:ℚ))
    (by exact_mod_cast p.prop.ne_zero)
  rw [finprod_eq_single _ (ridoutPlacePrime.symm p) (fun v hv =>
    ridout_place_prime_ne v p (fun h => hv (ridoutPlacePrime.eq_symm_apply.mpr h)))] at hprod
  simpa using hprod

/-- At the place belonging to p, the number-field normalization agrees exactly
with the real cast of the rational p-adic norm. -/
theorem ridout_place_eq_padicNorm (p : Nat.Primes) (q : ℚ) :
    ridoutPlacePrime.symm p q = (padicNorm p.val q : ℝ) := by
  let _ : Fact p.val.Prime := ⟨p.prop⟩
  have hnat (n : ℕ) : ridoutPlacePrime.symm p (n : ℚ) = (padicNorm p.val n : ℝ) := by
    induction n using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul r n hr ih =>
      have : Fact r.Prime := ⟨hr⟩
      rw [Nat.cast_mul, map_mul, padicNorm.mul, Rat.cast_mul, ih]
      by_cases h : p.val = r
      · subst r
        simp [ridout_place_prime_self]
      · rw [padicNorm.padicNorm_of_prime_of_ne h, ridout_place_prime_ne _ ⟨r,hr⟩
          (by simpa using (fun he => h (congrArg Subtype.val he) : p ≠ ⟨r,hr⟩))]
        simp
  have hi (z : ℤ) : ridoutPlacePrime.symm p (z : ℚ) = (padicNorm p.val z : ℝ) := by
    cases z with
    | ofNat n => simpa using hnat n
    | negSucc n => simpa only [Int.cast_negSucc, map_neg_eq_map, padicNorm.neg] using hnat (n+1)
  conv => lhs; rw [← q.num_div_den, map_div₀, hi, hnat]
  rw [← Rat.cast_div, ← padicNorm.div, q.num_div_den]

/-- On the rational unit interval the relative multiplicative height in Roth's
theorem with K=F=ℚ is the positive denominator used by ridoutSolutions. -/
theorem ridout_mulHeight_eq_den {q : ℚ} (h₀ : 0 ≤ q) (h₁ : q ≤ 1) :
    mulHeight₁ q = (q.den : ℝ) := by
  have hd : 0 < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hq : (q.num : ℚ) / q.den ≤ 1 := q.num_div_den.le.trans h₁
  have hn : q.num ≤ (q.den : ℤ) := by
    exact_mod_cast (by simpa only [one_mul] using (div_le_iff₀ hd).mp hq : (q.num:ℚ) ≤ q.den)
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr h₀
  have hnat : q.num.natAbs ≤ q.den := by omega
  rw [Rat.mulHeight₁_eq_max,max_eq_right hnat]

/-- The real local product of every project solution satisfies the actual
exponent-five-halves height inequality in the multisite Roth theorem. -/
theorem ridoutSolutions_height_bound {S : Finset ℕ} {α q : ℚ} {τ : S → Fin 3}
    (hq : q ∈ ridoutSolutions S α τ) :
    let A := ((|q-α| * ∏ p : S, min 1 (padicNorm p.val (q - ridoutMarkedPoint (τ p)))) : ℚ)
    (A:ℝ) ≤ (mulHeight₁ q)^(-(5/2):ℝ) := by
  let A := (|q-α| * ∏ p : S, min 1 (padicNorm p.val (q - ridoutMarkedPoint (τ p))))
  obtain ⟨h₀,h₁,hB⟩ := hq
  have hh : (A:ℝ)^2 * (q.den:ℝ)^5 ≤ 1 := by exact_mod_cast hB
  have hd : 0 < (q.den:ℝ) := by exact_mod_cast q.den_pos
  change (A:ℝ) ≤ _
  rw [ridout_mulHeight_eq_den h₀ h₁,Real.rpow_neg hd.le,← one_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hd _)]
  have hs : ((q.den:ℝ)^(5/2:ℝ))^2 = (q.den:ℝ)^5 := by
    rw [← Real.rpow_mul_natCast hd.le]
    norm_num
  have hsq : ((A:ℝ)*(q.den:ℝ)^(5/2:ℝ))^2 ≤ 1 := by rwa [mul_pow,hs]
  nlinarith [sq_nonneg ((A:ℝ)*(q.den:ℝ)^(5/2:ℝ)-1)]

/-- Rational specialization of the multi-place Roth theorem, with the extension
field equal to the base field and every place lifted by the identity. -/
def RationalMultiplaceRoth : Prop :=
  ∀ (Sinf : Finset (InfinitePlace ℚ)) (Sfin : Finset (FinitePlace ℚ))
    (a : AbsoluteValue ℚ ℝ → ℚ) {κ : ℝ}, 2 < κ →
    {q : ℚ | (∏ v ∈ Sinf, min 1 (v.val (q - a v.val)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (v.val (q - a v.val)) ≤ mulHeight₁ q ^ (-κ)}.Finite

/-- Match all local targets and the project height inequality with the
rational specialization of the number-field Roth–Ridout theorem. -/
theorem ridoutSolutions_finite_of_multiplaceRoth (hR : RationalMultiplaceRoth)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (α : ℚ) (τ : S → Fin 3) :
    (ridoutSolutions S α τ).Finite := by
  classical
  let prime (p : S) : Nat.Primes := ⟨p.val, hS p.val p.prop⟩
  let emb : S ↪ FinitePlace ℚ :=
    ⟨fun p => ridoutPlacePrime.symm (prime p),
     fun _ _ he => Subtype.ext (congrArg (fun r : Nat.Primes => r.val)
        (ridoutPlacePrime.symm.injective he))⟩
  let val (p : S) := (emb p).val
  have hinj : Function.Injective val :=
    fun _ _ he => emb.injective (Subtype.ext he)
  let a := Function.extend val (fun p => ridoutMarkedPoint (τ p)) (fun _ => α)
  have hfin (p : S) : a (emb p).val = ridoutMarkedPoint (τ p) :=
    hinj.extend_apply _ _ p
  have hsep : ¬ ∃ p, val p = Rat.infinitePlace.val := by
    rintro ⟨p, hp⟩
    have he := congrArg (fun w : AbsoluteValue ℚ ℝ => w (p.val : ℚ)) hp
    change (ridoutPlacePrime.symm (prime p)) ((prime p).val : ℚ) =
      Rat.infinitePlace (p.val : ℚ) at he
    rw [ridout_place_prime_self, Rat.infinitePlace_apply] at he
    have ht : 2 ≤ (p.val : ℝ) := by exact_mod_cast (hS _ p.prop).two_le
    change (p.val : ℝ)⁻¹ = _ at he
    norm_num at he
    have hle : (p.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hinf : a Rat.infinitePlace.val = α := Function.extend_apply' _ _ _ hsep
  apply (hR {Rat.infinitePlace} (Finset.univ.map emb) a (κ := 5/2) (by norm_num)).subset
  intro q hq
  simp only [Set.mem_ofPred_eq, Finset.prod_singleton, Rat.isReal_infinitePlace.mult_eq_one, pow_one, hinf,
    Finset.prod_map, hfin]
  have hplace (p : S) (z : ℚ) : (emb p).val z = (padicNorm p.val z : ℝ) :=
    ridout_place_eq_padicNorm (prime p) z
  simp_rw [hplace]
  rw [← InfinitePlace.coe_apply, Rat.infinitePlace_apply]
  push_cast
  have hb := ridoutSolutions_height_bound hq
  push_cast at hb
  exact (mul_le_mul_of_nonneg_right (min_le_right ..) (Finset.prod_nonneg
    (fun i _ => le_min zero_le_one (by exact_mod_cast padicNorm.nonneg _)))).trans hb

end AbcLFunctions.AbcTriple

namespace AbcLFunctions

/-- The rational number-field Roth theorem implies the bounded-conductor
conclusion in Remark 4.2 for every family of Frey forms. -/
theorem remark42_bounded_conductor_of_multiplaceRoth (F : TateLevelFrickeForms)
    (hR : AbcTriple.RationalMultiplaceRoth) : Remark42BoundedConductor F.bsdInvariants :=
  remark42_bounded_conductor_of_ridout F fun S hS α _ τ =>
    AbcTriple.ridoutSolutions_finite_of_multiplaceRoth hR S hS α τ

end AbcLFunctions
