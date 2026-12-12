import AbcLFunctions.Curves
import Mathlib.Data.Nat.Factorization.Basic

/-! Finiteness at the low symmetric-square conductor cutoff for the Frey family. -/

namespace AbcLFunctions

open scoped BigOperators

namespace AbcTriple

/-- The radical of the odd part of the product of the three entries. -/
def oddRadical (t : AbcTriple) : ℕ :=
  ∏ p ∈ (t.a * t.b * t.c).primeFactors.erase 2, p

/-- The local square divisibilities combine to the square of the odd radical. -/
theorem oddRadical_sq_dvd_of_local (t : AbcTriple) {N₂ : ℕ}
    (hlocal : ∀ p ∈ (t.a * t.b * t.c).primeFactors.erase 2, p ^ 2 ∣ N₂) :
    t.oddRadical ^ 2 ∣ N₂ := by
  rw [oddRadical, ← Finset.prod_pow]
  apply Finset.prod_dvd_of_isRelPrime _ hlocal
  intro p hp q hq hpq
  exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes 2 2
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2)
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2) hpq)

private lemma prime_separated {x y p : ℕ} (hxy : x.Coprime y) (hp : p.Prime)
    (hx : p ∣ x) (hy : p ∣ y) : False :=
  hp.ne_one (Nat.eq_one_of_dvd_coprimes hxy hx hy)

private lemma eq_power_of_prime_support {x p : ℕ} (hx : 0 < x)
    (hs : ∀ q, q.Prime → q ∣ x → q = p) :
    x = p ^ x.factorization p := by
  apply Nat.eq_pow_of_factorization_eq_single hx.ne'
  ext q
  by_cases hq : q = p
  · subst q
    simp
  · rw [Finsupp.single_eq_of_ne hq]
    by_cases hprime : q.Prime
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hq (hs q hprime h))
    · exact Nat.factorization_eq_zero_of_not_prime x hprime

private lemma odd_support_small (t : AbcTriple) (h : t.oddRadical ^ 2 < 142) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p ≤ 11 ∧
      ∀ q, q.Prime → q ∣ t.a * t.b * t.c → q = 2 ∨ q = p := by
  let s := (t.a * t.b * t.c).primeFactors.erase 2
  have hrad : t.oddRadical ≤ 11 := by
    by_contra! hbig
    have hbig' : (12 : ℕ) ^ 2 ≤ t.oddRadical ^ 2 := Nat.pow_le_pow_left hbig 2
    omega
  have hprod : 0 < t.oddRadical := Finset.prod_pos fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hq).2).pos
  have hq_mem {q : ℕ} (hq : q.Prime) (hd : q ∣ t.a * t.b * t.c) (hne : q ≠ 2) :
      q ∈ s :=
    Finset.mem_erase.mpr ⟨hne,
      (Nat.mem_primeFactors_of_ne_zero (mul_pos (mul_pos t.a_pos t.b_pos) t.c_pos).ne').mpr
        ⟨hq, hd⟩⟩
  by_cases hs : ∃ p, p ∈ s
  · obtain ⟨p, hp⟩ := hs
    have hp' := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    have hp2 : 2 < p := lt_of_le_of_ne hp'.two_le (Ne.symm (Finset.mem_erase.mp hp).1)
    have hp_le : p ≤ 11 := (Nat.le_of_dvd hprod (Finset.dvd_prod_of_mem id hp)).trans hrad
    refine ⟨p, hp', hp2, hp_le, fun q hq hd => ?_⟩
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    right
    by_contra hqp
    have hqs := hq_mem hq hd hq2
    have hsub : {p, q} ⊆ s := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · exact hp
      · exact hqs
    have hdvd : p * q ∣ t.oddRadical := by
      have hpq : p ≠ q := Ne.symm hqp
      simpa [Finset.prod_insert, hpq, oddRadical, s] using
        Finset.prod_dvd_prod_of_subset {p, q} s id hsub
    have hle : p * q ≤ 11 := (Nat.le_of_dvd hprod hdvd).trans hrad
    have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hp4 : p ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hp')
    have hq4 : q ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hq)
    have hlarge : 5 ≤ p ∨ 5 ≤ q := by omega
    rcases hlarge with hlarge | hlarge
    · nlinarith
    · nlinarith
  · refine ⟨3, by decide, by decide, by decide, fun q hq hd => Or.inl ?_⟩
    by_contra hq2
    exact hs ⟨q, hq_mem hq hd hq2⟩

private lemma pow_mod_four {p : ZMod 16} (hp : p ^ 4 = 1) (n : ℕ) :
    p ^ n = p ^ (n % 4) := by
  conv_lhs => rw [← Nat.mod_add_div n 4]
  rw [pow_add, pow_mul, hp, one_pow, mul_one]

private lemma two_pow_zero_mod {m : ℕ} (hm : 4 ≤ m) : (2 : ZMod 16) ^ m = 0 := by
  rw [show m = 4 + (m - 4) by omega, pow_add, show (2 : ZMod 16) ^ 4 = 0 by decide,
    zero_mul]

set_option maxHeartbeats 1000000 in
private lemma small_prime_mod_cases :
    ∀ p : Fin 12, ∀ k : Fin 4, 2 < p.val → p.val.Prime →
      ((p.val : ZMod 16) ^ 4 = 1) ∧ ((p.val : ZMod 16) ^ k.val + 1 ≠ 0) ∧
      ((p.val : ZMod 16) ^ k.val = 1 → k.val % 2 = 0) := by decide

private lemma small_prime_pow_add_one_le {p m n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hp12 : p ≤ 11) (h : 1 + p ^ n = 2 ^ m) : 2 ^ m ≤ 9 := by
  by_cases hm : 4 ≤ m
  · have hcases := small_prime_mod_cases ⟨p, by omega⟩ ⟨n % 4, Nat.mod_lt _ (by decide)⟩ hp2 hp
    have hcast := congrArg (Nat.cast : ℕ → ZMod 16) h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [pow_mod_four hcases.1, two_pow_zero_mod hm, add_comm] at hcast
    exact (hcases.2.1 hcast).elim
  · have hle := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show m ≤ 3 by omega)
    omega

private lemma small_two_pow_add_one_le {p m n : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hp12 : p ≤ 11) (h : 1 + 2 ^ m = p ^ n) : p ^ n ≤ 9 := by
  by_cases hm : 4 ≤ m
  · have hcases := small_prime_mod_cases ⟨p, by omega⟩ ⟨n % 4, Nat.mod_lt _ (by decide)⟩ hp2 hp
    have hcast := congrArg (Nat.cast : ℕ → ZMod 16) h
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] at hcast
    rw [two_pow_zero_mod hm, add_zero, pow_mod_four hcases.1] at hcast
    have hpar := hcases.2.2 hcast.symm
    change n % 4 % 2 = 0 at hpar
    have hn : n / 2 * 2 = n := by omega
    let q := p ^ (n / 2)
    have hq : q ^ 2 = 1 + 2 ^ m := by
      rw [show q = p ^ (n / 2) by rfl, ← pow_mul, hn, h]
    have hqpos : 1 < q := by
      by_contra! hle
      have hsq := Nat.pow_le_pow_left hle 2
      have hpow : 0 < 2 ^ m := by positivity
      omega
    have hprod : (q + 1) * (q - 1) = 2 ^ m := by
      rw [Nat.mul_sub, mul_one]
      have he : (q + 1) * q = 2 ^ m + (q + 1) := by nlinarith only [hq]
      rw [he, Nat.add_sub_cancel]
    have hd₁ : q - 1 ∣ 2 ^ m := ⟨q + 1, by rw [← hprod, mul_comm]⟩
    have hd₂ : q + 1 ∣ 2 ^ m := ⟨q - 1, hprod.symm⟩
    obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₁
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd₂
    have hij : i ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (by omega)
    have hd : 2 ^ i ∣ 2 := by
      apply (Nat.dvd_add_iff_right (dvd_refl (2 ^ i))).mpr
      rw [show 2 ^ i + 2 = 2 ^ j by omega]
      exact Nat.pow_dvd_pow _ hij
    have hq3 : q ≤ 3 := by
      have := Nat.le_of_dvd (by decide : 0 < (2 : ℕ)) hd
      omega
    rw [← h, ← hq]
    exact Nat.pow_le_pow_left hq3 2
  · have hle := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show m ≤ 3 by omega)
    omega

private lemma consecutive_le_nine {b c p : ℕ} (hb : 0 < b) (hbc : 1 + b = c)
    (hcop : b.Coprime c) (hp : p.Prime) (hp2 : 2 < p) (hp12 : p ≤ 11)
    (hsb : ∀ q, q.Prime → q ∣ b → q = 2 ∨ q = p)
    (hsc : ∀ q, q.Prime → q ∣ c → q = 2 ∨ q = p) : c ≤ 9 := by
  by_cases hb1 : b = 1
  · omega
  obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd hb1
  obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  have hqr : q ≠ r := fun he => prime_separated hcop hq hqb (he ▸ hrc)
  rcases hsb q hq hqb with hq2 | hqp
  · subst q
    rcases hsc r hr hrc with hr2 | hrp
    · exact (hqr hr2.symm).elim
    subst r
    have hbpow : b = 2 ^ b.factorization 2 := eq_power_of_prime_support hb
      (fun s hs hd => (hsb s hs hd).resolve_right
        (fun he => prime_separated hcop hp (he ▸ hd) hrc))
    have hcpow : c = p ^ c.factorization p := eq_power_of_prime_support (by omega)
      (fun s hs hd => (hsc s hs hd).resolve_left
        (fun he => prime_separated hcop Nat.prime_two hqb (he ▸ hd)))
    rw [hbpow, hcpow] at hbc
    rw [hcpow]
    exact small_two_pow_add_one_le hp hp2 hp12 hbc
  · subst q
    rcases hsc r hr hrc with hr2 | hrp
    · subst r
      have hbpow : b = p ^ b.factorization p := eq_power_of_prime_support hb
        (fun s hs hd => (hsb s hs hd).resolve_left
          (fun he => prime_separated hcop Nat.prime_two (he ▸ hd) hrc))
      have hcpow : c = 2 ^ c.factorization 2 := eq_power_of_prime_support (by omega)
        (fun s hs hd => (hsc s hs hd).resolve_right
          (fun he => prime_separated hcop hp hqb (he ▸ hd)))
      rw [hbpow, hcpow] at hbc
      rw [hcpow]
      exact small_prime_pow_add_one_le hp hp2 hp12 hbc
    · exact (hqr hrp.symm).elim

private lemma c_le_nine_of_oddRadical_sq_lt (t : AbcTriple)
    (h : t.oddRadical ^ 2 < 142) : t.c ≤ 9 := by
  obtain ⟨p, hp, hp2, hp12, hs⟩ := t.odd_support_small h
  have ha q hq (hd : q ∣ t.a) := hs q hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have hb q hq (hd : q ∣ t.b) := hs q hq (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  have hc q hq (hd : q ∣ t.c) := hs q hq (dvd_mul_of_dvd_right hd _)
  by_cases ha1 : t.a = 1
  · exact consecutive_le_nine t.b_pos (by simpa [ha1] using t.add_eq) t.coprime_bc hp hp2 hp12 hb hc
  by_cases hb1 : t.b = 1
  · exact consecutive_le_nine t.a_pos (by simpa [hb1, add_comm] using t.add_eq) t.coprime_ac hp hp2 hp12 ha hc
  obtain ⟨q, hq, hqa⟩ := Nat.exists_prime_and_dvd ha1
  obtain ⟨r, hr, hrb⟩ := Nat.exists_prime_and_dvd hb1
  obtain ⟨u, hu, huc⟩ := Nat.exists_prime_and_dvd (show t.c ≠ 1 by
    have := t.a_pos
    have := t.b_pos
    have := t.add_eq
    omega)
  rcases ha q hq hqa with rfl | rfl <;> rcases hb r hr hrb with rfl | rfl <;>
    rcases hc u hu huc with rfl | rfl <;>
    exact (by
      first
      | exact prime_separated t.coprime_ab Nat.prime_two hqa hrb
      | exact prime_separated t.coprime_ab hp hqa hrb
      | exact prime_separated t.coprime_ac Nat.prime_two hqa huc
      | exact prime_separated t.coprime_ac hp hqa huc
      | exact prime_separated t.coprime_bc Nat.prime_two hrb huc
      | exact prime_separated t.coprime_bc hp hrb huc : False).elim

/-- The triples possible below the Watkins cutoff, identifying a triple with its reversal. -/
def smallFreyTriples : Finset (ℕ × ℕ × ℕ) :=
  {(1, 1, 2), (1, 2, 3), (1, 3, 4), (1, 4, 5), (1, 7, 8), (1, 8, 9)}

set_option maxHeartbeats 1000000 in
private lemma check_smallFreyTriples :
    ∀ a b : Fin 10, let abc := a.val * b.val * (a.val + b.val)
      0 < a.val → 0 < b.val → a.val + b.val ≤ 9 → a.val.Coprime b.val →
      (3 ∣ abc → 5 ∣ abc → False) → (3 ∣ abc → 7 ∣ abc → False) →
      (5 ∣ abc → 7 ∣ abc → False) →
      (min a.val b.val, max a.val b.val, a.val + b.val) ∈ smallFreyTriples := by decide

/-- At small symmetric-square conductor, all possible Frey triples are explicitly bounded.
The local input is the divisibility contributed by the odd multiplicative primes. -/
theorem smallFreyTriples_mem_of_oddRadical_sq_dvd (t : AbcTriple) {N₂ : ℕ}
    (hN₂ : 0 < N₂) (hsmall : N₂ < 142) (hdiv : t.oddRadical ^ 2 ∣ N₂) :
    (min t.a t.b, max t.a t.b, t.c) ∈ smallFreyTriples := by
  have hrad := (Nat.le_of_dvd hN₂ hdiv).trans_lt hsmall
  have hc := t.c_le_nine_of_oddRadical_sq_lt hrad
  have hab : t.a + t.b ≤ 9 := by rw [t.add_eq]; exact hc
  have ha : t.a < 10 := by omega
  have hb : t.b < 10 := by omega
  obtain ⟨p, _, _, _, hp⟩ := t.odd_support_small hrad
  have hpair {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hq2 : q ≠ 2) (hr2 : r ≠ 2)
      (hqr : q ≠ r) (hqd : q ∣ t.a * t.b * (t.a + t.b))
      (hrd : r ∣ t.a * t.b * (t.a + t.b)) : False := by
    rw [t.add_eq] at hqd hrd
    exact hqr (((hp q hq hqd).resolve_left hq2).trans ((hp r hr hrd).resolve_left hr2).symm)
  rw [← t.add_eq]
  exact check_smallFreyTriples ⟨t.a, ha⟩ ⟨t.b, hb⟩ t.a_pos t.b_pos hab t.coprime_ab
    (hpair (q := 3) (r := 5) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hpair (q := 3) (r := 7) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hpair (q := 5) (r := 7) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- There are only finitely many Frey triples below the small-conductor cutoff. -/
theorem finite_smallFreyTriples_of_oddRadical_sq_dvd (N₂ : AbcTriple → ℕ)
    (hN₂ : ∀ t, 0 < N₂ t) (hdiv : ∀ t, t.oddRadical ^ 2 ∣ N₂ t) :
    {t | N₂ t < 142}.Finite := by
  let key (t : AbcTriple) : ℕ × ℕ × ℕ := (t.a, t.b, t.c)
  let swap (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (x.2.1, x.1, x.2.2)
  let keys := smallFreyTriples ∪ smallFreyTriples.image swap
  have hinj : Function.Injective key := by
    rintro ⟨a, b, c, _, _, _, _, _, _⟩ ⟨a', b', c', _, _, _, _, _, _⟩ he
    simp only [key, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl
  refine keys.finite_toSet.of_injOn (f := key) ?_ hinj.injOn
  intro t ht
  have hk := t.smallFreyTriples_mem_of_oddRadical_sq_dvd (hN₂ t) ht (hdiv t)
  change key t ∈ keys
  by_cases hab : t.a ≤ t.b
  · exact Finset.mem_union_left _ (by simpa [key, min_eq_left hab, max_eq_right hab] using hk)
  · have hba : t.b ≤ t.a := le_of_not_ge hab
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hk, ?_⟩)
    simp [swap, key, min_eq_right hba, max_eq_left hba]

end AbcTriple

end AbcLFunctions
