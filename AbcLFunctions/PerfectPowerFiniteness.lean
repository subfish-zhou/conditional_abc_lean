import AbcLFunctions.Curves

/-! The perfect-power finiteness consequence of the abc inequality in §1. -/

namespace AbcLFunctions

open UniqueFactorizationMonoid

private theorem nat_le_rpow_of_pow_le {x p : ℕ} {H : ℝ} (hp : 0 < p) (hH : 0 ≤ H)
    (hx : (x : ℝ) ^ p ≤ H) : (x : ℝ) ≤ H ^ (p : ℝ)⁻¹ := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) hp').mp
  simpa only [Real.rpow_inv_rpow hH hp'.ne', Real.rpow_natCast] using hx

/-- The abc conjecture bounds all primitive positive solutions to
`x ^ p + y ^ q = z ^ r` when `1 / p + 1 / q + 1 / r < 1`. -/
theorem finite_primitive_perfectPower_solutions (hABC : AbcConjecture)
    {p q r : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hexp : 1 / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) < 1) :
    Set.Finite {xyz : ℕ × ℕ × ℕ | 0 < xyz.1 ∧ 0 < xyz.2.1 ∧ 0 < xyz.2.2 ∧
      xyz.1.Coprime xyz.2.1 ∧ xyz.1.Coprime xyz.2.2 ∧ xyz.2.1.Coprime xyz.2.2 ∧
      xyz.1 ^ p + xyz.2.1 ^ q = xyz.2.2 ^ r} := by
  have hp₀ : 0 < p := by omega
  have hq₀ : 0 < q := by omega
  have hr₀ : 0 < r := by omega
  let σ : ℝ := (p : ℝ)⁻¹ + (q : ℝ)⁻¹ + (r : ℝ)⁻¹
  have hσ : σ < 1 := by simpa only [σ, one_div] using hexp
  let ε : ℝ := (1 - σ) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let k : ℝ := σ * (1 + ε)
  have hk : 0 < 1 - k := by
    have hs := mul_le_mul_of_nonneg_right hσ.le hε.le
    dsimp [k, ε] at *
    nlinarith
  obtain ⟨C, hC, habc⟩ := hABC ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (C ^ (1 - k)⁻¹)
  refine ((Set.finite_lt_nat N).prod ((Set.finite_lt_nat N).prod (Set.finite_lt_nat N))).subset ?_
  rintro ⟨x, y, z⟩ ⟨hx, hy, hz, hxy, hxz, hyz, hsum⟩
  change x ^ p + y ^ q = z ^ r at hsum
  let t : AbcTriple := ⟨x ^ p, y ^ q, z ^ r, pow_pos hx _, pow_pos hy _, hsum,
    (hxy.pow_left p).pow_right q, (hxz.pow_left p).pow_right r, (hyz.pow_left q).pow_right r⟩
  let H : ℝ := (z : ℝ) ^ r
  have hH : 0 < H := by dsimp [H]; positivity
  have hxp : x ^ p ≤ z ^ r := by omega
  have hyq : y ^ q ≤ z ^ r := by omega
  have hX : (x : ℝ) ≤ H ^ (p : ℝ)⁻¹ :=
    nat_le_rpow_of_pow_le hp₀ hH.le (by dsimp [H]; exact_mod_cast hxp)
  have hY : (y : ℝ) ≤ H ^ (q : ℝ)⁻¹ :=
    nat_le_rpow_of_pow_le hq₀ hH.le (by dsimp [H]; exact_mod_cast hyq)
  have hZ : (z : ℝ) ≤ H ^ (r : ℝ)⁻¹ := nat_le_rpow_of_pow_le hr₀ hH.le le_rfl
  have hrad : t.rad ≤ x * y * z := by
    have hpr : (x ^ p * y ^ q * z ^ r).primeFactors = (x * y * z).primeFactors := by
      rw [Nat.primeFactors_mul (mul_ne_zero (pow_ne_zero p hx.ne') (pow_ne_zero q hy.ne')) (pow_ne_zero r hz.ne'),
        Nat.primeFactors_mul (pow_ne_zero p hx.ne') (pow_ne_zero q hy.ne'),
        Nat.primeFactors_mul (mul_ne_zero hx.ne' hy.ne') hz.ne', Nat.primeFactors_mul hx.ne' hy.ne',
        Nat.primeFactors_pow x hp₀.ne', Nat.primeFactors_pow y hq₀.ne', Nat.primeFactors_pow z hr₀.ne']
    rw [t.rad_eq_prod]
    change (∏ l ∈ (x ^ p * y ^ q * z ^ r).primeFactors, l) ≤ x * y * z
    rw [hpr, ← Nat.radical_eq_prod_primeFactors]
    exact Nat.radical_le_self_iff.mpr (by positivity)
  have hradreal : (t.rad : ℝ) ≤ H ^ σ := by
    calc
      (t.rad : ℝ) ≤ (x : ℝ) * y * z := by exact_mod_cast hrad
      _ ≤ (H ^ (p : ℝ)⁻¹ * H ^ (q : ℝ)⁻¹) * H ^ (r : ℝ)⁻¹ := by gcongr
      _ = H ^ σ := by rw [← Real.rpow_add hH, ← Real.rpow_add hH]
  have hheight : H ≤ C * H ^ k := by
    calc
      H = (t.c : ℝ) := by simp [H, t]
      _ ≤ C * (t.rad : ℝ) ^ (1 + ε) := habc t
      _ ≤ C * (H ^ σ) ^ (1 + ε) := by gcongr
      _ = C * H ^ k := by rw [← Real.rpow_mul hH.le]
  have hbound : H ^ (1 - k) ≤ C := by
    rw [Real.rpow_sub hH, Real.rpow_one, div_le_iff₀ (by positivity)]
    exact hheight
  have hsmall : H ≤ C ^ (1 - k)⁻¹ := by
    apply (Real.rpow_le_rpow_iff hH.le (by positivity) hk).mp
    simpa only [Real.rpow_inv_rpow hC.le hk.ne'] using hbound
  have hzheight : z ^ r < N := by
    exact_mod_cast (show (z : ℝ) ^ r < (N : ℝ) from hsmall.trans_lt hN)
  have hxpow : x ≤ x ^ p := Nat.le_of_dvd (pow_pos hx _) (dvd_pow_self _ hp₀.ne')
  have hypow : y ≤ y ^ q := Nat.le_of_dvd (pow_pos hy _) (dvd_pow_self _ hq₀.ne')
  have hzpow : z ≤ z ^ r := Nat.le_of_dvd (pow_pos hz _) (dvd_pow_self _ hr₀.ne')
  exact ⟨hxpow.trans_lt (hxp.trans_lt hzheight), hypow.trans_lt (hyq.trans_lt hzheight),
    hzpow.trans_lt hzheight⟩

end AbcLFunctions
