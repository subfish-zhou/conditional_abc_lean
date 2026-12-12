import AbcLFunctions.Curves

namespace AbcLFunctions
open UniqueFactorizationMonoid

/-- The primitive positive solutions of the generalized Fermat equation in the introduction. -/
def generalizedFermatSolutions (p q r : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {s | 0 < s.1 ∧ 0 < s.2.1 ∧ 0 < s.2.2 ∧ s.1.Coprime s.2.1 ∧
    s.1.Coprime s.2.2 ∧ s.2.1.Coprime s.2.2 ∧ s.1^p + s.2.1^q = s.2.2^r}

private theorem radical_powers_le {x y z p q r : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    radical (x^p*y^q*z^r) ≤ x*y*z := by
  have h (a n : ℕ) : radical (a^n) ∣ a := radical_pow_dvd.trans radical_dvd_self
  apply Nat.le_of_dvd (by positivity)
  exact radical_mul_dvd.trans (mul_dvd_mul
    (radical_mul_dvd.trans (mul_dvd_mul (h x p) (h y q))) (h z r))

private theorem root_bound {x n : ℕ} {H : ℝ} (hn : 0 < n) (h : (x : ℝ)^n ≤ H) :
    (x : ℝ) ≤ H^((n : ℝ)⁻¹) := by
  apply (Real.le_rpow_inv_iff_of_pos (by positivity) ((pow_nonneg (Nat.cast_nonneg x) n).trans h)
    (Nat.cast_pos.mpr hn)).2
  simpa only [Real.rpow_natCast] using h

/-- The abc conjecture implies finiteness at every fixed hyperbolic signature,
as asserted in the introduction (TeX lines 277–282). -/
theorem finite_generalizedFermatSolutions_of_abc (abc : AbcConjecture) {p q r : ℕ}
    (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (hs : (p : ℝ)⁻¹ + (q : ℝ)⁻¹ + (r : ℝ)⁻¹ < 1) :
    (generalizedFermatSolutions p q r).Finite := by
  let s : ℝ := (p : ℝ)⁻¹ + (q : ℝ)⁻¹ + (r : ℝ)⁻¹
  let ε := (1-s)/2
  have hs' : s < 1 := hs
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hg : 0 < 1-s*(1+ε) := by nlinarith [mul_pos (sub_pos.mpr hs') hε, hε, show 2*ε=1-s by dsimp [ε]; ring]
  obtain ⟨C,hC,hbound⟩ := abc ε hε
  obtain ⟨B,hB⟩ := exists_nat_gt (C^((1-s*(1+ε))⁻¹))
  apply ((Set.finite_Iio B).prod ((Set.finite_Iio B).prod (Set.finite_Iio B))).subset
  rintro ⟨x,y,z⟩ ⟨hx,hy,hz,hxy,hxz,hyz,he⟩
  change x^p + y^q = z^r at he
  let t : AbcTriple := ⟨x^p,y^q,z^r,pow_pos hx _,pow_pos hy _,he,
    (hxy.pow_left _).pow_right _,(hxz.pow_left _).pow_right _,(hyz.pow_left _).pow_right _⟩
  let H := (z : ℝ)^r
  have hH : 0 < H := pow_pos (Nat.cast_pos.mpr hz) _
  have hxH : x^p ≤ z^r := by omega
  have hyH : y^q ≤ z^r := by omega
  have hxyz : (x : ℝ)*y*z ≤ H^s := by
    dsimp only [s]
    rw [Real.rpow_add hH,Real.rpow_add hH]
    exact mul_le_mul (mul_le_mul (root_bound (by omega : 0 < p) (by dsimp [H]; exact_mod_cast hxH : (x : ℝ)^p ≤ H))
      (root_bound (by omega : 0 < q) (by dsimp [H]; exact_mod_cast hyH)) (by positivity) (by positivity))
      (root_bound (by omega : 0 < r) (le_refl H)) (by positivity) (by positivity)
  have hrad : (t.rad : ℝ) ≤ H^s :=
    le_trans (by exact_mod_cast (radical_powers_le (p := p) (q := q) (r := r) hx hy hz)) hxyz
  have hmain : H ≤ C*H^(s*(1+ε)) := by
    rw [Real.rpow_mul hH.le]
    exact (show H ≤ C*(t.rad : ℝ)^(1+ε) by simpa [t,H] using hbound t).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hrad (by positivity)) hC.le)
  have hpow : H^(1-s*(1+ε)) ≤ C := by
    rwa [Real.rpow_sub hH,Real.rpow_one,div_le_iff₀ (Real.rpow_pos_of_pos hH _)]
  have hHB : z^r < B := by
    have := ((Real.le_rpow_inv_iff_of_pos hH.le hC.le hg).2 hpow).trans_lt hB
    dsimp only [H] at this
    exact_mod_cast this
  exact ⟨(le_self_pow₀ hx (by omega : p ≠ 0)).trans_lt (hxH.trans_lt hHB),
    (le_self_pow₀ hy (by omega : q ≠ 0)).trans_lt (hyH.trans_lt hHB),
    (le_self_pow₀ hz (by omega : r ≠ 0)).trans_lt hHB⟩

end AbcLFunctions
