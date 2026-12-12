import AbcLFunctions.JacobiSigmaFourError
import AbcLFunctions.DirichletRearrangement

namespace AbcLFunctions.HeathBrown
open Finset DirichletSide
open scoped SchwartzMap
noncomputable section

/-- Reindex a summable function on positive integers by its canonical
squarefree part v in a given finite set and its positive square factor u. -/
theorem sum_by_squarefree_part (rows : Finset ℕ) (hr : ∀ v∈rows,Squarefree v)
    (f : ℕ → ℂ) (hf : Summable f) (h0 : f 0=0)
    (hs : ∀ n, f n≠0 → squarefreePart n∈rows) :
    ∑' n,f n = ∑ v∈rows,∑' u : ℕ,f (v*u^2) := by
  let g (p : rows × {u : ℕ // 0<u}) := p.1.val*p.2.val^2
  have hparts (p : rows × {u : ℕ // 0<u}) :
      squarefreePart (g p)=p.1.val ∧ squarePart (g p)=p.2.val := by
    let z : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1*i.2).Coprime 1} :=
      ⟨(p.1.val,p.2.val),hr _ p.1.property,p.2.property,Nat.coprime_one_right _⟩
    exact Prod.mk.inj (congrArg Subtype.val ((squarefreeIndexEquiv 1).left_inv z))
  have hinj : Function.Injective g := by
    intro p q h
    exact Prod.ext (Subtype.ext ((hparts p).1.symm.trans ((congrArg squarefreePart h).trans (hparts q).1)))
      (Subtype.ext ((hparts p).2.symm.trans ((congrArg squarePart h).trans (hparts q).2)))
  have hsup : Function.support f ⊆ Set.range g := by
    intro n hn
    have hn₀ : n ≠ 0 := fun h => hn (h ▸ h0)
    exact ⟨(⟨squarefreePart n,hs n hn⟩,⟨squarePart n,Nat.pos_of_ne_zero (squarePart_ne_zero _)⟩),
      squarefreePart_mul_squarePart n hn₀⟩
  rw [←hinj.tsum_eq hsup]
  change ∑' p,(f ∘ g) p = _
  rw [(hf.comp_injective hinj).tsum_prod,←Finset.tsum_subtype rows (fun v => ∑' u : ℕ,f (v*u^2))]
  apply tsum_congr
  intro v
  exact (Subtype.val_injective (p:=fun u : ℕ => 0<u)).tsum_eq (f:=fun u => f (v.val*u^2)) (fun u hu =>
    ⟨⟨u,Nat.pos_of_ne_zero (fun hz => hu (by simp [hz,h0]))⟩,rfl⟩)

/-- The row of (13) for a fixed conductor q after the common column
factor Δ has been identified. The squarefree cutoff acts on the original r. -/
def sigmaFourOriginalKernel (W : 𝓢(ℝ,ℂ)) (M : ℝ) (K Δ q : ℕ) : ℂ :=
  ∑' r : ℕ, if Odd r ∧ squarefreePart r≤K then
    W ((r:ℝ)/M)*(jacobiSym r (Δ^2*q):ℂ) else 0

private theorem jacobi_square_factor {v u q Δ : ℕ} (hq : 0<q) (hΔ : 0<Δ) :
    (jacobiSym (v*u^2:ℕ) (Δ^2*q):ℂ) =
      if (v*u).Coprime Δ ∧ u.Coprime q then (jacobiSym v q:ℂ) else 0 := by
  have hd := jacobiSym.mul_right' (v*u^2:ℕ) (pow_pos hΔ 2).ne' hq.ne'
  have hd₂ := jacobiSym.pow_right (v*u^2:ℕ) Δ 2
  have hvc : (v*u^2).Coprime Δ ↔ (v*u).Coprime Δ := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_pow_left_iff (by decide : 0<2)]
  have hvq : (jacobiSym (v*u^2:ℕ) q:ℂ) = if u.Coprime q then (jacobiSym v q:ℂ) else 0 := by
    push_cast
    rw [jacobiSym.mul_left,Int.cast_mul]
    by_cases h : u.Coprime q
    · rw [ite_eq_left h,jacobiSym.sq_one' (by simpa only [Int.gcd_natCast_natCast] using h)]
      simp
    · rw [ite_eq_right h,jacobiSym.pow_left,((jacobiSym.eq_zero_iff (a:=(u:ℤ))).mpr ⟨hq.ne',by
          simpa only [Int.gcd_natCast_natCast] using h⟩)]
      norm_num
  rw [hd,Int.cast_mul,hvq,hd₂]
  by_cases h : (v*u).Coprime Δ
  · have hj := jacobiSym.sq_one (a:=((v*u^2:ℕ):ℤ)) (b:=Δ)
      (by simpa only [Int.gcd_natCast_natCast] using hvc.mpr h)
    rw [hj]
    simp only [Int.cast_one,one_mul,and_iff_right h]
  · have hj := (jacobiSym.eq_zero_iff (a:=((v*u^2:ℕ):ℤ))).mpr ⟨hΔ.ne',by
      simpa only [Int.gcd_natCast_natCast] using (fun h' => h (hvc.mp h'))⟩
    rw [hj]
    simp [h]

/-- Exact reindexing of the r sum in (13); all coprimality and parity
conditions match the Σ₅ kernel. -/
theorem sigmaFourOriginalKernel_eq (W : 𝓢(ℝ,ℂ)) {M : ℝ} (hM : 0<M) (K : ℕ)
    {Δ q : ℕ} (hΔ : 0<Δ) (hq : 0<q) :
    sigmaFourOriginalKernel W M K Δ q =
      ∑ v∈(Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v),
        (jacobiSym v q:ℂ)*sigmaFive W M Δ q v := by
  let rows := (Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v)
  let f (r : ℕ) : ℂ := if Odd r ∧ squarefreePart r≤K then
    W ((r:ℝ)/M)*(jacobiSym r (Δ^2*q):ℂ) else 0
  have hf0 : f 0=0 := by simp [f]
  have hf : Summable f := by
    apply Summable.of_norm
    have h := (schwartz_summable_scaled_lattice W hM).norm.comp_injective Int.ofNat_injective
    apply h.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro r
    change ‖f r‖≤‖W (((r:ℤ):ℝ)/M)‖
    dsimp only [f]
    push_cast
    split_ifs
    · rw [norm_mul]
      apply mul_le_of_le_one_right (norm_nonneg _)
      rcases jacobiSym.trichotomy r (Δ^2*q) with h|h|h <;> rw [h] <;> norm_num
    · simp
  have hs (r : ℕ) (hn : f r≠0) : squarefreePart r∈rows := by
    have hr₀ : r≠0 := fun h => hn (h ▸ hf0)
    by_cases h : Odd r ∧ squarefreePart r≤K
    · have hco : r.Coprime (Δ^2*q) := by
        by_contra! hnc
        have hj := (jacobiSym.eq_zero_iff (a:=(r:ℤ))).mpr ⟨(mul_pos (pow_pos hΔ 2) hq).ne',by
          simpa only [Int.gcd_natCast_natCast] using hnc⟩
        exact hn (by simp [f,h,hj])
      have hδ : Δ∣Δ^2*q := dvd_trans (by rw [sq];exact dvd_mul_right ..) (dvd_mul_right ..)
      have hd := squarefreePart_dvd r hr₀
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (squarefree_squarefreePart _).ne_zero,h.2⟩,
        squarefree_squarefreePart _,(hco.coprime_dvd_left hd).coprime_dvd_right hδ,h.1.of_dvd_nat hd⟩
    · exact False.elim (hn (by simp [f,h]))
  change ∑' r,f r = _
  rw [sum_by_squarefree_part rows (fun _ h => (mem_filter.mp h).2.1) f hf hf0 hs]
  apply sum_congr rfl
  intro v hv
  obtain ⟨hvk,hvs,hvd,hvo⟩ := mem_filter.mp hv
  unfold sigmaFive
  rw [←tsum_mul_left]
  apply tsum_congr
  intro u
  by_cases hu : u=0
  · simp [hu,hf0,show 2*q*Δ ≠ 1 by have := Nat.mul_pos hq hΔ;rw [mul_assoc];omega]
  · let z : {i : ℕ × ℕ // Squarefree i.1 ∧ 0 < i.2 ∧ (i.1*i.2).Coprime 1} :=
      ⟨(v,u),hvs,Nat.pos_of_ne_zero hu,Nat.coprime_one_right _⟩
    have hpart : squarefreePart (v*u^2)=v :=
      (Prod.mk.inj (congrArg Subtype.val ((squarefreeIndexEquiv 1).left_inv z))).1
    have hodd : Odd (v*u^2) ↔ Odd u := by rw [sq];simp only [Nat.odd_mul,hvo,true_and,and_self]
    have hco : (2*q*Δ).Coprime u ↔ Odd u ∧ u.Coprime q ∧ u.Coprime Δ := by
      rw [Nat.coprime_comm,Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right,Nat.coprime_two_right,and_assoc]
    dsimp only [f]
    rw [hpart,jacobi_square_factor hq hΔ]
    simp only [hodd,(mem_Icc.mp hvk).2,and_true,Nat.coprime_mul_iff_left,hco,
      Nat.cast_mul,Nat.cast_pow]
    split_ifs <;> first | exact mul_comm .. | solve | simp | tauto

/-- The original Σ₄ character sum of (13) on the columns divided by Δ. -/
def sigmaFourOriginal (W : 𝓢(ℝ,ℂ)) (M : ℝ) (K Δ : ℕ) (cols : Finset ℕ) (a : ℕ → ℂ) : ℂ :=
  ∑ m∈cols,∑ n∈cols, if m.Coprime n then
    a m*star (a n)*sigmaFourOriginalKernel W M K Δ (m*n) else 0

theorem sigmaFourOriginal_eq_box (W : 𝓢(ℝ,ℂ)) {M : ℝ} (hM : 0<M) (K : ℕ) {Δ : ℕ}
    (hd : 0<Δ) (cols : Finset ℕ) (a : ℕ → ℂ) (hc : ∀ n∈cols,0<n) :
    sigmaFourOriginal W M K Δ cols a =
      sigmaFourBox ((Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v))
        cols a (fun v q => sigmaFive W M Δ q v) := by
  unfold sigmaFourOriginal sigmaFourBox
  rw [sum_comm (s:=(Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v))]
  apply sum_congr rfl
  intro m hm
  rw [sum_comm (s:=(Icc 1 K).filter (fun v => Squarefree v ∧ v.Coprime Δ ∧ Odd v))]
  apply sum_congr rfl
  intro n hn
  by_cases h : m.Coprime n
  · simp only [ite_eq_left h]
    rw [sigmaFourOriginalKernel_eq W hM K hd (mul_pos (hc m hm) (hc n hn)),mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  · simp [h]

end
end AbcLFunctions.HeathBrown
