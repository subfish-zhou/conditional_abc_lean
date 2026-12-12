import AbcLFunctions.JacobiSigmaThreeKappa
import AbcLFunctions.JacobiMainRectangle

namespace AbcLFunctions.HeathBrown
open Finset ArithmeticFunction DirichletSide
noncomputable section

/-- The full zero mode of one signed branch, including the first Poisson
coefficient and both scale factors. I denotes the common half-line integral. -/
def sigmaThreeZeroBranch (M : ℝ) (I : ℂ) (e b q : ℕ) [NeZero q] (α : ℤ) : ℂ :=
  let A := M/e/q
  let X := Real.sqrt (1/((b:ℝ)*A))
  (moebius e:ℂ)*(jacobiSym e q:ℂ)*(A:ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar*
    ((jacobiSym (α*b) q:ℂ)*((((q.totient:ℂ)/q)*X*(sigmaThreePhase α*I))/2))

private theorem zero_scale {M : ℝ} (hM : 0<M) {e q b : ℕ} (he : 0<e) (hq : 0<q) (hb : 0<b) :
    (M/e/q)*Real.sqrt (1/((b:ℝ)*(M/e/q))) =
      Real.sqrt M/Real.sqrt e/Real.sqrt q/Real.sqrt b := by
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _),Real.sq_sqrt hM.le,
    Real.sq_sqrt (by positivity : 0≤1/((b:ℝ)*(M/e/q)))]
  field_simp

private theorem zero_branch_factored {M : ℝ} (hM : 0<M) (I : ℂ) {e b q : ℕ} [NeZero q]
    (he : 0<e) (hb : 0<b) (α : ℤ) :
    sigmaThreeZeroBranch M I e b q α =
      (((Real.sqrt M:ℂ)*I/2)*((q.totient:ℂ)/q)/(Real.sqrt q:ℂ))*
        gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar *
        ((moebius e:ℂ)*mainJacobiWeight q e) *
        ((jacobiSym α q:ℂ)*sigmaThreePhase α) *mainJacobiWeight q b := by
  have hs := congrArg Complex.ofReal (zero_scale hM he (NeZero.pos q) hb)
  let A := M/e/q
  let X := Real.sqrt (1/((b:ℝ)*A))
  change ((A*X:ℝ):ℂ) = _ at hs
  push_cast at hs
  unfold sigmaThreeZeroBranch
  rw [jacobiSym.mul_left,Int.cast_mul]
  change _ * _ * (A:ℂ) * _ * (_ * (_ * (X:ℂ) * _ / 2)) = _
  unfold mainJacobiWeight
  linear_combination (norm:=ring_nf)
    (moebius e:ℂ)*(jacobiSym e q:ℂ)*gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar*
    (jacobiSym α q:ℂ)*(jacobiSym b q:ℂ)*((q.totient:ℂ)/q)*sigmaThreePhase α*I/2*hs

/-- Summing the actual zero modes over b, e and all four signed branches
gives exactly the kernel in the previously formalized M₃−M₄ comparison. -/
theorem sigmaThree_zero_modes {M : ℝ} (hM : 0<M) (I : ℂ) (K : ℕ) {Δ q : ℕ} [NeZero q]
    (hq : Squarefree q) (ho : Odd q) (hd : Odd Δ) :
    (∑ e∈(2*Δ).divisors, ∑ i : Bool,∑ b∈sigmaThreeRows K,
      let α : ℤ := if i then 2 else 1
      sigmaThreeZeroBranch M I e b q α+sigmaThreeZeroBranch M I e b q (-α)) =
      (((Real.sqrt M:ℂ)*I/2)*((q.totient:ℂ)/q))*leadingThree Δ K q := by
  let J := (((Real.sqrt M:ℂ)*I/2)*((q.totient:ℂ)/q))
  let τ := gaussSum (squarefreeJacobiChar q) ZMod.stdAddChar
  let E (e : ℕ) := (moebius e:ℂ)*mainJacobiWeight q e
  let F (i : Bool) : ℂ :=
    let α : ℤ := if i then 2 else 1
    (jacobiSym α q:ℂ)*sigmaThreePhase α + (jacobiSym (-α) q:ℂ)*sigmaThreePhase (-α)
  let B := ∑ b∈sigmaThreeRows K,mainJacobiWeight q b
  let κ := ∏ p∈Δ.primeFactors,(1-mainJacobiWeight q p)
  have hr : sigmaThreeRows K = (Icc 1 K).filter (fun b => Squarefree b ∧ Odd b) := by
    ext b
    simp only [sigmaThreeRows, Nat.floor_natCast, mem_filter, mem_Icc]
    tauto
  have hk := sigmaThree_zero_kappa hq ho hd
  change τ * (∑ e∈(2*Δ).divisors,E e) * (∑ i,F i)=(Real.sqrt q:ℂ)*κ at hk
  have hs : (Real.sqrt q:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos q))).ne'
  calc
    _ = ∑ e∈(2*Δ).divisors,∑ i : Bool,∑ b∈sigmaThreeRows K,
        (J/(Real.sqrt q:ℂ))*τ*E e*F i*mainJacobiWeight q b := by
      apply sum_congr rfl
      intro e he
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro b hb
      have hp := (mem_Icc.mp (mem_filter.mp hb).1).1
      simp only [zero_branch_factored hM I (Nat.pos_of_mem_divisors he) hp,F,E,τ,J]
      ring
    _ = (J/(Real.sqrt q:ℂ))*(τ*(∑ e∈(2*Δ).divisors,E e)*(∑ i,F i))*B := by
      dsimp only [B]
      simp only [←mul_sum,←sum_mul]
      ring
    _ = _ := by
      rw [hk]
      unfold leadingThree
      dsimp only [B,κ,J]
      rw [hr]
      field_simp

/-- The zero modes of the original coefficient quadratic form give M₃, including
the totient density and the common normalization used in the M₃−M₄ estimate. -/
theorem sigmaThree_zero_form {M : ℝ} (hM : 0 < M) (I : ℂ) (K : ℕ) {Δ : ℕ} (hd : Odd Δ)
    (cols : Finset ℕ) (a : ℕ → ℂ) (hc : ∀ n ∈ cols, Squarefree n ∧ Odd n) :
    sigmaThreeForm cols a (fun q => if h : q = 0 then 0 else
      letI : NeZero q := ⟨h⟩
      ∑ e ∈ (2*Δ).divisors, ∑ i : Bool, ∑ b ∈ sigmaThreeRows K,
        let α : ℤ := if i then 2 else 1
        sigmaThreeZeroBranch M I e b q α + sigmaThreeZeroBranch M I e b q (-α)) =
      ((Real.sqrt M : ℂ) * I / 2) * leadingForm cols a (leadingThree Δ K) := by
  unfold sigmaThreeForm leadingForm
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  by_cases hmn : m.Coprime n
  · have hs := (Nat.squarefree_mul hmn).mpr ⟨(hc m hm).1, (hc n hn).1⟩
    let : NeZero (m*n) := ⟨hs.ne_zero⟩
    simp only [ite_eq_left hmn, dite_eq_right hs.ne_zero]
    rw [sigmaThree_zero_modes hM I K hs ((hc m hm).2.mul (hc n hn).2) hd, Nat.cast_mul]
    ring
  · simp [hmn]

end
end AbcLFunctions.HeathBrown
