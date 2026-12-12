import AbcLFunctions.FrickeTwistForm
import AbcLFunctions.TwistCentralValueComparison
import AbcLFunctions.QuadraticSieveSmoothing
import AbcLFunctions.WidthOneCentralSeries

namespace AbcLFunctions
open DirichletSide UpperHalfPlane Finset
open scoped ModularForm MatrixGroups
noncomputable section

private theorem jacobi_coeff_div (F : TateLevelFrickeForms) (E : RationalCurve)
    {d : ℕ} (hd : Squarefree d) (n : ℕ) :
    squarefreeJacobiChar d (n : ZMod d) * (qExpansion 1 (F.form E)).coeff n / n =
      sieveTerm E n d := by
  rw [← Int.cast_natCast, squarefreeJacobiChar_intCast hd, F.coeff_eq]
  simp only [sieveTerm, rationalUnitaryCoeff, div_div, ← sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  ring

private theorem dyadic_level_sqrt (N d : ℕ) :
    Real.sqrt ((N*d^2 : ℕ) : ℝ) = (d:ℝ)*Real.sqrt N := by
  push_cast
  rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _),mul_comm]

private theorem dyadic_twist_norm_sum {region : ℝ → ℝ → Prop} (HB : QuadraticLargeSieveOn region)
    {ν : ℝ} (hν : 0 < ν) {K : ℝ} (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D : ℝ) (rows : Finset ℕ) (v : ℕ → ℝ),
      1 ≤ D → (∀ x, D*Real.sqrt (curveAlgorithmicConductor E) ≤ x → region D x) →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ d ∈ rows, v d ≤ K*(2*(curveAlgorithmicConductor E:ℝ))^(ν/2) *
        ‖∑' n : ℕ, (Real.exp (-(2*Real.pi/((d:ℝ)*Real.sqrt (curveAlgorithmicConductor E)))*n):ℂ) *
          sieveTerm E n d‖) →
      ∑ d ∈ rows, v d ≤ C*(curveAlgorithmicConductor E:ℝ)^(1/4+ν)*D^(1+ν) := by
  obtain ⟨B,hB,hb⟩ := elliptic_jacobi_smoothed_dyadic_on HB (half_pos hν)
  refine ⟨K*2^(ν/2)*B,by positivity,?_⟩
  intro E D rows v hD hregion hr hv
  let Q : ℝ := curveAlgorithmicConductor E
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (curveAlgorithmicConductor_ne_zero E)
  have hQp := zero_lt_one.trans_le hQ
  have hpow := Real.rpow_le_rpow_of_exponent_le hD (show 1+ν/2 ≤ 1+ν by linarith)
  calc
    _ ≤ _ := sum_le_sum hv
    _ ≤ K*(2*Q)^(ν/2)*(B*Q^(1/4+ν/2)*D^(1+ν/2)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hb E D Q rows hD hQ hregion hr) (by positivity)
    _ ≤ K*(2*Q)^(ν/2)*(B*Q^(1/4+ν/2)*D^(1+ν)) := by gcongr
    _ = _ := by
      change _ = K*2^(ν/2)*B*Q^(1/4+ν)*D^(1+ν)
      have hh : Q^(1/4+ν) = Q^(ν/2)*Q^(1/4+ν/2) := by
        rw [← Real.rpow_add hQp]
        congr 1
        ring
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hQp.le,hh]
      ring

/-- The dyadic moment for signed fundamental parameters of absolute value d,
with a constant independent of the base elliptic curve and of the chosen rows. -/
theorem canonical_twist_dyadic_moment_on (F : TateLevelFrickeForms)
    {region : ℝ → ℝ → Prop} (HB : QuadraticLargeSieveOn region) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D : ℝ) (rows : Finset ℕ) (t : ℕ → ℤ),
      1 ≤ D → (∀ x, D*Real.sqrt (curveAlgorithmicConductor E) ≤ x → region D x) →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ d ∈ rows, (t d).natAbs = d ∧ t d % 4 = 1 ∧ d.Coprime (curveAlgorithmicConductor E)) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt E (t d)) 1‖ ≤
        C*(curveAlgorithmicConductor E:ℝ)^(1/4+ν)*D^(1+ν) := by
  obtain ⟨K,hK,hcomp⟩ := frickeTwistForm_center_norm F (half_pos hν)
  obtain ⟨C,hC,hsum⟩ := dyadic_twist_norm_sum HB hν (mul_pos hK (by norm_num : (0:ℝ)<2))
  refine ⟨C,hC,?_⟩
  intro E D rows t hD hregion hr ht
  apply hsum E D rows _ hD hregion hr
  intro d hd
  obtain ⟨ha,ht₄,hcop⟩ := ht d hd
  obtain ⟨hodd,hsq,-⟩ := hr d hd
  let N := curveAlgorithmicConductor E
  let χ := squarefreeJacobiChar d
  let : NeZero N := ⟨curveAlgorithmicConductor_ne_zero E⟩
  let : NeZero d := ⟨hsq.ne_zero⟩
  obtain ⟨Γ,hΓ,dΓ,hw,g,hg,hgW⟩ := exists_quadraticTwist_frickeForm (N := N)
    hcop.symm χ (squarefreeJacobiChar_isPrimitive hsq hodd) (squarefreeJacobiChar_quadratic d)
    (F.form E) (F.eigenvalue E) (F.fricke_eq E)
  let := hΓ
  let := dΓ
  let twistEigenvalue := F.eigenvalue E * χ (-(N:ZMod d))
  have he : ‖twistEigenvalue‖ ≤ 1 := by
    dsimp only [twistEigenvalue]
    rw [norm_mul, show ‖F.eigenvalue E‖ = 1 from F.bsdFrickeForms.norm_eigenvalue E,one_mul]
    exact χ.norm_le_one _
  have hsign : ‖1-twistEigenvalue‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hcoeff (n : ℕ) (hn : n ≠ 0) : ‖(qExpansion 1 g).coeff n‖ ≤ (n:ℝ)^3 := by
    rw [hg,F.coeff_eq,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans
      (norm_rationalLFunction_le_cube E hn)
  have hval := widthOne_centralValue_eq_smoothed_series g hw twistEigenvalue hgW hcoeff
  have hbound := hcomp E ht₄ (by rw [ha]; exact hsq) hw g (by rw [ha]; exact hg)
  let S := ∑' n : ℕ, (Real.exp (-(2*Real.pi/((d:ℝ)*Real.sqrt N))*n):ℂ) * sieveTerm E n d
  have hseries : ModularForm.L (by decide : (0:ℤ)<2) g 1 = (1-twistEigenvalue)*S := by
    rw [hval]
    congr 1
    apply tsum_congr
    intro n
    rw [hg,dyadic_level_sqrt, jacobi_coeff_div F E hsq n, mul_comm]
  rw [hseries,norm_mul] at hbound
  calc
    _ ≤ _ := hbound
    _ ≤ K*(2*(N:ℝ))^(ν/2)*(2*‖S‖) := by gcongr
    _ = _ := by change _ = K*2*(2*(N:ℝ))^(ν/2)*‖S‖; ring

/-- The dyadic moment for signed fundamental parameters of absolute value d,
with a constant independent of the base elliptic curve and of the chosen rows. -/
theorem canonical_twist_dyadic_moment (F : TateLevelFrickeForms)
    (HB : HeathBrownQuadraticLargeSieve) {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D : ℝ) (rows : Finset ℕ) (t : ℕ → ℤ),
      1 ≤ D → (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ d ∈ rows, (t d).natAbs = d ∧ t d % 4 = 1 ∧ d.Coprime (curveAlgorithmicConductor E)) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt E (t d)) 1‖ ≤
        C*(curveAlgorithmicConductor E:ℝ)^(1/4+ν)*D^(1+ν) := by
  obtain ⟨K,hK,h⟩ := canonical_twist_dyadic_moment_on F (quadraticLargeSieveOn_univ HB) hν
  exact ⟨K,hK,fun E D rows t hD => h E D rows t hD (fun _ _ => trivial)⟩

/-- For D ≤ √N the dyadic central-value estimate uses the exact-level
modular attachment and the proved primitive-character sieve. -/
theorem canonical_twist_dyadic_moment_of_le_sqrt (F : TateLevelFrickeForms)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (E : RationalCurve) (D : ℝ) (rows : Finset ℕ) (t : ℕ → ℤ),
      1 ≤ D → D ≤ Real.sqrt (curveAlgorithmicConductor E) →
      (∀ d ∈ rows, Odd d ∧ Squarefree d ∧ D ≤ d ∧ (d:ℝ) < 2*D) →
      (∀ d ∈ rows, (t d).natAbs = d ∧ t d % 4 = 1 ∧ d.Coprime (curveAlgorithmicConductor E)) →
      ∑ d ∈ rows, ‖F.bsdInvariants.lFunction (twistAt E (t d)) 1‖ ≤
        C*(curveAlgorithmicConductor E:ℝ)^(1/4+ν)*D^(1+ν) := by
  obtain ⟨K,hK,h⟩ := canonical_twist_dyadic_moment_on F
    (region := fun D x => D^2 ≤ x ∨ x^2 ≤ D) (fun _ he => heathBrown_of_square_separation he) hν
  refine ⟨K,hK,?_⟩
  intro E D rows t hD hDQ
  apply h E D rows t hD
  intro x hx
  exact Or.inl ((by simpa [sq] using mul_le_mul_of_nonneg_left hDQ (by linarith : 0 ≤ D) :
    D^2 ≤ D*Real.sqrt (curveAlgorithmicConductor E)).trans hx)

end
end AbcLFunctions
