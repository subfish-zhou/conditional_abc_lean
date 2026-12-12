import AbcLFunctions.AdjointFiniteMultiplier
import AbcLFunctions.WatkinsEulerFourthPower

/-! The scalar adjoint root number is a sign, by reflecting twice on the overlap. -/
namespace AbcLFunctions
open Complex Filter Set
open scoped Topology
noncomputable section

private theorem adjointGamma_ne_zero_of_re_pos {u : ℂ} (hu : 0 < u.re) : adjointGamma u ≠ 0 := by
  unfold adjointGamma
  apply mul_ne_zero <;> apply Gamma_ne_zero_of_re_pos <;> simp only [div_ofNat_re,add_re,one_re] <;> linarith

private theorem adjointReflected_twice {Q : ℝ} (hQ : 0 < Q) (ε : ℂ) (L : ℂ → ℂ)
    {u : ℂ} (hlo : 0 < u.re) (hhi : u.re < 1) :
    adjointReflected Q ε (adjointReflected Q ε L) u = ε^2 * L u := by
  have hflip : 0 < (1-u).re := by simp only [sub_re,one_re]; linarith
  let b : ℂ := ((Q / (4 * Real.pi^3) : ℝ) : ℂ)
  have hb : b ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hpow : b^(1/2-u) * b^(1/2-(1-u)) = 1 := by
    rw [← cpow_add _ _ hb, show (1/2-u) + (1/2-(1-u)) = 0 by ring, cpow_zero]
  have hγ : adjointGamma (1-u) / adjointGamma u * (adjointGamma u / adjointGamma (1-u)) = 1 := by
    field_simp [adjointGamma_ne_zero_of_re_pos hlo,adjointGamma_ne_zero_of_re_pos hflip]
  unfold adjointReflected
  change ε*b^_*_*(ε*b^_*_*_) = _
  rw [show 1-(1-u)=u by ring]
  calc
    _ = ε^2 * L u * (b^(1/2-u) * b^(1/2-(1-u))) *
      (adjointGamma (1-u) / adjointGamma u * (adjointGamma u / adjointGamma (1-u))) := by ring
    _ = _ := by rw [hpow,hγ]; ring

/-- The actual Euler product and the overlap equation force the unit scalar to be a sign. -/
theorem AdjointOverlapReflection.eq_one_or_neg_one {F : TateLevelFrickeForms}
    {S : ActualSectorContinuations F.bsdInvariants} {E : RationalCurve} {Q : ℕ} (hQ : 0 < Q)
    {R : AdjointRamifiedFactors F.bsdInvariants E} {ε : ℂ} (hr : AdjointOverlapReflection F S E Q R ε) :
    ε = 1 ∨ ε = -1 := by
  let L := R.rightBranch (F := F) S
  let roots := actualAdjointRoots (I := F.bsdInvariants) E R.root
  obtain ⟨ha,B,hB⟩ := actualAdjointRight_spec (S.doubleDirichlet F.conductor_dvd_twice) F E
    (F.conductor_dvd_twice E) R.root R.bad_norm
  change AnalyticOnNhd ℂ L {z : ℂ | 0 < z.re} at ha
  let t := max 1 B + 1
  have hB' : B < (t:ℂ).re := (le_max_right _ _).trans_lt (lt_add_one _)
  have h1 : 1 < (t:ℂ).re := (le_max_left _ _).trans_lt (lt_add_one _)
  have hprod : HasProd (fun p : Nat.Primes => symmetricSquareEulerFactor roots p t) (L t) := by
    change HasProd _ (actualAdjointRight _ _ _ _ _ _ (t:ℂ))
    rw [hB t hB']
    exact (multipliable_symmetricSquareEulerFactor roots R.degree_le R.root_norm h1).hasProd
  have hn := eulerProduct_ne_zero_of_bounded_degree roots 3 R.degree_le R.root_norm h1 hprod
  have hnear : L =ᶠ[𝓝 (1/2:ℂ)] fun u => ε^2 * L u := by
    have hlo : 0 < (1/2:ℂ).re := by norm_num
    have hhi : (1/2:ℂ).re < 1 := by norm_num
    filter_upwards [(isOpen_lt (continuous_const (y := (0:ℝ))) continuous_re).mem_nhds hlo,
      (isOpen_lt continuous_re (continuous_const (y := (1:ℝ)))).mem_nhds hhi] with u h0 h1
    have hflip₀ : 0 < (1-u).re := by simp only [sub_re,one_re]; linarith
    have hflip₁ : (1-u).re < 1 := by simp only [sub_re,one_re]; linarith
    calc
      L u = adjointReflected Q ε L u := hr u h0 h1
      _ = adjointReflected Q ε (adjointReflected Q ε L) u :=
        congrArg (fun v => ε * _ ^ (1/2-u) * (adjointGamma (1-u) / adjointGamma u) * v) (hr (1-u) hflip₀ hflip₁)
      _ = _ := adjointReflected_twice (by exact_mod_cast hQ) ε L h0 h1
  have he := ha.eqOn_of_preconnected_of_eventuallyEq (fun z hz => (analyticAt_const (v := ε^2)).mul (ha z hz))
    (convex_halfSpace_re_gt (0:ℝ)).isPreconnected (show 0 < (1/2:ℂ).re by norm_num) hnear (show (t:ℂ) ∈ {z : ℂ | 0 < z.re} from zero_lt_one.trans h1)
  change L t = ε^2 * L t at he
  exact sq_eq_one_iff.mp (mul_right_cancel₀ hn (he.symm.trans (one_mul _).symm))

theorem AdjointOverlapReflection.norm_eq_one {F : TateLevelFrickeForms}
    {S : ActualSectorContinuations F.bsdInvariants} {E : RationalCurve} {Q : ℕ} (hQ : 0 < Q)
    {R : AdjointRamifiedFactors F.bsdInvariants E} {ε : ℂ} (hr : AdjointOverlapReflection F S E Q R ε) :
    ‖ε‖ = 1 := by
  rcases hr.eq_one_or_neg_one hQ with h | h <;> simp [h]

end
end AbcLFunctions
