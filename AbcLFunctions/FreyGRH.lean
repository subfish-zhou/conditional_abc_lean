import AbcLFunctions.ZeroFreeDisc
import AbcLFunctions.FreyLFunctionDisks
import AbcLFunctions.FreyEffectiveEndpoints

namespace AbcLFunctions
noncomputable section

/-- Weight-two GRH in the arithmetic normalization. The gamma factor has its
poles at the nonpositive integers, and the critical line is Re s = 1. -/
def EllipticGRH (L : ℂ → ℂ) : Prop :=
  ∀ s, L s = 0 → s.re = 1 ∨ ∃ n : ℕ, s = -(n:ℂ)

theorem EllipticGRH.nonzero_right {L : ℂ → ℂ} (h : EllipticGRH L)
    {s : ℂ} (hs : 1 < s.re) : L s ≠ 0 := by
  intro hz
  rcases h s hz with he | ⟨n,rfl⟩
  · linarith
  · simp only [Complex.neg_re,Complex.natCast_re] at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- For any family the zero-free half-plane supplies the central-value
conductor bound with constants uniform in the whole family. -/
theorem RationalFrickeForms.central_subpower_of_grh {I : CurveInvariants}
    (F : RationalFrickeForms I) {ι : Type*} (E : ι → RationalCurve)
    (h : ∀ i, EllipticGRH (I.lFunction (E i))) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ i,
      ‖I.lFunction (E i) 1‖ ≤ C*(I.conductor (E i):ℝ)^ε := by
  obtain ⟨C,hC,H⟩ := F.lFunction_disk_bounds
  apply central_subpower_of_zeroFree (c := 10) (R := 10) (r := 1/4) (C := max 1 C)
    (k := 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun i => Nat.one_le_cast.mpr (I.conductor_pos (E i))) (le_max_left ..) (by norm_num)
    (fun i => I.lFunction_entire (E i)) (fun i _ hs => (h i).nonzero_right hs)
  · intro i s hs
    have hmem : s ∈ Metric.closedBall (10:ℂ) 10 := by
      simpa only [Metric.mem_closedBall,dist_eq_norm,Complex.ofReal_ofNat] using hs
    exact ((H (E i)).1 s hmem).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))
  · intro i s hs
    apply (H (E i)).2
    simpa only [Metric.mem_closedBall,dist_eq_norm,Complex.ofReal_ofNat] using hs

/-- GRH is required only for the actual squarefree twists of Frey curves. -/
def TateLevelFrickeForms.FreyTwistGRH (F : TateLevelFrickeForms) : Prop :=
  ∀ t : AbcTriple, ∀ d : ℤ, SquarefreeTwist d →
    EllipticGRH (F.bsdInvariants.lFunction (twistAt (freyCurve t) d))

theorem TateLevelFrickeForms.frey_twist_subpower_of_grh (F : TateLevelFrickeForms)
    (h : F.FreyTwistGRH) : F.FreyTwistConductorSubpower := by
  let E := fun i : AbcTriple × {d : ℤ // SquarefreeTwist d} => twistAt (freyCurve i.1) i.2.val
  have H := F.bsdFrickeForms.central_subpower_of_grh E (fun i => h i.1 _ i.2.property)
  intro ε hε
  obtain ⟨C,hC,hb⟩ := H ε hε
  exact ⟨C,hC,fun t d hd => hb (t,⟨d,hd⟩)⟩

theorem TateLevelFrickeForms.paper_frey_half_of_grh (F : TateLevelFrickeForms)
    (h : F.FreyTwistGRH) : FreyLindelofBound F.paperDoubleDirichlet (1/2) :=
  F.paper_frey_half_of_twist_conductor_subpower (F.frey_twist_subpower_of_grh h)

theorem TateLevelFrickeForms.paper_two_of_grh (F : TateLevelFrickeForms)
    (grh : F.FreyTwistGRH) (hBSD : F.Hypothesis11) (h : F.EventualFreyResidueLower) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ t : AbcTriple,
      (t.c : ℝ) ≤ C*(t.rad : ℝ)^(2+ε) :=
  F.paper_two_of_eventual_residue (F.frey_twist_subpower_of_grh grh) hBSD h

end
end AbcLFunctions

