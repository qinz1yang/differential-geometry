module

public import DifferentialGeometry.Geometry.Flow.CurveShortening.SpeedBounds
public import Mathlib.Topology.Instances.Real.Lemmas
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Evolution
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Extinction.CurveShortening.WindowGluing

public section

section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]





end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end

end

section

open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
variable {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval} {a b : ℝ}



theorem speed_exponential_bounds_Ico
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) {T : ℝ} (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K)
    (x t : ℝ) (ht : t ∈ Ico a T) :
    c.speed B.family.metric x a * Real.exp (-(K ^ 2 + B.B₀) * (t - a)) ≤
      c.speed B.family.metric x t ∧
    c.speed B.family.metric x t ≤
      c.speed B.family.metric x a * Real.exp (B.B₀ * (t - a)) := by
  rcases lt_or_eq_of_le ht.1 with hat | heq
  · have hsub : Icc a t ⊆ Ico a T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
    have hc' : c.IsSolutionOn B.family.metric (Icc a t) :=
      hc.mono hsub (fun s hs => ((uniqueDiffOn_Icc hat) s hs).uniqueMDiffWithinAt)
    exact RicciFlow.Extinction.CurveShortening.speed_exponential_bounds B hat
      (Set.Icc_subset_Icc le_rfl (ht.2.le.trans hTb)) c hc' K
      (fun y s hs => hcurv y s (hsub hs)) x t ⟨ht.1, le_rfl⟩
  · simp [← heq]

theorem exists_speed_bounds_of_curvature_le_Ico
    (B : RicciFlow.Extinction.CurveShortening.RicciBackground (I := I) (M := M) D a b) {T : ℝ} (haT : a < T) (hTb : T ≤ b)
    (c : CurveMap M) (hc : c.IsSolutionOn B.family.metric (Ico a T))
    {K : ℝ} (hcurv : ∀ x t, t ∈ Ico a T → c.curvature B.family.metric x t ≤ K) :
    ∃ m C : ℝ, 0 < m ∧ 0 < C ∧
      ∀ x t, t ∈ Ico a T → m ≤ c.speed B.family.metric x t ∧
        c.speed B.family.metric x t ≤ C := by
  have ha : a ∈ Ico a T := ⟨le_rfl, haT⟩
  have hslice : ContMDiff 𝓘(ℝ, ℝ) I 1 (fun x => c.lift x a) :=
    (contMDiffOn_univ.mp (c.space_slice_contMDiffOn (Ico a T) hc.smooth a ha)).of_le
      (by simp)
  obtain ⟨m, C, hm, hC, hbase⟩ := c.exists_speed_bounds B.family.metric a hslice
    (fun x => hc.immersed x a ha)
  refine ⟨m * Real.exp (-(K ^ 2 + B.B₀) * (T - a)),
    C * Real.exp (B.B₀ * (T - a)), mul_pos hm (Real.exp_pos _),
    mul_pos hC (Real.exp_pos _), ?_⟩
  intro x t ht
  obtain ⟨hlower, hupper⟩ := c.speed_exponential_bounds_Ico B hTb hc hcurv x t ht
  have hlowexp : Real.exp (-(K ^ 2 + B.B₀) * (T - a)) ≤
      Real.exp (-(K ^ 2 + B.B₀) * (t - a)) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2.le a)
      (neg_nonpos.mpr (add_nonneg (sq_nonneg K) B.B₀_nonneg))
  have hupexp : Real.exp (B.B₀ * (t - a)) ≤ Real.exp (B.B₀ * (T - a)) := by
    rw [Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2.le a) B.B₀_nonneg
  constructor
  · exact (mul_le_mul (hbase x).1 hlowexp (Real.exp_nonneg _) (c.speed_nonneg _ _ _)).trans
      hlower
  · exact hupper.trans (mul_le_mul (hbase x).2 hupexp (Real.exp_nonneg _) hC.le)



end DifferentialGeometry.Geometry.Flow.CurveShortening.CurveMap

end
