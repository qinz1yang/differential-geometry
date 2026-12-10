module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.Normed.Group.Uniform
public import DifferentialGeometry.Analysis.Calculus.DiskTraceApproximation
public import DifferentialGeometry.Geometry.Measure.Area.EuclideanDisk
public import DifferentialGeometry.Analysis.InnerProductSpace.ConvexProjectionBall

public section

section

set_option autoImplicit false

noncomputable section

open Set Metric
open DifferentialGeometry.Topology
open scoped Topology NNReal

namespace DifferentialGeometry.Geometry

variable {Y : Type*} [PseudoMetricSpace Y]

theorem diskExtension_dist_le_of_one_le_norm
    (u : C(closedDisk, Y)) (p : Y) {R : ℝ}
    (hboundary : ∀ θ : loopCircle, dist (u (diskBoundary θ)) p ≤ R)
    (z : ℂ) (hz : 1 ≤ ‖z‖) : dist (diskExtension u z) p ≤ R := by
  obtain ⟨θ, hθ⟩ := Analysis.Calculus.exists_diskBoundary_eq_of_norm_eq_one (by
    simpa only [diskRetraction] using
      DifferentialGeometry.Analysis.InnerProductSpace.norm_convexProjection_closedBall_eq_one
        (E := ℂ) hz)
  have he : diskBoundary θ = diskRetraction z := Subtype.ext hθ
  change dist (u (diskRetraction z)) p ≤ R
  rw [← he]
  exact hboundary θ

theorem tsupport_diskExtension_dist_excess_subset_ball
    (u : C(closedDisk, Y)) (p : Y) {R R' : ℝ} (hRR' : R < R')
    (hboundary : ∀ θ : loopCircle, dist (u (diskBoundary θ)) p ≤ R) :
    tsupport (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) ⊆
      Metric.ball (0 : ℂ) 1 := by
  have hc : Continuous (fun z : ℂ => dist (diskExtension u z) p) :=
    (u.continuous.comp diskRetraction_lipschitz.continuous).dist continuous_const
  have hsub : tsupport (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) ⊆
      {z | R' ≤ dist (diskExtension u z) p} := by
    apply closure_minimal
    · intro z hz
      by_contra hn
      have hlt : dist (diskExtension u z) p < R' := lt_of_not_ge hn
      exact hz (max_eq_right (sub_nonpos.mpr hlt.le))
    · exact isClosed_le continuous_const hc
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  by_contra hn
  have hge : 1 ≤ ‖z‖ := le_of_not_gt hn
  have hlo := hsub hz
  have hhi := diskExtension_dist_le_of_one_le_norm u p hboundary z hge
  exact (not_le_of_gt hRR') (hlo.trans hhi)

theorem hasCompactSupport_diskExtension_dist_excess
    (u : C(closedDisk, Y)) (p : Y) {R R' : ℝ} (hRR' : R < R')
    (hboundary : ∀ θ : loopCircle, dist (u (diskBoundary θ)) p ≤ R) :
    HasCompactSupport (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) := by
  apply (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
  exact (tsupport_diskExtension_dist_excess_subset_ball u p hRR' hboundary).trans
    Metric.ball_subset_closedBall

theorem lipschitzWith_diskExtension_dist_excess
    (u : closedDisk → Y) (p : Y) {L : ℝ≥0}
    (hu : LipschitzWith L u) (R' : ℝ) :
    LipschitzWith L (fun z : ℂ => max (dist (diskExtension u z) p - R') 0) := by
  have hd : LipschitzWith L (fun z : ℂ => dist (diskExtension u z) p) := by
    simpa only [one_mul, Function.comp_def] using
      (LipschitzWith.dist_left p).comp (diskExtension_lipschitz hu)
  simpa only [add_zero] using (hd.sub (LipschitzWith.const R')).max_const 0

end DifferentialGeometry.Geometry

end

end
