import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.Unit
import DifferentialGeometry.Geometry.MinimalSurface.Plateau.DiskDifferential
import DifferentialGeometry.Geometry.Metric.CompactConvexSourceLipschitz

noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem diskClosedBall_uniqueMDiffWithinAt (z : closedDisk) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℂ) (Metric.closedBall (0 : ℂ) 1) (z : ℂ) := by
  rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
  exact uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ⟨0, by
    rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact Metric.mem_ball_self (by norm_num)⟩ z z.property

theorem DiskSmoothUpToBoundary.exists_within_speed_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)}
    (hu : DiskSmoothUpToBoundary (E := E) u) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ v : ℂ,
      Real.sqrt (g.inner (diskExtension u z)
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
          (Metric.closedBall (0 : ℂ) 1) z (v : ℂ))
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
          (Metric.closedBall (0 : ℂ) 1) z (v : ℂ))) ≤ V * ‖v‖ := by
  have hs : UniqueDiffOn ℝ (Metric.closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ⟨0, by
      rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      exact Metric.mem_ball_self (by norm_num)⟩
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hquad : Continuous (metricTimeBundleQuad (fun _ : ℝ => g) ({0} : Set ℝ)) :=
    (metricQuad_cont g).comp continuous_snd
  obtain ⟨L, hL, hbound⟩ := exists_sqrt_inner_mfderivWithin_le_of_isCompact
    (fun _ : ℝ => g) (isCompact_singleton (x := (0 : ℝ))) hquad
    (ψ := diskExtension u) (s := Metric.closedBall (0 : ℂ) 1)
    (B := Metric.closedBall (0 : ℂ) 1)
    (hu.of_le (by simp)) hs le_rfl (isCompact_closedBall (0 : ℂ) 1)
  exact ⟨L, zero_le_one.trans hL, fun z hz v => hbound 0 (mem_singleton 0) z hz v⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem DiskSmoothUpToBoundary.exists_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)}
    (hu : DiskSmoothUpToBoundary (E := E) u) :
    ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hud : UniqueMDiffOn 𝓘(ℝ, ℂ) (Metric.closedBall (0 : ℂ) 1) :=
    fun z hz => diskClosedBall_uniqueMDiffWithinAt ⟨z, hz⟩
  obtain ⟨C, hC⟩ := exists_compact_convex_source_riemannian_lipschitz
    (V := ℂ) g (f := diskExtension u)
    (s := Metric.closedBall (0 : ℂ) 1) (S := Metric.closedBall (0 : ℂ) 1)
    (hu.of_le (by simp)) hud (isCompact_closedBall (0 : ℂ) 1) (convex_closedBall (0 : ℂ) 1) le_rfl
  refine ⟨C, fun z w => ?_⟩
  simpa only [diskExtension_coe, Subtype.edist_eq] using
    hC (z : ℂ) z.property (w : ℂ) w.property

end DifferentialGeometry.Geometry
