module

public import DifferentialGeometry.Analysis.Calculus.Derivative.Elementary
public import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
public import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross
public import DifferentialGeometry.Geometry.Metric.Pullback.Local
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

public section

set_option autoImplicit false

noncomputable section

open Set Filter Function Manifold
open DifferentialGeometry.Topology.Homotopy.LoopModel (ThreeSpace)
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Curvature

universe u

variable {M N : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N] [T2Space N]

theorem abs_derivWithin_scalar_le_of_scaleMetric_localPullMetric
    {h : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N}
    {G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M} {f : N → M}
    (hf : IsLocalDiffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ f) {Q t s C : ℝ} (hQ : 0 < Q)
    (hC : 0 ≤ C)
    (heq : ∀ᶠ s' in 𝓝[Iic s] s,
      h s' = scaleMetric Q hQ (localPullMetric (G (t + s' / Q)) f hf))
    (hs : h s = scaleMetric Q hQ (localPullMetric (G (t + s / Q)) f hf)) (z : N)
    (hb : |derivWithin (fun v => metricScalarAt (G v) (f z)) (Iic (t + s / Q)) (t + s / Q)| ≤
      C * metricScalarAt (G (t + s / Q)) (f z) ^ 2) :
    |derivWithin (fun s' => metricScalarAt (h s') z) (Iic s) s| ≤
      C * metricScalarAt (h s) z ^ 2 := by
  have hval (s' : ℝ) (he : h s' = scaleMetric Q hQ (localPullMetric (G (t + s' / Q)) f hf)) :
      metricScalarAt (h s') z = Q⁻¹ * metricScalarAt (G (t + s' / Q)) (f z) := by
    rw [he, metricScalarAt_scaleMetric, metricScalarAt_localPull]
  have hderiv : derivWithin (fun s' => metricScalarAt (h s') z) (Iic s) s =
      derivWithin (fun s' => Q⁻¹ * metricScalarAt (G (t + s' / Q)) (f z)) (Iic s) s :=
    Filter.EventuallyEq.derivWithin_eq (heq.mono fun s' hs' => hval s' hs') (hval s hs)
  rw [hderiv, hval s hs]
  exact DifferentialGeometry.Analysis.abs_derivWithin_parabolic_le
    (φ := fun v => metricScalarAt (G v) (f z)) hQ hC hb

end DifferentialGeometry.Geometry.Curvature
