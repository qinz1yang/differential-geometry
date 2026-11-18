module

public import DifferentialGeometry.Geometry.Comparison.SectionalLowerBound
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Riemann.Tensor
public import DifferentialGeometry.Geometry.Curvature.SectionalLowerBound

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Topology.Manifold (ThreeSpaceModel)
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric ThreeSpaceModel M} {c : ℝ} {U : Set M}

omit [T2Space M] [SigmaCompactSpace M] in
theorem sectionalBoundedBelowAt_of_secLower {c : ℝ} (h : SecLower g c U)
    {y : M} (hy : y ∈ U) : SectionalBoundedBelowAt g y c := by
  intro v w
  have hv : vec4 (I := Topology.Manifold.ThreeSpaceModel) v w w v = (fun i : Fin 4 => ![v, w, w, v] i) := by
    funext i
    fin_cases i <;> rfl
  simpa only [metricRm04StandardAt_apply, hv] using h y hy v w

end DifferentialGeometry.Geometry.Curvature
