module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
public import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (ThreeSpaceModel)
open DifferentialGeometry.RicciFlow.Surgery.Topology (ThreeSpace)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeSpaceModel ∞ M] [T2Space M] [SigmaCompactSpace M]

def SecLower (g : SmoothRiemannianMetric ThreeSpaceModel M) (c : ℝ) (U : Set M) : Prop :=
  ∀ x ∈ U, ∀ v w : TangentSpace ThreeSpaceModel x,
    c * (g.inner x v v * g.inner x w w - (g.inner x v w) ^ 2) ≤
      metricRm04At g x (fun i : Fin 4 => ![v, w, w, v] i)

end DifferentialGeometry.Geometry.Curvature
