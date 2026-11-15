module

public import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

abbrev SphereModel := 𝓡 2

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

namespace DifferentialGeometry.Geometry.Neck

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

abbrev CylinderModel := SphereModel.prod 𝓘(ℝ, ℝ)

structure CylinderReference where
  metric : ℝ → SmoothRiemannianMetric CylinderModel Cylinder
  inner_eq : ∀ s ≤ 0, ∀ y : Cylinder, ∀ v w : TangentSpace CylinderModel y,
    (metric s).inner y v w =
      2 * (1 - s) * inner ℝ
        (show ThreeSpace from mfderiv SphereModel Topology.Manifold.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 v.1)
        (show ThreeSpace from mfderiv SphereModel Topology.Manifold.ThreeSpaceModel (fun z : Sphere 2 => (z : ThreeSpace)) y.1 w.1) + v.2 * w.2

end DifferentialGeometry.Geometry.Neck
