module

public import DifferentialGeometry.Topology.Homology.Spheres.HomotopySphereCompactness

@[expose] public section

universe u

namespace DifferentialGeometry.Topology.SingularPair

open Metric
open scoped ContinuousMap

theorem compactSpace_of_homotopyEquiv_sphere_zero {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 0)) M]
    (e : M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : CompactSpace M :=
  DifferentialGeometry.Topology.compactSpace_of_homotopyEquiv_sphere e

end DifferentialGeometry.Topology.SingularPair
