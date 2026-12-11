module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TransverseCrossingSeparation

public section

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.Topology.SphereSeparation

universe u

variable {N : Type u} [TopologicalSpace N] [ChartedSpace ThreeSpace N]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ N]

theorem not_isPreconnected_compl_and_not_mem_connectedComponentIn_of_diffeomorph_euclidean
    (e : Sphere 2 → N) (he : Manifold.IsSmoothEmbedding Neck.SphereModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ e)
    (ψ : Diffeomorph DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel N ThreeSpace ∞) :
    ¬ IsPreconnected (Set.range e)ᶜ ∧
      ∀ {p z : N}, p ∉ Set.range e → z ∉ Set.range e →
        (c : TransversePath p z (Set.range e)) →
        (c.intersection = 1 ∨ c.intersection = -1) →
          z ∉ connectedComponentIn (Set.range e)ᶜ p :=
  not_isPreconnected_compl_and_not_mem_connectedComponentIn_of_sphereSides
    (sphere := Set.range e)
    (smoothSphereSidesOpenThreeSpace (N := N) e he ψ).toSphereSides

end DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood

end
