module

public import DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.Components
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutCapped

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem SphereCutCapped.nonempty_Q {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
    {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (X : SphereCutCapped W S E) :
    Nonempty X.Q.Carrier := by
  obtain ⟨w⟩ := (inferInstance : Nonempty W.Carrier)
  obtain ⟨c, -⟩ := X.surjective w
  exact ⟨X.capping.core c⟩

theorem SphereCutCapped.nonempty_components {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
    {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (X : SphereCutCapped W S E) :
    Nonempty X.Q.Components := by
  have := X.nonempty_Q
  exact CompactCarrier.nonempty_components_of_nonempty X.Q

theorem SphereCutCapped.exists_components_count {W : CompactCarrier.{u}} [ConnectedSpace W.Carrier]
    {S : SphereSeam W} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (X : SphereCutCapped W S E) :
    ∃ DQ : X.Q.Components, DQ.count = 1 ∨ DQ.count = 2 := by
  obtain ⟨DQ⟩ := X.nonempty_components
  exact ⟨DQ, X.components_count DQ⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
