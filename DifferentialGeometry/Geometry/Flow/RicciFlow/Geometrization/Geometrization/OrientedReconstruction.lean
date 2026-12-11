module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedDiscardedLabels
public import DifferentialGeometry.Topology.Combinatorics.SigmaGet
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerWidthReconstruction
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientedReconstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ReconstructionExtinction
public import DifferentialGeometry.Topology.ThreeManifold.Geometrization.OrientationTransport
public import DifferentialGeometry.Topology.Manifold.ComponentDiffeomorph
public import DifferentialGeometry.Topology.Manifold.DisjointUnion
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardComponentwise
public import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutComponentRealization
public import DifferentialGeometry.Topology.Manifold.DisjointUnionComponent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.FiniteConnectedSum

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.OrientedEventReconstruction
universe u


variable {M Q : ClosedOrientedManifold.{u} 3} {E : SphericalCutCapTransition M Q}

theorem componentsGeometrize (R : OrientedEventReconstruction E)
    (retained : ThreeManifold.ComponentsGeometrize Q)
    (discarded : ThreeManifold.ComponentsGeometrize E.discarded)
    (cycles : ∀ w, 0 < R.data.sphereProducts w →
      ThreeManifold.Geometrizes (sphereTwoTimesCircleLift.ulift.{0, u})) :
    ThreeManifold.ComponentsGeometrize M := by
  have capped : ThreeManifold.ComponentsGeometrize E.capped := by
    intro K
    rcases DifferentialGeometry.RicciFlow.Surgery.cap_component_retained_or_discarded E K with
      ⟨q, _, ⟨f⟩⟩ | ⟨d, _, ⟨f⟩⟩
    · exact ThreeManifold.geometrizes_of_orientedDiffeomorph f.symm (retained _)
    · exact ThreeManifold.geometrizes_of_orientedDiffeomorph f.symm (discarded _)
  intro C
  obtain ⟨w, rfl⟩ := R.sourceComponent.surjective C
  apply Geometrization.geometrizes_of_markedFactors _ _ _ ⟨R.comparison w⟩
  intro P hP
  rcases List.mem_append.mp hP with hP | hP
  · obtain ⟨K, _, rfl⟩ := List.mem_map.mp hP
    exact capped K
  · obtain ⟨hn, rfl⟩ := List.mem_replicate.mp hP
    exact cycles w (Nat.pos_of_ne_zero hn)


end DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.OrientedEventReconstruction
