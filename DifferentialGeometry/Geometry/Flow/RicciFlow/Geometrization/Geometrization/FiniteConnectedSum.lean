import DifferentialGeometry.Topology.ThreeManifold.Geometrization.SphereExample
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.FiniteConnectedSum
import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.Geometrization.SphereExample

set_option autoImplicit false
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology
open scoped Manifold ContDiff
namespace DifferentialGeometry.Topology.ThreeManifold
universe u

theorem geometrizes_finiteConnectedSum
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (h : ∀ P ∈ L, Geometrizes P) : Geometrizes (finiteConnectedSum L) := by
  induction L with
  | nil => exact standardThreeSphereLift_geometrizes
  | cons M L ih =>
      have hM : Geometrizes M := h M (by simp)
      have hL : Geometrizes (finiteConnectedSum L) :=
        ih (fun P hP => h P (by simp [hP]))
      cases L with
      | nil => exact hM
      | cons N K => exact geometrizes_connectedSum hM hL

theorem geometrizes_of_markedFactors
    (M : ConnectedClosedOrientedManifold.{u} 3)
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (geometry : ∀ P ∈ L, Geometrizes P)
    (reconstruction : MarkedFactorReconstruction M L) : Geometrizes M := by
  obtain ⟨f⟩ := reconstruction
  exact geometrizes_of_orientedDiffeomorph f (geometrizes_finiteConnectedSum L geometry)

end DifferentialGeometry.Topology.ThreeManifold
