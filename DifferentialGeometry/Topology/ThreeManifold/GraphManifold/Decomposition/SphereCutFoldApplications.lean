module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCutFoldCompare
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawConnectedSumConnector

public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem SphereCutCapped.exists_rawGraphPresentation_of_closedSeparating (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier] {S : SphereSeam W} {E : Geometrization.GraphPresentation.BoundaryTori W 0}
    (X : SphereCutCapped W S E) (DQ : X.Q.Components) (h2 : DQ.count = 2)
    (hQ : ∀ i, (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).model.boundary
      (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier = ∅)
    (R : ∀ i, Geometrization.GraphPresentation.RawGraphPresentation (DifferentialGeometry.Topology.componentCarrier X.Q DQ i)) :
    Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) := by
  have hc : ∀ i, PreconnectedSpace (DifferentialGeometry.Topology.componentCarrier X.Q DQ i).Carrier := fun i =>
    (DQ.connected i).toPreconnectedSpace
  have hG : ∀ i, Nonempty (Geometrization.GraphPresentation.RawGraphPresentation (Geometrization.carrier
      (@boundaryEmptyClosedModel (DifferentialGeometry.Topology.componentCarrier X.Q DQ i) (hQ i) (DQ.connected i)))) :=
    fun i => @Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph _ _ (hc i) (R i)
      (@boundaryEmptyClosedDiffeomorph _ (hQ i) (DQ.connected i))
  obtain ⟨G0⟩ := hG (Fin.cast h2.symm 0)
  obtain ⟨G1⟩ := hG (Fin.cast h2.symm 1)
  obtain ⟨Gsum⟩ := rawGraphPresentation_connectedSum _ _ G0 G1
  obtain ⟨e⟩ := compare_closedSeparating W X DQ h2 hQ
  exact Geometrization.nonempty_rawGraphPresentation_of_carrierDiffeomorph Gsum e

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
