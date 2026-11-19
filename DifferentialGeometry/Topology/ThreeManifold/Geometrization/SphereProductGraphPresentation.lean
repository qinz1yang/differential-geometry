module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierDiffeomorphTransport
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.NormalizeTerminalSplit
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereProduct
public import DifferentialGeometry.Topology.ThreeManifold.SphereTwoTimesCircleClassification

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
  DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

attribute [local instance] uliftChartedSpace isManifold_ulift

theorem exists_rawGraphPresentation_of_sphereTwoTimesCircle_diffeomorph (W : CompactCarrier.{u})
    [ConnectedSpace W.Carrier]
    (e : W.Carrier ≃ₘ⟮W.model, (𝓡 2).prod (𝓡 1)⟯ SphereTwoTimesCircle) :
    Nonempty (RawGraphPresentation W) := by
  let C := NoCuts.carrier sphereTwoTimesCircleLift.ulift.{0, u}
  let d : C.Carrier ≃ₘ⟮C.model, W.model⟯ W.Carrier :=
    (sphereTwoTimesCircleUliftProduct.{u}.trans
      ((uliftDiffeomorph (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)).symm.prodCongr
        sphereOneDiffeomorphCircle.symm)).trans e.symm
  have : PreconnectedSpace C.Carrier :=
    (d.toHomeomorph.connectedSpace_iff.mpr inferInstance).toPreconnectedSpace
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph
    sphereTwoTimesCircleUliftRawGraphPresentation.{u} d

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
