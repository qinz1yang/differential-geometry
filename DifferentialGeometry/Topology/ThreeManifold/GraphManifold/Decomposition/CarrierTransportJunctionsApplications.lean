module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportTubes
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersJunction
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointJunctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereRefl : sphereW.Carrier ≃ₘ⟮sphereW.model, sphereW.model⟯ sphereW.Carrier :=
  Diffeomorph.refl sphereW.model sphereW.Carrier ∞

def sphereJunctionsTransported :=
  sphereJunctions.mapCarrier sphereRefl rfl

def sphereTubesTransported : LabelledCornerTubes sphereJunctionsTransported :=
  (sphereLabelledTubes sphereJunctions).mapCarrier sphereRefl rfl

theorem sphereJunctionsTransported_card :
    Nat.card (sphereEdgeBundle.mapCarrier sphereRefl rfl).EdgeEnd = 4 := by
  change Nat.card sphereEdgeBundle.EdgeEnd = 4
  rw [← Nat.card_congr sphereEdgeModels.endpointEquiv]
  change Nat.card (Fin 2 × Bool) = 4
  simp

theorem sphereJunctionsTransported_rimBase :
    sphereJunctionsTransported.rimBase = sphereJunctions.rimBase :=
  rfl

theorem sphereTubesTransported_base
    (x : (sphereEdgeBundle.mapCarrier sphereRefl rfl).EdgeEnd) :
    sphereTubesTransported.base x = (sphereLabelledTubes sphereJunctions).base x :=
  rfl

theorem sphereTubesTransported_tube
    (x : (sphereEdgeBundle.mapCarrier sphereRefl rfl).EdgeEnd) :
    sphereTubesTransported.tube x =
      sphereRefl '' (sphereLabelledTubes sphereJunctions).tube x :=
  CircleBundle.mapCarrier_tube sphereRefl sphereCircleBundle _

def configurationJunctionsTransported (b : Bool) :=
  (Configuration.configurationJunctions b).mapCarrier
    (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞) rfl

def configurationTubesTransported (b : Bool) :
    LabelledCornerTubes (configurationJunctionsTransported b) :=
  (Configuration.configurationTubes b).mapCarrier
    (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞) rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
