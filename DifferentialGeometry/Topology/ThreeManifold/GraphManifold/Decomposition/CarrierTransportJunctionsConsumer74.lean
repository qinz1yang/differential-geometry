import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransportTubes74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SingletonRows
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereCornersJunction
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereJointJunctions

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

def sphereRefl74 : sphereW.Carrier ≃ₘ⟮sphereW.model, sphereW.model⟯ sphereW.Carrier :=
  Diffeomorph.refl sphereW.model sphereW.Carrier ∞

def sphereJunctionsTransported74 :=
  sphereJunctions.mapCarrier74 sphereRefl74 rfl

def sphereTubesTransported74 : LabelledCornerTubes sphereJunctionsTransported74 :=
  (sphereLabelledTubes sphereJunctions).mapCarrier74 sphereRefl74 rfl

theorem sphereJunctionsTransported74_card :
    Nat.card (sphereEdgeBundle.mapCarrier74 sphereRefl74 rfl).EdgeEnd = 4 := by
  change Nat.card sphereEdgeBundle.EdgeEnd = 4
  rw [← Nat.card_congr sphereEdgeModels.endpointEquiv]
  change Nat.card (Fin 2 × Bool) = 4
  simp

theorem sphereJunctionsTransported74_rimBase :
    sphereJunctionsTransported74.rimBase = sphereJunctions.rimBase :=
  rfl

theorem sphereTubesTransported74_base
    (x : (sphereEdgeBundle.mapCarrier74 sphereRefl74 rfl).EdgeEnd) :
    sphereTubesTransported74.base x = (sphereLabelledTubes sphereJunctions).base x :=
  rfl

theorem sphereTubesTransported74_tube
    (x : (sphereEdgeBundle.mapCarrier74 sphereRefl74 rfl).EdgeEnd) :
    sphereTubesTransported74.tube x =
      sphereRefl74 '' (sphereLabelledTubes sphereJunctions).tube x :=
  CircleBundle.mapCarrier74_tube sphereRefl74 sphereCircleBundle _

def configurationJunctionsTransported74 (b : Bool) :=
  (Configuration.configurationJunctions b).mapCarrier74
    (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞) rfl

def configurationTubesTransported74 (b : Bool) :
    LabelledCornerTubes (configurationJunctionsTransported74 b) :=
  (Configuration.configurationTubes b).mapCarrier74
    (Diffeomorph.refl (Configuration.configurationW b).model (Configuration.configurationW b).Carrier ∞) rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
