import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleProductECM
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeRegistry

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

local instance carrierCharts_ProductX135ECM :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier :=
  (inferInstance :
    ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0})

def radialEdgeComponentModelsECM : EdgeComponentModels radialEdgeBundle :=
  EdgeComponentModels.ofCircleProducts radialEdgeBundle 0 1 radialComponentEquiv
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun _ => id)
    (fun _ => (Diffeomorph.refl (𝓡 1) Circle ∞).isSmoothEmbedding)
    (fun _ => by rw [radialBaseComponent_univ]; exact range_id)
    radialEndpointEquiv (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

theorem radialEdgeComponentModelsECM_counts :
    radialEdgeComponentModelsECM.intervalCount = 0 ∧
      radialEdgeComponentModelsECM.circleCount = 1 :=
  ⟨rfl, rfl⟩

theorem radialEdgeComponentModelsECM_range :
    range (radialEdgeComponentModelsECM.circleTriv (0 : Fin 1)) =
      radialEdgeBundle.wholeComponent
        (radialEdgeComponentModelsECM.componentEquiv (.inr (0 : Fin 1))) :=
  radialEdgeComponentModelsECM.circleTriv_range (0 : Fin 1)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
