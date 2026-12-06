module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleProduct
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeRegistry
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Set.Image
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

local instance carrierChartsProduct :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier :=
  (inferInstance :
    ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0})

def radialEdgeCircleProductModels : EdgeComponentModels radialEdgeBundle :=
  EdgeComponentModels.ofCircleProducts radialEdgeBundle 0 1 radialComponentEquiv
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun _ => id)
    (fun _ => (Diffeomorph.refl (𝓡 1) Circle ∞).isSmoothEmbedding)
    (fun _ => by rw [radialBaseComponent_univ]; exact range_id)
    radialEndpointEquiv (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)

theorem radialEdgeCircleProductModels_counts :
    radialEdgeCircleProductModels.intervalCount = 0 ∧
      radialEdgeCircleProductModels.circleCount = 1 :=
  ⟨rfl, rfl⟩

theorem radialEdgeCircleProductModels_range :
    range (radialEdgeCircleProductModels.circleTriv (0 : Fin 1)) =
      radialEdgeBundle.wholeComponent
        (radialEdgeCircleProductModels.componentEquiv (.inr (0 : Fin 1))) :=
  radialEdgeCircleProductModels.circleTriv_range (0 : Fin 1)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
