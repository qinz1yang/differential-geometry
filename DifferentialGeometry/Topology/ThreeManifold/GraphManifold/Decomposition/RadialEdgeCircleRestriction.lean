module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleRestriction
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Order.Notation

@[expose] public section

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

local instance carrierCharts :
    ChartedSpace (EuclideanHalfSpace 3) Models.carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

theorem radial_totalC_connected :
    ConnectedSpace
      (EdgeBundle.TotalC (P := Models.RadialEdgeBundle.radialEdgeBundle) Manifold.IsSmoothEmbedding.id) :=
  EdgeBundle.connectedSpace_totalC Manifold.IsSmoothEmbedding.id

theorem radial_totalProj_submersion
    (x : EdgeBundle.TotalC (P := Models.RadialEdgeBundle.radialEdgeBundle) Manifold.IsSmoothEmbedding.id) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1)
      (EdgeBundle.totalProj (P := Models.RadialEdgeBundle.radialEdgeBundle) Manifold.IsSmoothEmbedding.id) x) :=
  EdgeBundle.surjective_mfderiv_totalProj Manifold.IsSmoothEmbedding.id x

theorem radial_boundaryCurve
    (x : EdgeBundle.TotalC (P := Models.RadialEdgeBundle.radialEdgeBundle) Manifold.IsSmoothEmbedding.id)
    (hx : (𝓡∂ 3).IsBoundaryPoint x) :
    ∃ γ : ℝ → EdgeBundle.TotalC (P := Models.RadialEdgeBundle.radialEdgeBundle) Manifold.IsSmoothEmbedding.id,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ ∧ γ 0 = x ∧ (∀ t, (𝓡∂ 3).IsBoundaryPoint (γ t)) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
          (EdgeBundle.totalProj (P := Models.RadialEdgeBundle.radialEdgeBundle) Manifold.IsSmoothEmbedding.id ∘ γ)
          0 ≠ 0 :=
  EdgeBundle.exists_boundaryCurve Manifold.IsSmoothEmbedding.id x hx

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
