module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.EdgeCircleRestriction
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialEdgeBundle
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Geometry.Manifold.Algebra.LieGroup
import all Mathlib.Order.Notation

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand

local instance carrierCharts :
    ChartedSpace (EuclideanHalfSpace 3) carrier.Carrier := by
  change ChartedSpace (EuclideanHalfSpace 3) solidTorusSet.{0}
  exact inferInstance

theorem radial_isSmoothEmbedding_id :
    IsSmoothEmbedding (𝓡 1) (𝓡 1) ∞ (id : Circle → radialEdgeBundle.Base) :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).isSmoothEmbedding

theorem radial_totalC_connected :
    ConnectedSpace
      (EdgeBundle.TotalC (P := radialEdgeBundle) radial_isSmoothEmbedding_id) :=
  EdgeBundle.connectedSpace_totalC radial_isSmoothEmbedding_id

theorem radial_totalProj_submersion
    (x : EdgeBundle.TotalC (P := radialEdgeBundle) radial_isSmoothEmbedding_id) :
    Surjective (mfderiv (𝓡∂ 3) (𝓡 1)
      (EdgeBundle.totalProj (P := radialEdgeBundle) radial_isSmoothEmbedding_id) x) :=
  EdgeBundle.surjective_mfderiv_totalProj radial_isSmoothEmbedding_id x

theorem radial_boundaryCurve
    (x : EdgeBundle.TotalC (P := radialEdgeBundle) radial_isSmoothEmbedding_id)
    (hx : (𝓡∂ 3).IsBoundaryPoint x) :
    ∃ γ : ℝ → EdgeBundle.TotalC (P := radialEdgeBundle) radial_isSmoothEmbedding_id,
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ γ ∧ γ 0 = x ∧ (∀ t, (𝓡∂ 3).IsBoundaryPoint (γ t)) ∧
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1)
          (EdgeBundle.totalProj (P := radialEdgeBundle) radial_isSmoothEmbedding_id ∘ γ)
          0 ≠ 0 :=
  EdgeBundle.exists_boundaryCurve radial_isSmoothEmbedding_id x hx

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RadialBand
