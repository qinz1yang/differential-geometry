module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1NeckBox

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance BallNeckDeterminant.ballCharts :
    ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

def ballNeckDetAmb {W : CompactCarrier.{u}} (B : PieceEmbedding W)
    (e : B.Piece ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3) (x : ClosedCell 3)
    (L : (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3)) : ℝ :=
  LinearMap.det ((mfderiv (𝓡∂ 3) (𝓡 3) (Subtype.val : ClosedCell 3 → EuclideanSpace ℝ (Fin 3))
      x).toLinearMap ∘ₗ (mfderiv (𝓡∂ 3) (𝓡∂ 3) e (e.symm x)).toLinearMap ∘ₗ
    (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) W.model B.map (e.symm x)).toLinearMap
      (B.mfderiv_bijective (e.symm x))).symm.toLinearMap ∘ₗ L.toLinearMap ∘ₗ
    neckSpaceEquiv.toLinearMap)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
