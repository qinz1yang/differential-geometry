import DifferentialGeometry.External.CanonicalTopology.LinearAlgebra.Orientation
import DifferentialGeometry.Geometry.Boundary.FullRankFactorization
import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
import DifferentialGeometry.Geometry.Comparison.Variation.PerpendicularFrame.Basic
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.HessianNorm
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Laplacian
import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.TensorRS.ChartTensorRSSecondCovariantDerivative
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import DifferentialGeometry.Geometry.Metric.Sphere.Polar.Bijection
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import DifferentialGeometry.Analysis.LinearAlgebra.Orientation
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComposition
import DifferentialGeometry.Topology.Manifold.SmoothTwoSidedCollar
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.NoCuts
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SolidTorus
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Topology.Manifold.ImmersionDiffeomorph

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem nonempty_diffeomorph_of_range_eq {W : CompactCarrier.{u}} (P : PieceEmbedding W)
    (F : solidTorusSet.{u} → W.Carrier) (hF : ContMDiff (𝓡∂ 3) W.model ∞ F) (hinj : Injective F)
    (hd : ∀ p, Injective (mfderiv (𝓡∂ 3) W.model F p)) (hrange : range F = range P.map) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯ P.Piece) := by
  change Nonempty (solidTorusSet.{u} ≃ₘ⟮
    (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3)),
    (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3))⟯ P.Piece)
  exact DifferentialGeometry.Topology.Manifold.nonempty_diffeomorph_of_injective_immersion
    (E := EuclideanSpace ℝ (Fin 3)) (H := EuclideanHalfSpace 3)
    (I := (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 3)))
    (J := W.model) (K := (𝓡∂ 3 : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3))
      (EuclideanHalfSpace 3)))
    F hF hinj hd P.map P.smooth P.injective P.mfderiv_bijective hrange rfl rfl

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
