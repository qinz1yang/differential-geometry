import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalCarrier
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedModel
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Pieces
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ClosedModelApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Metric.Approximation.NonnegativeSectionalCarrier

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

namespace PieceFold

variable {W : CompactCarrier.{u}} (P : PieceFold W)

theorem exists_closedZeroData_of_metric2 (h : (𝓡∂ 3).boundary P.Piece = ∅)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 3) (2 : ℕ∞ω) (EuclideanSpace ℝ (Fin 3))
      (TangentSpace (𝓡∂ 3) : P.Piece → Type _))
    (hsec : ∀ x (v w : TangentSpace (𝓡∂ 3) x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ (Q : ConnectedClosedOrientedManifold.{u} 3) (metric : SmoothRiemannianMetric (𝓡 3) Q.Carrier),
      DifferentialGeometry.Geometry.Riemannian.SectionalBoundedBelow metric 0 ∧
      ∃ ident : P.Piece ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯ Q.Carrier,
        ident.preservesOrientation P.pullbackOrientation Q.orientation := by
  obtain ⟨Q, ident, hident⟩ := P.exists_closedModel_of_boundary_eq_empty h
  obtain ⟨g', hg'⟩ :=
    P.toCarrier.exists_smooth_sectional_nonneg_of_metric2_of_boundary_eq_empty h g hsec
  obtain ⟨metric, hmetric⟩ :=
    DifferentialGeometry.Geometry.Riemannian.exists_sectionalBoundedBelow_of_diffeomorph
      ident.symm g' hg'
  exact ⟨Q, metric, hmetric, ident, hident⟩

end PieceFold

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
