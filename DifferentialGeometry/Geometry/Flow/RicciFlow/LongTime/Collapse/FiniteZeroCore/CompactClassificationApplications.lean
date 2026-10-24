import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactClassification
import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectionalCarrier
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactClassificationApplications
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.FiniteZeroCore.CompactClassification
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Metric.Approximation.NonnegativeSectional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Metric.Approximation.NonnegativeSectionalCarrier

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem exists_geometricStructure_of_finite_metric_of_boundary_eq_empty
    (W : DifferentialGeometry.Topology.ThreeManifold.CompactCarrier.{u}) [ConnectedSpace W.Carrier]
    (hclosed : W.model.boundary W.Carrier = ∅) {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric W.model n E3 (TangentSpace W.model : W.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace W.model x), 0 ≤ g.sectionalCurvature x v w) :
    ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
      G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨h, hh⟩ :=
    W.exists_smooth_sectional_nonneg_of_finite_metric_of_boundary_eq_empty hclosed hn g hsec
  exact DifferentialGeometry.Geometry.closed_nonnegative_sectional_classification_proved W h hclosed hh

theorem geometrizes_of_finite_metric_sectional_nonneg (P : ConnectedClosedOrientedManifold.{u} 3)
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) n E3 (TangentSpace (𝓡 3) : P.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace (𝓡 3) x), 0 ≤ g.sectionalCurvature x v w) :
    DifferentialGeometry.Topology.ThreeManifold.Geometrizes P := by
  obtain ⟨h, hh⟩ :=
    MetricSmoothing.exists_smooth_sectional_nonneg_of_finite_metric (by simp) hn g hsec
  exact DifferentialGeometry.Geometry.geometrizes_of_sectional_nonneg P h hh

theorem isCompactNonnegativeType_of_metric2 (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) (2 : ℕ∞ω) E3
      (TangentSpace (𝓡 3) : P.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace (𝓡 3) x), 0 ≤ g.sectionalCurvature x v w) :
    IsCompactNonnegativeType P :=
  isCompactNonnegativeType_of_finite_metric P le_rfl g hsec

theorem isCompactNonnegativeType_of_smooth_via_finite (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier) (hsec : Riemannian.SectionalBoundedBelow g 0) :
    IsCompactNonnegativeType P :=
  isCompactNonnegativeType_of_finite_metric P (by simp) g
    (MetricSmoothing.sectionalCurvature_nonneg_of_sectionalBoundedBelow_zero g hsec)

end DifferentialGeometry.Geometry.Collapse
