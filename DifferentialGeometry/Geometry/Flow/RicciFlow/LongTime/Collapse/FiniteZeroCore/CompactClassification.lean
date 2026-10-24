import DifferentialGeometry.Geometry.Metric.Approximation.NonnegativeSectional
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationUnconditional
import DifferentialGeometry.Geometry.Collapse.FiniteZeroCore.CompactClassification
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Metric.Approximation.NonnegativeSectional
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Thurston.NonnegativeClassificationProof

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Geometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Collapse

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isCompactNonnegativeType_of_sectional_nonneg (P : ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) P.Carrier) (hsec : Riemannian.SectionalBoundedBelow g 0) :
    IsCompactNonnegativeType P := by
  exact (DifferentialGeometry.Geometry.exists_geometricStructure_of_boundaryless g hsec).elim
    (fun G hG => hG.elim
      (isCompactNonnegativeType_of_spherical P G)
      (fun hG => hG.elim
        (isCompactNonnegativeType_of_sphericalProduct P G)
        (isCompactNonnegativeType_of_euclidean P G)))

private instance finrankThreeNeZero : NeZero (Module.finrank ℝ E3) := ⟨by simp⟩

theorem isCompactNonnegativeType_of_finite_metric (P : ConnectedClosedOrientedManifold.{u} 3)
    {n : ℕ∞ω} (hn : (2 : ℕ∞ω) ≤ n)
    (g : Bundle.ContMDiffRiemannianMetric (𝓡 3) n E3 (TangentSpace (𝓡 3) : P.Carrier → Type _))
    (hsec : ∀ x (v w : TangentSpace (𝓡 3) x), 0 ≤ g.sectionalCurvature x v w) :
    IsCompactNonnegativeType P := by
  obtain ⟨h, hh⟩ :=
    MetricSmoothing.exists_smooth_sectional_nonneg_of_finite_metric (by simp) hn g hsec
  exact isCompactNonnegativeType_of_sectional_nonneg P h hh

end DifferentialGeometry.Geometry.Collapse
