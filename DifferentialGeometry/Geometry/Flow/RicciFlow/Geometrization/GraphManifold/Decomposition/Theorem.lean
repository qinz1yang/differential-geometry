module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Theorem
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition.Applications

public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition

namespace DecompositionCertificate

variable {W : CompactCarrier.{u}} {n : ℕ} {E : Geometrization.GraphPresentation.BoundaryTori W n} (D : DecompositionCertificate W E)

end DecompositionCertificate

theorem exists_volume_threshold_rawGraphPresentation_or_geometricStructure_of_earlyData_bindings (K : ℕ) (A : ℝ → ℝ)
    (closedBinding : ∃ D : ClosedEarlyData, ∃ T : ClosedThresholds D,
      ∀ (R : ClosedRegister D T) (n : ℕ), max 2 R.later.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier),
          (∀ p, Curvature.CurvatureRadius.curvatureRadius g p ≠ ⊤) →
          closedCollapseHypotheses W g K A (closedCounterexampleRatio n) →
          ∃ Dc : ClosedDecompositionCertificate W, Dc.cert.RimProduct)
    (boundaryBinding : ∃ D : BoundaryEarlyData, ∃ T : BoundaryThresholds D,
      ∀ (R : BoundaryRegister D T) (n : ℕ), max 2 R.tail ≤ n →
        ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
          (g : SmoothRiemannianMetric W.model W.Carrier)
          (B : NearlyCuspidalBoundary W g K (boundaryCounterexampleRatio D.δStar n)),
          boundaryVolumeCollapsed W g (boundaryCounterexampleRatio D.δStar n) →
          Curvature.CurvatureRadius.VolumeScale.curvatureDerivativesControlled g K A (boundaryCounterexampleRatio D.δStar n) →
          ∃ E : Geometrization.GraphPresentation.BoundaryTori W B.count,
            (∃ Dc : DecompositionCertificate W E, Dc.RimProduct) ∧
            ∀ i, Set.range (E.torusMap i) = B.component i) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < Curvature.CurvatureRadius.VolumeScale.euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        staticCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            (W.model.boundary W.Carrier = ∅ ∧
              ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
                G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean) :=
  exists_graph_threshold_disj_of_rimProduct_bindings_of_rawGraph_or_nonnegativeSectional K A closedBinding boundaryBinding
    fun W _ _ _ D hp =>
      exists_rawGraphPresentation_or_aux_nonneg_of_certificate_of_rimProduct W D hp

end DifferentialGeometry.Geometry.Flow.RicciFlow.Geometrization.GraphManifold.Decomposition
