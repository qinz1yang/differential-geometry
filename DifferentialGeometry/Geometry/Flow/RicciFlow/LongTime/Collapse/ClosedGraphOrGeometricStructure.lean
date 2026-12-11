module

public import DifferentialGeometry.Geometry.Collapse.GraphManifold
public import DifferentialGeometry.Geometry.Collapse.ThresholdDisjunctive
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RawGraphPresentationLiftAlong
public import DifferentialGeometry.Analysis.Calculus.Resolvent
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Boundary.ClosedMemberModel
public import DifferentialGeometry.Geometry.Collapse.ClosedFamilyDensity
public import DifferentialGeometry.Geometry.Collapse.LocalChartFamilyWithZeroSublevelTypes
public import DifferentialGeometry.Geometry.Collapse.OrientedModelGeometry
public import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.RegularSublevel
public import DifferentialGeometry.Geometry.Collapse.ClosedModelPresentationLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.ThresholdDisjunctive
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse.StaticRegisterChainGateUniverse

public section

set_option autoImplicit false
noncomputable section
open DifferentialGeometry Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.CurvatureRadius.VolumeScale
open DifferentialGeometry.Topology.ThreeManifold
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
universe u

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

namespace ClosedModel

variable {W : CompactCarrier.{u}} {g : SmoothRiemannianMetric W.model W.Carrier}
  (M : Boundary.ClosedModel W g)

end ClosedModel

theorem a02_closed_univ (K : ℕ) (hK : Collapse.staticDerivativeOrder ≤ K) (A : ℝ → ℝ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ w₀ < euclideanThreeUnitBallVolume ∧
      ∀ (W : CompactCarrier.{u}) [ConnectedSpace W.Carrier]
        (g : SmoothRiemannianMetric W.model W.Carrier),
        (∀ p, CurvatureRadius.curvatureRadius g p ≠ ⊤) → Collapse.closedCollapseHypotheses W g K A w₀ →
          Nonempty (Geometrization.GraphPresentation.RawGraphPresentation W) ∨
            ∃ G : DifferentialGeometry.Geometry.GeometricStructure W.model W.Carrier,
              G.model = .spherical ∨ G.model = .sphericalProduct ∨ G.model = .euclidean := by
  obtain ⟨w₀, hw₀, hwu, hDI⟩ := exists_closed_graph_threshold K hK (fun w => max (A w) 1)
    (fun _ _ => lt_max_of_lt_right one_pos)
  exact ⟨w₀, hw₀, hwu, fun W _ g hfin hcol => finite_scales_disj_of_raw_or_aux_nonneg
    (Collapse.closed_aux_univ hDI) W g hfin
    (Collapse.closedCollapseHypotheses_mono_control (fun w => le_max_left (A w) 1) hcol)⟩

end DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Collapse
