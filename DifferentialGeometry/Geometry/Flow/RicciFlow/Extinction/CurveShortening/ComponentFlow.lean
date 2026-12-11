module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold.Background
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b : ℝ}

theorem incoming_component_native_solution (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier) :
    ∃ F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := (P.component c).Carrier),
      DifferentialGeometry.RicciFlow.IsSolutionOn F (Analysis.TimeInterval.RealTimeInterval.closedOpen a b G.lt) ∧
      (∀ t ∈ Ico a b, F.metric t = P.componentMetric (G.flow.metric t) c) ∧
      (∀ t ∈ Ico a b, ∀ x : (P.component c).Carrier,
        F.scalar t x = G.flow.scalar t x.1) := by
  let : CompactSpace (P.componentOpen c) := P.component_compact c
  let : T2Space (P.componentOpen c) := (P.component c).hausdorff
  let : IsManifold ThreeModel ∞ (P.componentOpen c) := (P.component c).smooth
  let : SigmaCompactSpace (P.componentOpen c) := inferInstance
  let F : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := ThreeModel) (M := (P.component c).Carrier) :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen (I := ThreeModel) (M := P.Carrier)
       G.flow (P.componentOpen c)
  have hF : DifferentialGeometry.RicciFlow.IsSolutionOn F (Analysis.TimeInterval.RealTimeInterval.closedOpen a b G.lt) :=
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen (I := ThreeModel) (M := P.Carrier)
      (D := Analysis.TimeInterval.RealTimeInterval.closedOpen a b G.lt) G.flow G.equation (P.componentOpen c)
  refine ⟨F, hF, ?_, ?_⟩
  · intro t _
    rfl
  · intro t _ x
    dsimp only [F, DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.solutionOnRestrictOpen, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
    exact RicciRestriction.metricScalarAt_restrictOpen
      (I := ThreeModel) (M := P.Carrier) (G.flow.metric t) (P.componentOpen c) x

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
