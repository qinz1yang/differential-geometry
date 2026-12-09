module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.OpenRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Manifold.OrientedThreeStage.Components

public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open Surgery.Topology
namespace DifferentialGeometry.RicciFlow.Extinction.CurveShortening
universe u
variable {P : OrientedThreeStage.{u}} {a b : ℝ}

theorem incoming_component_native_solution (G : P.IncomingSlab a b)
    (c : ConnectedComponents P.Carrier) :
    ∃ F : SolutionFamily (I := ThreeModel) (M := (P.component c).Carrier),
      DifferentialGeometry.RicciFlow.IsSolutionOn F (RealTimeInterval.closedOpen a b G.lt) ∧
      (∀ t ∈ Ico a b, F.metric t = P.componentMetric (G.flow.metric t) c) ∧
      (∀ t ∈ Ico a b, ∀ x : (P.component c).Carrier,
        F.scalar t x = G.flow.scalar t x.1) := by
  let : CompactSpace (P.componentOpen c) := P.component_compact c
  let : T2Space (P.componentOpen c) := (P.component c).hausdorff
  let : IsManifold ThreeModel ∞ (P.componentOpen c) := (P.component c).smooth
  let : SigmaCompactSpace (P.componentOpen c) := inferInstance
  let F : SolutionFamily (I := ThreeModel) (M := (P.component c).Carrier) :=
    CheegerGromovCompactness.solutionOnRestrictOpen (I := ThreeModel) (M := P.Carrier)
       G.flow (P.componentOpen c)
  have hF : DifferentialGeometry.RicciFlow.IsSolutionOn F (RealTimeInterval.closedOpen a b G.lt) :=
    CheegerGromovCompactness.isSolutionOn_restrictOpen (I := ThreeModel) (M := P.Carrier)
      (D := RealTimeInterval.closedOpen a b G.lt) G.flow G.equation (P.componentOpen c)
  refine ⟨F, hF, ?_, ?_⟩
  · intro t _
    rfl
  · intro t _ x
    dsimp only [F, CheegerGromovCompactness.solutionOnRestrictOpen, SolutionFamily.scalar]
    exact CheegerGromovCompactness.metricScalarAt_restrictOpen
      (I := ThreeModel) (M := P.Carrier) (G.flow.metric t) (P.componentOpen c) x

end DifferentialGeometry.RicciFlow.Extinction.CurveShortening
