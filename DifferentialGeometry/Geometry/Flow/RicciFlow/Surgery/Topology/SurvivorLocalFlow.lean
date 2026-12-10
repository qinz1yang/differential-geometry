module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.LocalPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorChartMetric
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData

public section

set_option autoImplicit false
noncomputable section

open Set Manifold TopologicalSpace
open DifferentialGeometry
open DifferentialGeometry.RicciFlow.Compactness.Solutions
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s b : ℝ} (E : MetricCutCapEvent P Q a s)

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_survivor_local_flow
    (G : Q.IncomingSlab s b) (hmetric : G.flow.metric s = E.outputMetric)
    (W : Opens E.incoming.terminalRegularOpen) (x₀ : W)
    (hW : ∀ x ∈ W, x.val ∈ interior (Subtype.val '' E.old)) :
    let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel W.isOpen)
    ∃ (F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          E.incoming.terminalRegularOpen Q.Carrier ∞)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W)),
      F.source = W ∧ IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen s b G.lt) ∧
      (∀ x ∈ W, E.RegularCrossing x.val (F x)) ∧
      S.metric s = E.terminal.metric.restrictOpen W ∧
      (∀ t (x : W) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        (S.metric t).inner x v w =
          (G.flow.metric t).inner (F x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F x w)) := by
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel W.isOpen)
  obtain ⟨F, hsource, hcross, _, hinner⟩ := E.exists_survivor_partialDiffeomorph W x₀ hW
  obtain ⟨S, hS, hpull⟩ := exists_local_solution_of_partialDiffeomorph G.flow G.equation F W
    (by rw [hsource])
  have hstart : S.metric s = E.terminal.metric.restrictOpen W := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hpull, hmetric]
    exact hinner x.val x.property v w
  exact ⟨F, S, hsource, hS, hcross, hstart, hpull⟩

variable {V XH X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace XH] {I : ModelWithCorners ℝ V XH} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace XH X]

theorem exists_survivor_local_flow_of_regularCrossing_chart
    (G : Q.IncomingSlab s b) (hmetric : G.flow.metric s = E.outputMetric)
    (φ : X → E.incoming.terminalRegularOpen) (ψ : X → Q.Carrier)
    (hφ : IsSmoothEmbedding I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ φ)
    (hdim : Module.finrank ℝ V = Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (hcross : ∀ x, E.RegularCrossing (φ x).val (ψ x)) (x₀ : X) :
    let W : Opens E.incoming.terminalRegularOpen :=
      ⟨range φ, Manifold.isOpen_range_of_isSmoothEmbedding hdim hφ⟩
    letI : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel W.isOpen)
    ∃ (F : PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
          E.incoming.terminalRegularOpen Q.Carrier ∞)
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W)),
      F.source = W ∧ ψ = (F : _ → _) ∘ φ ∧ IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen s b G.lt) ∧
      S.metric s = E.terminal.metric.restrictOpen W ∧
      ∀ t (x : W) (v w : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x),
        (S.metric t).inner x v w =
          (G.flow.metric t).inner (F x)
            (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F x v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel F x w) := by
  let W : Opens E.incoming.terminalRegularOpen :=
    ⟨range φ, Manifold.isOpen_range_of_isSmoothEmbedding hdim hφ⟩
  let : SigmaCompactSpace W := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel W.isOpen)
  obtain ⟨F, hsource, hψ, hinner⟩ :=
    E.exists_survivor_partialDiffeomorph_of_regularCrossing_chart φ ψ hφ hdim hcross x₀
  obtain ⟨S, hS, hpull⟩ := exists_local_solution_of_partialDiffeomorph G.flow G.equation F W
    (by rw [hsource]; exact Subset.rfl)
  have hstart : S.metric s = E.terminal.metric.restrictOpen W := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [hpull, hmetric]
    exact hinner x.val (by rw [hsource]; exact x.property) v w
  exact ⟨F, S, hsource, hψ, hS, hstart, hpull⟩

end DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent
