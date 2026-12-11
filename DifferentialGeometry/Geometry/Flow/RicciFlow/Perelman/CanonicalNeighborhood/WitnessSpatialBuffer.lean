module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs
public import DifferentialGeometry.Geometry.Metric.Distance.BallBuffer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.ModelWitness.Basic

public section

set_option autoImplicit false

noncomputable section
open Set Bundle
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

end Metric

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
  {D : Analysis.TimeInterval.RealTimeInterval} {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

omit [T2Space M] in
theorem WindowedModelWitness.exists_extra_spatial_buffer
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S D x t) :
    ∃ delta : ℝ, 0 < delta ∧
      riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0)
        W.model.basepoint (modelRadius eps + 1 + delta) ⊆ W.embedding.source := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  apply Geometry.Metric.exists_larger_riemannianClosedBall_subset _ hcomplete W.model.basepoint
    (by unfold modelRadius; positivity) W.embedding.open_source W.buffered_ball

omit [T2Space M] in
theorem WindowedModelWitness.exists_moving_spatial_buffer
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S D x t) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ z ∈ riemannianBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0) W.model.basepoint eta,
        ∀ r : ℝ, r ≤ modelRadius eps + 1 + eta →
          riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0) z r ⊆
            W.embedding.source := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  exact Geometry.Metric.exists_moving_riemannianClosedBall_subset _ hcomplete W.model.basepoint
    (by unfold modelRadius; positivity) W.embedding.open_source W.buffered_ball

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
