module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CurvatureNormalization
public import DifferentialGeometry.Geometry.Metric.Distance.BallBuffer
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornGeometry.Defs

public section

set_option autoImplicit false

noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open DifferentialGeometry.Topology.Homotopy.LoopModel
open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

section Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]

end Metric

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle

variable {M : Type u} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] {D : Analysis.TimeInterval.RealTimeInterval}
  {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)}

theorem WindowedModelWitness.eventually_recentered_model
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S D x t) :
    ∀ᶠ z in 𝓝 W.model.basepoint, ∃ hQ : 0 < W.model.S.scalar 0 z,
      let A := curvatureNormalizedFlow W.model W.model_ancient.carrier_eq
        W.model_ancient.regular_eq 0 (W.model.S.scalar 0 z) hQ
        (by change (0 : ℝ) ≤ 0; exact le_rfl) z
      IsAncientKappaSolution kappa A ∧ PointedFlowScalarAtBase A 1 ∧
        riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (A.S.metric 0)
          A.basepoint (modelRadius eps + 1) ⊆ W.embedding.source := by
  let : NeZero (Module.finrank ℝ ThreeSpace) := ⟨by simp [ThreeSpace]⟩
  have hcomplete : RiemannianMetricComplete (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (W.model.S.metric 0) := by
    refine ⟨?_⟩
    exact DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.MetricComplete.complete (W.model.atTime 0)
      (W.model_ancient.complete 0 (by change (0 : ℝ) ≤ 0; exact le_rfl))
  have hscalar : ContinuousAt (fun z => W.model.S.scalar 0 z) W.model.basepoint := by
    exact (metricScalar_smooth (W.model.S.metric 0)).continuous.continuousAt
  have hbase : W.model.S.scalar 0 W.model.basepoint = 1 := W.model_scalar_base
  filter_upwards [Geometry.Metric.eventually_scaled_closedBall_subset (W.model.S.metric 0)
    hcomplete W.model.basepoint (by unfold modelRadius; positivity)
    W.embedding.open_source W.buffered_ball (fun z => W.model.S.scalar 0 z)
    hscalar hbase] with z hz
  obtain ⟨hQ, hball⟩ := hz
  refine ⟨hQ,
    isAncientKappaSolution_curvatureNormalizedFlow W.model W.model_ancient
      0 _ hQ (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl,
    curvatureNormalizedFlow_scalar_base W.model W.model_ancient.carrier_eq
      W.model_ancient.regular_eq 0 _ hQ
      (by change (0 : ℝ) ≤ 0; exact le_rfl) z rfl, ?_⟩
  change riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel)
    (rescaledMetric W.model.S 0 (W.model.S.scalar 0 z) hQ 0) z
    (modelRadius eps + 1) ⊆ W.embedding.source
  simpa only [rescaledMetric, parabolicTime_zero] using hball

theorem WindowedModelWitness.eventually_recentered_model_at_source [T2Space M]
    {eps kappa : ℝ} {x : M} {t : ℝ} (W : WindowedModelWitness eps kappa S D x t) :
    ∀ᶠ y in 𝓝 x, 0 < S.scalar t y ∧
      ∃ hQ : 0 < W.model.S.scalar 0 (W.embedding.symm y),
        let A := curvatureNormalizedFlow W.model W.model_ancient.carrier_eq
          W.model_ancient.regular_eq 0 (W.model.S.scalar 0 (W.embedding.symm y)) hQ
          (by change (0 : ℝ) ≤ 0; exact le_rfl) (W.embedding.symm y)
        IsAncientKappaSolution kappa A ∧ PointedFlowScalarAtBase A 1 ∧
          W.embedding A.basepoint = y ∧
          riemannianClosedBallOf (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (A.S.metric 0)
            A.basepoint (modelRadius eps + 1) ⊆ W.embedding.source := by
  have hp : W.model.basepoint ∈ W.embedding.source := by
    apply W.buffered_ball
    change riemannianEDistOf (W.model.S.metric 0) W.model.basepoint W.model.basepoint ≤ _
    rw [riemannianEDistOf_self]
    exact zero_le
  have hx : x ∈ W.embedding.target := by
    simpa only [W.base_map] using W.embedding.map_source' hp
  have hinv : W.embedding.symm x = W.model.basepoint := by
    exact (congrArg (W.embedding.symm : M → W.model.M) W.base_map.symm).trans
      (W.embedding.left_inv' hp)
  have hcontinuous := W.embedding.symm.contMDiffOn_toFun.continuousOn.continuousAt
    (W.embedding.open_target.mem_nhds hx)
  have htend : Tendsto (W.embedding.symm : M → W.model.M) (𝓝 x) (𝓝 W.model.basepoint) := by
    simpa only [hinv] using hcontinuous.tendsto
  have hsourcePositive : ∀ᶠ y in 𝓝 x, 0 < S.scalar t y :=
    (metricScalar_smooth (S.metric t)).continuous.continuousAt.eventually
      (Ioi_mem_nhds W.scalar_pos)
  filter_upwards [htend.eventually W.eventually_recentered_model,
    W.embedding.open_target.mem_nhds hx, hsourcePositive] with y hy hyt hpos
  obtain ⟨hQ, hancient, hscalar, hball⟩ := hy
  exact ⟨hpos, hQ, hancient, hscalar, W.embedding.right_inv' hyt, hball⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

end
