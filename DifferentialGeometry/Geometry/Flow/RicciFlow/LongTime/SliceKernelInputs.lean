module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MicroGlueSliceTransfer

public section


set_option autoImplicit false


open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem curvDerivNormSq_restrictOpen {M : Type*} [TopologicalSpace M]
    [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel M) (U : TopologicalSpace.Opens M) (j : ℕ) (x : U) :
    CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) j (g.restrictOpen U) x =
      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) j g x.val := by
  have h := CurvatureOperator.Derivatives.curvDerivNorm_restrictOpen (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) g U j x
  have h1 : ∀ (N : Type _) [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N]
      [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N] [T2Space N] (m : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N) (z : N),
      CurvatureOperator.Derivatives.curvDerivNormSq (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) j m z =
        CurvatureOperator.Derivatives.curvDerivNorm (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) j m z ^ 2 := by
    intro N _ _ _ _ m z
    unfold CurvatureOperator.Derivatives.curvDerivNorm
    rw [Real.sq_sqrt]
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg _ _ _ _
  rw [h1, h1, h]

theorem slice_hfinal {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g}
    {δ : ℝ → ℝ} (Hp : DifferentialGeometry.RicciFlow.LongTime.AnalyticSurgeryProfile F δ) (s : RegularSlice F.observation)
    (Ctime : ℝ≥0) (q : ℝ) (hP2 : hasUniformScalarTimeDerivativeBound Hp Ctime)
    (hq : (Hp.parameters.neckRadius s.time ^ 2)⁻¹ ≤ q) :
    ∀ x : ((sliceHistory F s).stage (Fin.last (sliceHistory F s).eventCount)).Carrier,
      ∀ t ∈ Ioo ((sliceHistory F s).time (Fin.last (sliceHistory F s).eventCount)) s.time,
        q < ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt le_rfl).flow.scalar t x →
        |derivWithin (fun v => ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt
            le_rfl).flow.scalar v x) (Iic t) t| ≤
          Ctime * ((sliceSlab F s).restrictIncoming le_rfl (sliceSlab F s).lt
            le_rfl).flow.scalar t x ^ 2 :=
  fun x t ht hqx => sliceSlab_derivative Hp s Ctime q hP2 hq x t ht hqx

theorem exists_a0_slice {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (g : P.Metric)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ s : RegularSlice F.observation,
      (∀ x, InFixedHamiltonIveyRegion ((sliceHistory F s).initialMetric 0) a₀ x) ∧
      ∀ x, -3 / a₀ ≤ metricScalarAt ((sliceHistory F s).initialMetric 0) x := by
  obtain ⟨a₀, ha₀, hi⟩ := exists_pos_fixedHamiltonIveyRegion_for_identified_histories P g
  refine ⟨a₀, ha₀, fun s => ?_⟩
  exact hi (F.tower.history (sliceIndex F s)).toHistory (F.observation.initial _)

end DifferentialGeometry.RicciFlow.LongTime
