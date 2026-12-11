module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence

public section

set_option autoImplicit false

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage.IncomingSlab
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.exists_compact_relative_quad_bound (L : G.TerminalLimitMetric)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s, ∀ x ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      |((G.flow.metric t).restrictOpen G.terminalRegularOpen).inner x v v -
        L.metric.inner x v v| ≤ ε *
        ((G.flow.metric t).restrictOpen G.terminalRegularOpen).inner x v v := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace P.Carrier
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  have he : 0 < 1 + ε := by linarith
  obtain ⟨d, hd, hbound⟩ := L.converges K hK 0 (ε / (1 + ε)) (div_pos hε he)
  refine ⟨d, hd, ?_⟩
  intro t ht x hx v
  let gt := (G.flow.metric t).restrictOpen G.terminalRegularOpen
  have herr := DifferentialGeometry.Geometry.Metric.Convergence.metricDifference_abs_le
    gt L.metric L.metric x v v
  rw [mul_assoc, Real.mul_self_sqrt (DifferentialGeometry.metric_inner_self_nonneg
    L.metric x v)] at herr
  have herr' := herr.trans (mul_le_mul_of_nonneg_right (hbound t ht x hx).le
    (DifferentialGeometry.metric_inner_self_nonneg L.metric x v))
  have heq : (1 + ε) * (ε / (1 + ε)) = ε := by
    field_simp
  have hnorm : |gt.inner x v v - L.metric.inner x v v| ≤ ε * gt.inner x v v := by
    have habs : 0 ≤ |gt.inner x v v - L.metric.inner x v v| := abs_nonneg _
    have hscaled := mul_le_mul_of_nonneg_left herr' he.le
    rw [← mul_assoc, heq] at hscaled
    have hless : L.metric.inner x v v - gt.inner x v v ≤
        |gt.inner x v v - L.metric.inner x v v| := by
      linarith [neg_abs_le (gt.inner x v v - L.metric.inner x v v)]
    nlinarith
  exact hnorm

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.exists_compact_quad_bound (L : G.TerminalLimitMetric)
    {K : Set G.terminalRegularOpen} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ d ∈ Ico a s, ∀ t ∈ Ioo d s, ∀ x ∈ K, ∀ v : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel x,
      L.metric.inner x v v ≤ (1 + ε) *
        ((G.flow.metric t).restrictOpen G.terminalRegularOpen).inner x v v := by
  obtain ⟨d, hd, hbound⟩ := L.exists_compact_relative_quad_bound hK hε
  refine ⟨d, hd, ?_⟩
  intro t ht x hx v
  have h := (abs_le.mp (hbound t ht x hx v)).1
  linarith

end OrientedThreeStage.IncomingSlab

end DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric
