import DifferentialGeometry.Geometry.Comparison.OpenEmbeddingBallCapture
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.CurvatureMetricComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySlices
import DifferentialGeometry.Topology.Manifold.LocalDiffeomorph.Open
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.BackwardBallCapture

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory

universe u

theorem exists_uniform_stage_window_protection (K : ℝ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
        (p : (H.stageAt t).Carrier) (r : ℝ), 0 < r →
        τ * r ^ 2 ≤ (t : ℝ) - H.time (H.activeStage t) →
        (∀ s ∈ Icc ((t : ℝ) - τ * r ^ 2) t.val,
          ∀ x ∈ riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (3 * r),
            normSq0S (H.stageMetric (H.activeStage t) s) x 4
              (metricRm04At (H.stageMetric (H.activeStage t) s) x) ≤ K / r ^ 4) →
        ∀ s ∈ Icc ((t : ℝ) - τ * r ^ 2) t.val,
          s ∈ H.stageDomain (H.activeStage t) ∧
          riemannianClosedBallOf (H.stageMetric (H.activeStage t) s) p (2 * r) ⊆
            riemannianBallOf (H.stageMetric (H.activeStage t) t) p (3 * r) ∧
          IsCompact (riemannianClosedBallOf
            (H.stageMetric (H.activeStage t) s) p (2 * r)) := by
  obtain ⟨τ, hτ, hτbound⟩ :=
    DifferentialGeometry.PDE.RicciFlow.exists_uniform_backward_ball_capture K
  refine ⟨τ, hτ, ?_⟩
  intro H t p r hr hage hRm s hs
  let k := H.activeStage t
  let birth : ℝ := H.time k
  have hδ : 0 < τ * r ^ 2 := mul_pos hτ (sq_pos_of_pos hr)
  have hbirth : birth < (t : ℝ) := by linarith [hage, hδ]
  let S := (H.closedPrefixAt t hbirth).flow
  have hS : IsSolutionOn S := (H.closedPrefixAt t hbirth).equation
  have hmetric (v : ℝ) : S.base.metric v = H.stageMetric k v :=
    H.closedPrefixAt_metric t hbirth v
  have hRm' : ∀ u ∈ Icc ((t : ℝ) - τ * r ^ 2) t.val,
      ∀ x ∈ riemannianClosedBallOf (S.base.metric t) p (3 * r),
        normSq0S (S.base.metric u) x 4 (metricRm04At (S.base.metric u) x) ≤ K / r ^ 4 := by
    intro u hu x hx
    rw [hmetric t] at hx
    rw [hmetric u]
    exact hRm u hu x hx
  obtain ⟨hball, hcpt⟩ := hτbound (a := birth) (t := (t : ℝ)) hbirth S hS p r hr hage hRm' s hs
  have hbs : birth ≤ s := by linarith [hage, hs.1, hδ]
  let v : Icc (0 : ℝ) H.horizon :=
    ⟨s, (H.time_nonneg k).trans hbs, hs.2.trans t.property.2⟩
  have hstage : H.activeStage v = k := le_antisymm
    (H.activeStage_mono (show v ≤ t from hs.2)) (H.le_activeStage v k hbs)
  have hdom : s ∈ H.stageDomain k := by
    have hh := H.activeStage_mem v
    simpa only [hstage] using hh
  refine ⟨hdom, ?_, ?_⟩
  · simpa only [hmetric s, hmetric t] using hball
  · simpa only [hmetric s] using hcpt

end DifferentialGeometry.RicciFlow.Surgery.Topology.ObservedHistory
