import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedObservationData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingBirthGradientPortC11P
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep

set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff NNReal Topology
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

theorem NativeEstimates.time_derivative_gradient_on_stage
    {K : RetainedCoreHistory.{u}}
    {ε C1 C2 C1s C2s qcan qs τmin : ℝ} {Ctime Cgrad : ℝ≥0}
    (hEst : NativeEstimates K ε C1 C2 C1s C2s qcan qs τmin Ctime Cgrad)
    (hqcan : 0 < qcan)
    (j : Fin (K.eventCount + 1)) (s : ℝ)
    (hs : s ∈ Ico (K.time j) (K.toHistory.stageEndTime j))
    (y : (K.stage j).Carrier)
    (hscalar : qcan < metricScalarAt (K.toHistory.stageMetric j s) y) :
    (K.time j < s →
      |derivWithin (fun v => metricScalarAt (K.toHistory.stageMetric j v) y) (Iic s) s| ≤
        Ctime * metricScalarAt (K.toHistory.stageMetric j s) y ^ 2) ∧
    ∀ v : TangentSpace I3 y,
      |(show ℝ from mfderiv I3 𝓘(ℝ, ℝ)
        (metricScalarAt (K.toHistory.stageMetric j s)) y v)| ≤
      Cgrad * metricScalarAt (K.toHistory.stageMetric j s) y *
        Real.sqrt (metricScalarAt (K.toHistory.stageMetric j s) y) *
        Real.sqrt ((K.toHistory.stageMetric j s).inner y v v) := by
  have onSlab : ∀ {Q : OrientedThreeStage.{u}} {a b : ℝ} (G : Q.IncomingSlab a b),
      G.DerivativeBoundBefore Ctime qcan b → G.GradientBoundBefore Cgrad qcan b →
      ∀ (t : ℝ), t ∈ Ico a b → ∀ (x : Q.Carrier), qcan < G.flow.scalar t x →
      (a < t → |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤
        Ctime * G.flow.scalar t x ^ 2) ∧
      ∀ v : TangentSpace I3 x,
        |Perelman.CanonicalNeighborhood.scalarDifferential G.flow t x v| ≤
          Cgrad * G.flow.scalar t x * Real.sqrt (G.flow.scalar t x) *
            Real.sqrt ((G.flow.base.metric t).inner x v v) := by
    intro Q a b G hder hgrad t ht x hx
    refine ⟨fun hstrict => hder x t ⟨hstrict, ht.2⟩ hx, ?_⟩
    rcases eq_or_lt_of_le ht.1 with heq | hstrict
    · subst t
      exact G.abs_scalarDifferential_le_at_birth_of_gradientBoundBefore hqcan hgrad x hx
    · exact hgrad x t ⟨hstrict, ht.2⟩ hx
  cases j using Fin.lastCases with
  | last =>
    rw [K.toHistory.stageEndTime_last] at hs
    have hfinal : K.time (Fin.last K.eventCount) < K.horizon := hs.1.trans_lt hs.2
    let G := (K.finalSlab hfinal).restrictIncoming le_rfl hfinal le_rfl
    have hfun : K.toHistory.stageMetric (Fin.last K.eventCount) =
        (K.finalSlab hfinal).flow.base.metric := funext fun τ =>
      ObservedHistory.stageMetric_last_of_lt (H := K.toHistory) (h := hfinal) τ
    rw [hfun] at hscalar ⊢
    exact onSlab G (hEst.2 hfinal).1 (hEst.2 hfinal).2.1 s hs y hscalar
  | cast i =>
    rw [K.toHistory.stageEndTime_castSucc] at hs
    have hfun : K.toHistory.stageMetric i.castSucc =
        (K.toHistory.event i).incoming.flow.base.metric := funext fun τ =>
      ObservedHistory.stageMetric_castSucc_apply (H := K.toHistory) i τ
    rw [hfun] at hscalar ⊢
    exact onSlab (K.toHistory.event i).incoming (hEst.1 i).1 (hEst.1 i).2.1 s hs y hscalar

end DifferentialGeometry.RicciFlow.Surgery
