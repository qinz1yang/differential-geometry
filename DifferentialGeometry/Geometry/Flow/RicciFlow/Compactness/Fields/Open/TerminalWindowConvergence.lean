module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.TerminalWindowExtensions
public import DifferentialGeometry.Geometry.Metric.Convergence.Window.EventualBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.TerminalTimeLipschitzPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.Convergence

public section

noncomputable section


namespace DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit

open Set Filter
open DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
open scoped _root_.Manifold ContDiff _root_.Topology

universe u

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.t2 PointedFlowData.sigmaCompact
  PointedFlowData.t2TangentBundle DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.topology
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.charted DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.smooth
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2 DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.sigmaCompact
  DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.PointedRiemannianManifold.t2TangentBundle

theorem exists_bumpMetricConvergence_on_window
    {X : Foundations.FlowSequence.{u}} {depthBound : ℝ} (L : StaticTerminalLimit X depthBound)
    {width : ℝ} (hw : 0 < width) (hwd : width < depthBound) :
    let Y := L.windowSequence (hw.le.trans hwd.le)
    let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold Y L.space L.subseq L.maps
    ∃ (bf : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.BumpFamily Phi) (hsrc : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.SourceIsSigmaCompact Phi)
      (_ : DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.TargetIsSigmaCompact Phi) (rho : ℕ → ℕ), StrictMono rho ∧
      ∃ gInf : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel L.space.M,
        DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.Open.BumpMetricConvergence Phi L.space.metric bf hsrc rho gInf (-width) 0 := by
  classical
  let Y := L.windowSequence (hw.le.trans hwd.le)
  let Phi := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.pointedCGHMapsOfManifold Y L.space L.subseq L.maps
  obtain ⟨bf, hsrc, htgt, hG, hind⟩ := L.exists_metric_extensions_on_window hw hwd
  let G := DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.gSeqExt Phi L.space.metric bf hsrc
  obtain ⟨rho, hrho, gInf, hconv⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.Window.exists_metric_subsequence_tendsto_uniformly_on_time_interval_of_eventual_pointwise_lower
      (neg_nonpos.mpr hw.le) L.space.metric G hind
      (L.eventually_metric_time_lipschitz_of_local_pullbacks hw hwd G hG)
      (by
        intro t ht q K hK
        obtain ⟨C, _hC, hbound⟩ := L.eventually_covariant_bounds_of_local_pullbacks
          hw hwd G hG K hK q
        exact ⟨C, hbound.mono fun i hi x hx => hi q le_rfl t ht x hx⟩)
      (by
        intro t ht x
        obtain ⟨c, hc, hbound⟩ := L.eventually_metric_lower_bound_of_local_pullbacks
          hw hwd G hG {x} isCompact_singleton
        exact ⟨c, hc, hbound.mono fun i hi v => hi t ht x (mem_singleton x) v⟩)
  refine ⟨bf, hsrc, htgt, rho, hrho, gInf, hconv, ?_⟩
  intro K hK p epsilon hepsilon
  obtain ⟨N, hN⟩ := hconv K hK p epsilon hepsilon
  exact ⟨N, fun i hi t ht q hq x hx =>
    (DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.derivNorm_le_sup hK hq (G (rho i) t) (gInf t) L.space.metric hx).trans_lt
      (hN i hi t ht)⟩

end DifferentialGeometry.RicciFlow.Compactness.Limits.StaticTerminalLimit
