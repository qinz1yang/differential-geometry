module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Comparison.Volume.UniversalCoverNoncollapse
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open MeasureTheory Set
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Covering
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [LocallyPathConnectedSpace M] [SemilocallySimplyConnectedSpace M] [Inhabited M]

private local instance coverNoncollapseMeasurable : MeasurableSpace M := borel M
private local instance coverNoncollapseBorel : BorelSpace M := ⟨rfl⟩
private local instance coverNoncollapseLiftMeasurable :
    MeasurableSpace (UniversalCover M) := borel (UniversalCover M)
private local instance coverNoncollapseLiftBorel :
    BorelSpace (UniversalCover M) := ⟨rfl⟩

theorem universalCover_solution_slice_noncollapsed
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (kappa : ℝ)
    (hnoncollapse : ∀ (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D)
      (B : Noncollapsing.FlowMetricBall (I := I) (M := M) S time),
      B.IsSpatiallyKappaNoncollapsed kappa)
    (time : Analysis.TimeInterval.RealTimeInterval.FlowTime D) (x : UniversalCover M)
    (r : ℝ) (hr : 0 < r)
    (hcurvature : ∀ y ∈ riemannianBallOf (I := I)
      (UniversalCover.liftedMetric (I := I) (S.metric (time : ℝ))) x r,
      r ^ 4 * normSq0S (I := I)
        (UniversalCover.liftedMetric (I := I) (S.metric (time : ℝ))) y 4
        (metricRm04At (I := I)
          (UniversalCover.liftedMetric (I := I) (S.metric (time : ℝ))) y) ≤ 1) :
    let _ : SecondCountableTopology M := Geometry.Comparison.Volume.secondCountableTopology_of_sigmaCompact (M := M) I
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := UniversalCover M)
        (UniversalCover.liftedMetric (I := I) (S.metric (time : ℝ)))
        (riemannianBallOf (I := I)
          (UniversalCover.liftedMetric (I := I) (S.metric (time : ℝ))) x r) := by
  let _ : SecondCountableTopology M := Geometry.Comparison.Volume.secondCountableTopology_of_sigmaCompact (M := M) I
  apply DifferentialGeometry.Geometry.Comparison.Volume.noncollapsed_universalCover
    (I := I) (M := M) (S.metric (time : ℝ))
    kappa ?_ x r hr hcurvature
  intro p rho hrho hRm
  let B : Noncollapsing.FlowMetricBall (I := I) (M := M) S time := ⟨p, rho, hrho⟩
  have hB : B.IsSpatiallyRmControlled := by
    intro y hy
    simpa only [B, Noncollapsing.FlowMetricBall.rmNormSq, DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.rm04,
      metricRm04_apply] using hRm y hy
  have hvolume := (hnoncollapse time B hB).2
  change ENNReal.ofReal kappa * ENNReal.ofReal rho ^ Module.finrank ℝ E ≤
    riemannianVolumeMeasure (I := I) (M := M) (S.metric (time : ℝ))
      (riemannianBallOf (I := I) (S.metric (time : ℝ)) p rho) at hvolume
  exact hvolume

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end
