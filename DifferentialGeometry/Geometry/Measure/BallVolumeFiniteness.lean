module

public import DifferentialGeometry.Geometry.Measure.RiemannianBallVolume
public import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
public import DifferentialGeometry.Geometry.Metric.Distance.InducedMetricSpace
public import DifferentialGeometry.Geometry.Metric.Completeness
public import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper
public import DifferentialGeometry.Topology.FiberBundle.FiberBundleHausdorff

public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem ballVolume_lt_top_of_completeSpace
    {M' : Type*} [MetricSpace M'] [CompleteSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M']
    [SigmaCompactSpace M'] (g : SmoothRiemannianMetric I M')
    (hmetric : ∀ a b : M', riemannianEDistOf (I := I) g a b = ENNReal.ofReal (dist a b))
    (p : M') (r : ℝ) :
    DifferentialGeometry.Geometry.Measure.ballVolume g p r < ⊤ := by
  let : MeasurableSpace M' := borel M'
  let _ : T2Space (TangentBundle I M') :=
    DifferentialGeometry.Topology.FiberBundle.t2Space_totalSpace (F := E) (E := TangentSpace I)
  have : IsFiniteMeasureOnCompacts (Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure I M' g) :=
    Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := I) (M := M') g
  have : BorelSpace M' := ⟨rfl⟩
  have hg : RiemannianMetricComplete (I := I) g :=
    (riemannianMetricComplete_iff_completeSpace hmetric).mpr inferInstance
  have hsub : riemannianBallOf g p r ⊆ riemannianClosedBallOf g p r := by
    intro q hq
    change riemannianEDistOf (I := I) g p q ≤ ENNReal.ofReal r
    exact le_of_lt hq
  exact (measure_mono hsub).trans_lt (hg.closedEBall_isCompact p r).measure_lt_top

end DifferentialGeometry
