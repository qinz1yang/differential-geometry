module

public import DifferentialGeometry.Geometry.Comparison.CheegerGromovTaylor.InjectivityRadius.VolumeLowerBound
public import DifferentialGeometry.Geometry.Comparison.Volume.Intrinsic.Gronwall
public import DifferentialGeometry.Geometry.Exponential.Intrinsic.Framed.BallChart
public import DifferentialGeometry.Geometry.Comparison.Volume.IntrinsicAsymptoticVolumeRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.Noncollapsing.Predicates
public import DifferentialGeometry.Geometry.Comparison.Volume.FlatNoncollapsed

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open Bundle _root_.Manifold Set MeasureTheory
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open DifferentialGeometry.Integral.Measure
open CanonicalNeighborhood
open scoped _root_.Manifold ContDiff ENNReal _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  [ConnectedSpace M]

private local instance flatMeasurableE : MeasurableSpace E := borel E
private local instance flatBorelE : BorelSpace E := ⟨rfl⟩
private local instance flatMeasurableM : MeasurableSpace M := borel M
private local instance flatBorelM : BorelSpace M := ⟨rfl⟩

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem flowMetricBall_volume_eq_euclidean_of_flat_noncollapsed
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (time : D.FlowTime)
    (hcomplete : RiemannianMetricComplete (S.base.metric (time : ℝ)))
    (hflat : ∀ y : M, FlowMetricBall.rmNormSq S (time : ℝ) y = 0)
    {κ : ℝ} (hκ : 0 < κ)
    (hNC : ∀ B : FlowMetricBall S time, B.IsSpatiallyKappaNoncollapsed κ)
    (B : FlowMetricBall S time) :
    B.volume = DifferentialGeometry.Geometry.Comparison.Volume.euclideanUnitBallVolume (Module.finrank ℝ E) *
      ENNReal.ofReal (B.radius ^ Module.finrank ℝ E) := by
  have hflatMetric : ∀ y : M, Tensor0SBundle.normSq0S (I := I)
      (S.base.metric (time : ℝ)) y 4
      (metricRm04At (I := I) (S.base.metric (time : ℝ)) y) = 0 := hflat
  change riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (time : ℝ))
      (riemannianBallOf (S.base.metric (time : ℝ)) B.center B.radius) = _
  apply _root_.DifferentialGeometry.Geometry.Riemannian.VolumeComparison.riemannianBallOf_volume_eq_euclidean_of_flat_of_noncollapsed
    (S.base.metric (time : ℝ)) hcomplete hflatMetric hκ _ B.center B.radius_pos
  intro p r hr hcurv
  let ball : FlowMetricBall S time := ⟨p, r, hr⟩
  have hcontrolled : ball.IsSpatiallyRmControlled := hcurv
  have hvolume : ENNReal.ofReal κ * ENNReal.ofReal r ^ Module.finrank ℝ E ≤
      riemannianVolumeMeasure (I := I) (M := M) (S.base.metric (time : ℝ))
        (riemannianBallOf (S.base.metric (time : ℝ)) p r) := (hNC ball hcontrolled).2
  simpa only [ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hr.le] using hvolume

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions
