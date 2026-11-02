import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import DifferentialGeometry.Geometry.Comparison.BallCapture
import DifferentialGeometry.Geometry.Comparison.HopfRinow.Proper

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Geometry.Riemannian

universe u uE uH

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [NeZero (Module.finrank ℝ E)]

omit [CompleteSpace E] in
theorem metricSourceCapture_of_metric_lower_crossModel
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {f : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps (I := I) X P f)
    (hcomplete : MetricComplete P) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ R : ℝ, 0 < R → ∀ᶠ i in Filter.atTop,
      riemannianClosedBallOf (I := I) P.metric P.basepoint R ⊆
        (F.partialDiffeomorph i).source ∧
      ∀ y ∈ riemannianClosedBallOf (I := I) P.metric P.basepoint R,
        ∀ v : TangentSpace I y,
          P.metric.inner y v v ≤ L ^ 2 * (X.obj (f i)).metric.inner
            (F.partialDiffeomorph i y)
            (mfderiv I I (F.partialDiffeomorph i) y v)
            (mfderiv I I (F.partialDiffeomorph i) y v)) :
    ∀ r : ℝ, 0 < r → ∀ᶠ i in Filter.atTop,
      riemannianBallOf (I := I) (X.obj (f i)).metric (X.obj (f i)).basepoint r ⊆
        (F.partialDiffeomorph i) '' (F.partialDiffeomorph i).source := by
  have hrs : RiemannianMetricComplete (I := I) P.metric :=
    ⟨MetricComplete.complete P hcomplete⟩
  intro r hr
  have hR : 0 < L * r + 1 := by positivity
  have hrr : r ≤ (L * r + 1) / L := by
    rw [le_div_iff₀ hL]
    linarith [hr.le, hL]
  have hK : IsCompact
      (riemannianClosedBallOf (I := I) P.metric P.basepoint (L * r + 1)) :=
    RiemannianMetricComplete.closedEBall_isCompact hrs P.basepoint (L * r + 1)
  filter_upwards [hlower (L * r + 1) hR] with i hi
  obtain ⟨hsrc, hbd⟩ := hi
  have hcap := DifferentialGeometry.PartialDiffeomorph.ball_subset_image_closedBall_of_metric_lower
    (J := I) (I := I) P.metric ((X.obj (f i)).metric) (F.partialDiffeomorph i) P.basepoint
    hR hL hK hsrc hbd
  have hbase : (F.partialDiffeomorph i) P.basepoint = (X.obj (f i)).basepoint :=
    F.basepoint_map i
  intro z hz
  have hz' : z ∈ riemannianBallOf (I := I) ((X.obj (f i)).metric)
      ((F.partialDiffeomorph i) P.basepoint) ((L * r + 1) / L) := by
    rw [hbase]
    exact riemannianBallOf_mono _ _ hrr hz
  obtain ⟨w, hw, hwz⟩ := hcap hz'
  exact ⟨w, hsrc hw, hwz⟩

end DifferentialGeometry.CheegerGromovCompactness
