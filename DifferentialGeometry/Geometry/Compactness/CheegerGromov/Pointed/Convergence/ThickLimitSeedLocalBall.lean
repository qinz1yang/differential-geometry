import Mathlib
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.AmbientQuadraticControl
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage
import DifferentialGeometry.Geometry.Metric.Comparison.PartialDiffeomorphDistance
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.BallImage

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.CheegerGromovCompactness

open Filter
open scoped ENNReal

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

variable {X : PointedRiemannianSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {phi : ℕ → ℕ}

omit [I.Boundaryless] in
theorem PointedRiemannianConvergenceMaps.eventually_edist_map_le_local
    (F : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData F)
    (href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
    (p : P.M) {r R L : ℝ} (hr : 0 ≤ r) (hbuf : 3 * r < R) (hL : 1 < L)
    (hK : IsCompact (riemannianClosedBallOf P.metric p R)) :
    ∀ᶠ i in atTop, riemannianClosedBallOf P.metric p R ⊆ F.source i ∧
      ∀ x ∈ riemannianClosedBallOf P.metric p r,
        ∀ y ∈ riemannianClosedBallOf P.metric p r,
          riemannianEDistOf (X.obj (phi i)).metric (F.map i x) (F.map i y) ≤
            ENNReal.ofReal L * riemannianEDistOf P.metric x y := by
  exact PointedRiemannianConvergenceMaps.eventually_edist_map_le_of_isCompact_closedBall
    F C href p hr hbuf hL hK

omit [I.Boundaryless] in
theorem PointedRiemannianConvergenceMaps.eventually_ball_subset_image_local
    (F : PointedRiemannianConvergenceMaps X P phi)
    (C : MetricConvergenceData F)
    (href : ∀ i, (C.domain i).referenceMetric = (C.domain i).limitMetric)
    (p : P.M) {A R L : ℝ}
    (hL : 1 < L) (hmargin : L * A < R)
    (hK : IsCompact (riemannianClosedBallOf P.metric p R)) :
    ∀ᶠ i in atTop, riemannianClosedBallOf P.metric p R ⊆ F.source i ∧
      riemannianBallOf (X.obj (phi i)).metric (F.map i p) A ⊆
        F.map i '' riemannianClosedBallOf P.metric p R := by
  exact PointedRiemannianConvergenceMaps.eventually_ball_subset_image_of_isCompact_closedBall
    F C href p hL hmargin hK

end DifferentialGeometry.CheegerGromovCompactness
