import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.InverseSpatialNeckTransfer
import DifferentialGeometry.Geometry.Neck.ScalarSeparation
import DifferentialGeometry.Geometry.Neck.SpatialFixedRecentering
import DifferentialGeometry.Geometry.Neck.SpatialTolerance
import DifferentialGeometry.Geometry.Neck.FiniteHornGeometry
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Defs
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.InverseCapture
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Scalar
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Distance.Basic
import DifferentialGeometry.Geometry.Neck.Spatial
import DifferentialGeometry.Geometry.Compactness.NeckClosedness

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact

variable {X : PointedRiemannianSeq.{u, 0, 0} I3} {L : PointedRiemannianManifold.{u, 0, 0} I3}
  {f : ℕ → ℕ} {F : PointedRiemannianConvergenceMaps X L f}

theorem nonempty_spatial_neck_at_limit_of_endpoint_blowup
    (C : MetricConvergenceData F)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData F n)
    {alpha : ℝ} (halpha : 0 < alpha) (halphaSmall : alpha < 1 / 11)
    (x y : ∀ n, (X.obj (f n)).M) (z : L.M)
    {rho t : ℝ} (ht : 0 ≤ t) (htrho : t < rho)
    (hcompact : ∀ r : ℝ, 0 ≤ r → r < rho →
      IsCompact (riemannianClosedBallOf L.metric L.basepoint r))
    (hscalar : 2 < metricScalarAt L.metric z)
    (hconv : Tendsto (fun n => (F.partialDiffeomorph n).symm (x n)) atTop (𝓝 z))
    (hy : Tendsto (fun n => metricScalarAt (X.obj (f n)).metric (y n)) atTop atTop)
    (ell : ℕ → ℝ) (hell : Tendsto ell atTop (𝓝 rho))
    (hdist : ∀ᶠ n in atTop, riemannianEDistOf (X.obj (f n)).metric (x n) (y n) ≤
      ENNReal.ofReal (ell n - t))
    (hbase : ∀ᶠ n in atTop, riemannianEDistOf (X.obj (f n)).metric
      (X.obj (f n)).basepoint (x n) ≤ ENNReal.ofReal t)
    (hnecks : ∀ᶠ n in atTop, Nonempty (SpatialNeck (X.obj (f n)).metric
      (min (neckModelTolerance (alpha / 26000)) ((alpha / 26000) / 64)) (x n))) :
    Nonempty (SpatialNeck L.metric alpha z) :=
  DifferentialGeometry.Geometry.SpatialNeck.nonempty_of_pointed_limit_blowup C hcanonical
    halpha halphaSmall x y z ht htrho hcompact hscalar hconv hy ell hell hdist hbase hnecks

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
