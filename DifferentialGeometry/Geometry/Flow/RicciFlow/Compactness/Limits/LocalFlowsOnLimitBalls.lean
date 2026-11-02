import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ThreeSpaceDimension
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Compactness.Limits.TracedRegionFixedScaleFlowLimit
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Geometry.Metric.Distance.Ball
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Topology.Manifold.Background

set_option autoImplicit false

noncomputable section

open Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology ENNReal

namespace FILL910

universe u

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.CheegerGromovCompactness

attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact

theorem exists_local_flows_on_limit_balls
    (H : ℕ → ObservedHistory.{u}) (t : ∀ n, Icc (0 : ℝ) (H n).horizon)
    (y : ∀ n, ((H n).stageAt (t n)).Carrier) (lam : ℕ → ℝ) (hlam : ∀ n, 0 < lam n)
    (τ K : ℕ → ℝ) (hτ : ∀ k, 0 < τ k)
    (htraced : ∀ k : ℕ, ∀ᶠ n in atTop,
      (H n).isTracedRegion (t n) (y n) (((k + 3 : ℕ) : ℝ) / Real.sqrt (lam n)) (τ k / lam n)
        (K k * lam n))
    {r₀ w : ℝ} (hr₀ : 0 < r₀) (hw : 0 < w)
    (hseed : ∀ᶠ n in atTop,
      ENNReal.ofReal (w * (r₀ / Real.sqrt (lam n)) ^ 3) ≤
        Integral.Measure.riemannianVolumeMeasure ThreeModel ((H n).stageAt (t n)).Carrier
          ((H n).stageMetric ((H n).activeStage (t n)) (t n))
          (riemannianBallOf ((H n).stageMetric ((H n).activeStage (t n)) (t n)) (y n)
            (r₀ / Real.sqrt (lam n)))) :
    let X : PointedRiemannianSeq.{u, 0, 0} ThreeModel :=
      { obj := fun n =>
          { M := ((H n).stageAt (t n)).Carrier
            basepoint := y n
            metric := scaleMetric (lam n) (hlam n)
              ((H n).stageMetric ((H n).activeStage (t n)) (t n)) } }
    ∃ (f : ℕ → ℕ), StrictMono f ∧
      ∃ (P : PointedRiemannianManifold.{u, 0, 0} ThreeModel)
        (_ : PointedRiemannianConvergenceMaps X P f),
        MetricComplete P ∧ ConnectedSpace P.M ∧
        ∀ k : ℕ, ∃ (V : Opens P.M) (G : ℝ → SmoothRiemannianMetric ThreeModel V),
          (V : Set P.M) = riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2) ∧
          G 0 = P.metric.restrictOpen V ∧
          IsSolutionOn ({ base.metric := G } : SolutionOn (I := ThreeModel) (M := V)
            (RealTimeInterval.closed (-(τ k / 2)) 0 (neg_nonpos.mpr (half_pos (hτ k)).le))) := by
  intro X
  obtain ⟨-, -, -, -, -, f, hf, P, F, -, hPc, hconn, -, V, -, hV, -, -, -, -, Gloc, hG0, hG, -⟩ :=
    ObservedHistory.exists_fixed_scale_local_flow_limit_of_traced_region_and_seed_volume H t y lam hlam τ K hτ htraced hr₀ hw hseed
  exact ⟨f, hf, P, F, hPc, hconn, fun k => ⟨V k, Gloc k, hV k, hG0 k, hG k⟩⟩

end FILL910
