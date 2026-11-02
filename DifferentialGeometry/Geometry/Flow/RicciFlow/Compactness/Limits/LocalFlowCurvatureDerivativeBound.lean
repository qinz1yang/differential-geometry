import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits.ThreeSpaceDimension
import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.CurvatureDerivativeLimitBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Compactness.Limits.TracedRegionFixedScaleFlowLimit
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance
import DifferentialGeometry.Analysis.TimeInterval
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.Maps
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Norm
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

theorem exists_local_flows_on_limit_balls_with_curvature_derivative_bound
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
        ∃ (V : ℕ → Opens P.M) (Gloc : ∀ k : ℕ, ℝ → SmoothRiemannianMetric ThreeModel (V k)),
          (∀ k, (V k : Set P.M) =
            riemannianBallOf P.metric P.basepoint (((k + 1 : ℕ) : ℝ) / 2)) ∧
          (∀ k, Gloc k 0 = P.metric.restrictOpen (V k)) ∧
          (∀ k, IsSolutionOn ({ base.metric := Gloc k } :
            SolutionOn (I := ThreeModel) (M := V k)
              (RealTimeInterval.closed (-(τ k / 2)) 0 (neg_nonpos.mpr (half_pos (hτ k)).le)))) ∧
          (∀ k l, ∀ s ∈ Icc (-(τ k / 2)) 0, s ∈ Icc (-(τ l / 2)) 0 →
            (Gloc k s).restrictOpenOfSubset (inf_le_left : V k ⊓ V l ≤ V k) =
              (Gloc l s).restrictOpenOfSubset (inf_le_right : V k ⊓ V l ≤ V l)) ∧
          ∀ k, ∀ s ∈ Icc (-(τ k / 2)) 0, ∀ z : V k,
            curvDerivNormSq 0 (Gloc k s) z ≤ K k ^ 2 := by
  intro X
  obtain ⟨W, h, hdata, -, -, f, hf, P, F, -, hPc, hconn, -, V, N, hV, -, φ, hφ, -, Gloc, hG0, hG,
    hGcompat, ψ, hψ, hconv⟩ :=
    ObservedHistory.exists_fixed_scale_local_flow_limit_of_traced_region_and_seed_volume H t y lam hlam τ K hτ htraced hr₀ hw hseed
  refine ⟨f, hf, P, F, hPc, hconn, V, Gloc, hV, hG0, hG, hGcompat, ?_⟩
  refine curvDerivNormSq_zero_le_of_local_flow_limit (X := X) (W := W) (h := h) (N := N) (φ := φ)
    (hφ := hφ) (c := fun k => τ k / 2) hf hψ hconv fun k => ?_
  filter_upwards [hdata k] with n hn s hs x
  exact hn.2.2.2.1 s ⟨(neg_le_neg (half_lt_self (hτ k)).le).trans hs.1, hs.2⟩ x

end FILL910
