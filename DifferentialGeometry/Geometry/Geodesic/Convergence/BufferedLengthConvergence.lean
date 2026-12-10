module

public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import DifferentialGeometry.Geometry.Geodesic.Convergence.MetricUnitCompactness
public import DifferentialGeometry.Geometry.Metric.Convergence.DistanceStability
import all DifferentialGeometry.Geometry.Geodesic.Convergence.MetricUnitCompactness

public section

set_option autoImplicit false

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Geodesic.Convergence

open DifferentialGeometry.Geometry.Metric.Convergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]

attribute [-instance] TensorField.tangentSpaceNormedAddCommGroup
  TensorField.tangentSpaceNormedSpace

theorem bufferedPullback_lengths_tendsto
    (hSeq : ℕ → SmoothRiemannianMetric I N) (hInf hRef : SmoothRiemannianMetric I N)
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (j : ∀ i, PartialDiffeomorph I I N (M i) ∞) (n : N)
    (hcpt : IsCompact (riemannianClosedBallOf hInf n 10))
    (hconv : MetricCPConvergenceOn (riemannianClosedBallOf hInf n 10) 0 hSeq hInf hRef)
    (hsrc : ∀ᶠ i in atTop, riemannianClosedBallOf hInf n 10 ⊆ (j i).source)
    (hmetric : ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf hInf n 10,
      ∀ v : TangentSpace I x, (hSeq i).inner x v v =
        (g i).inner (j i x) (mfderiv I I (j i : N → M i) x v)
          (mfderiv I I (j i : N → M i) x v))
    (qSeq : ℕ → N) {q : N} (hq : q ∈ riemannianBallOf hInf n 3)
    (hqSeq : Tendsto qSeq atTop (𝓝 q)) :
    Tendsto (fun i => (riemannianEDistOf (g i) (j i n) (j i (qSeq i))).toReal)
      atTop (𝓝 (riemannianEDistOf hInf n q).toReal) := by
  exact DifferentialGeometry.Geometry.Metric.tendsto_riemannianEDist_of_metric_convergence
    (R := 10) (rho := 3) hSeq hInf hRef n (by norm_num) (by norm_num)
    hcpt hconv (g := g) j hsrc hmetric qSeq q hqSeq hq

theorem realIdentity_buffered_lengths_tendsto :
    let g := euclideanMetric (E := ℝ)
    Tendsto (fun _i : ℕ => (riemannianEDistOf g (0 : ℝ) 1).toReal)
      atTop (𝓝 (riemannianEDistOf g (0 : ℝ) 1).toReal) := by
  let g := euclideanMetric (E := ℝ)
  let j := (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).toPartialDiffeomorph
  have hd (x y : ℝ) : riemannianEDistOf g x y = ENNReal.ofReal (dist x y) := by
    rw [riemannianEDistOf_eq_riemannianEDist g isMetricNorm_euclideanMetric,
      ← IsRiemannianManifold.out (I := 𝓘(ℝ, ℝ)), edist_dist]
  have hball : riemannianClosedBallOf g 0 10 = Metric.closedBall (0 : ℝ) 10 := by
    ext x
    change riemannianEDistOf g 0 x ≤ ENNReal.ofReal 10 ↔ dist x 0 ≤ 10
    rw [hd]
    simpa only [dist_comm] using
      (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 10))
  apply bufferedPullback_lengths_tendsto (fun _i : ℕ => g) g g (fun _i : ℕ => g)
    (fun _i : ℕ => j) (0 : ℝ) (hball ▸ isCompact_closedBall 0 10)
  · intro epsilon hepsilon
    exact ⟨0, fun _i _hi => by rw [DerivativeNorm.metricDerivNormSupOn_self]; exact hepsilon⟩
  · exact Eventually.of_forall (fun _i x _hx => by trivial)
  · exact Eventually.of_forall (fun _i x _hx v => by
      change g.inner x v v = g.inner x (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id x v)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id x v)
      rw [mfderiv_id]
      rfl)
  · change riemannianEDistOf g (0 : ℝ) 1 < ENNReal.ofReal 3
    rw [hd]
    norm_num [Real.dist_eq]
  · exact tendsto_const_nhds

end DifferentialGeometry.Geometry.Geodesic.Convergence
