import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Order.IsLocallyClosed
import Mathlib.Topology.UniformSpace.Ascoli
import DifferentialGeometry.Geometry.Geodesic.Convergence.BufferedGeodesicEquation
import DifferentialGeometry.Geometry.Metric.Path.RiemannianHopfRinow
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph
import DifferentialGeometry.Geometry.Metric.Distance.RestrictOpen

set_option autoImplicit false

noncomputable section

open Set Bundle
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Riemannian.Geodesic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [CompleteSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

theorem bufferedOpen_restricted_edist_eq
    (g : SmoothRiemannianMetric I M) (hNorm : IsMetricNorm g)
    (U : TopologicalSpace.Opens M) (n q : U)
    (hbuffer : Metric.closedBall (n : M) 10 ⊆ U)
    (hq : (q : M) ∈ Metric.ball (n : M) 3) :
    riemannianEDistOf (g.restrictOpen U) n q = edist (n : M) (q : M) := by
  let : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    hNorm.isContinuousRiemannianBundle
  refine DifferentialGeometry.Geometry.Metric.riemannianEDistOf_restrictOpen_eq_of_closedBall_subset
    (I := I) g hNorm U (n := n) (q := q) ?_
  refine (_root_.Metric.closedBall_subset_closedBall ?_ (x := (n : M))).trans hbuffer
  have hq' : dist (n : M) (q : M) < 3 := by
    simpa only [dist_comm] using (Metric.mem_ball.mp hq)
  linarith

private theorem realMetricNorm : IsMetricNorm (euclideanMetric (E := ℝ)) := by
  intro x v
  rw [← ofReal_norm, euclideanMetric_inner, real_inner_self_eq_norm_sq,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg v)]

theorem realOpen_restricted_edist_eq :
    let U : TopologicalSpace.Opens ℝ := ⟨Ioo (-11) 11, isOpen_Ioo⟩
    let n : U := ⟨0, by constructor <;> norm_num⟩
    let q : U := ⟨1, by constructor <;> norm_num⟩
    riemannianEDistOf ((euclideanMetric (E := ℝ)).restrictOpen U) n q = edist (0 : ℝ) 1 := by
  let U : TopologicalSpace.Opens ℝ := ⟨Ioo (-11) 11, isOpen_Ioo⟩
  let n : U := ⟨0, by constructor <;> norm_num⟩
  let q : U := ⟨1, by constructor <;> norm_num⟩
  apply bufferedOpen_restricted_edist_eq (euclideanMetric (E := ℝ)) realMetricNorm U n q
  · intro x hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · norm_num [Metric.mem_ball, Real.dist_eq, n, q]

end DifferentialGeometry.Geometry.Riemannian.Geodesic
