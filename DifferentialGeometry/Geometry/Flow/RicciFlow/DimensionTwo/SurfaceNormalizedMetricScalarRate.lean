module

public import DifferentialGeometry.Geometry.Metric.Convergence.Curvature.Scalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.DimensionTwo.SurfacePotentialGaugeFlow
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.Geometry.Metric.Convergence
open Filter Topology Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {T : ℝ} {hT : 0 < T}

def normalizedFlowMetric (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : ℝ) : SmoothRiemannianMetric I M :=
  if h : t < flowExtinctionTime S then normalizedSurfaceMetric (S.metric t) h
  else S.metric t

omit [I.Boundaryless] in
theorem metricScalarAt_normalizedFlowMetric
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) {t : ℝ}
    (ht : t < flowExtinctionTime S) (x : M) :
    metricScalarAt (normalizedFlowMetric S t) x =
      S.scalar t x * (2 * (flowExtinctionTime S - t)) := by
  rw [normalizedFlowMetric]
  simp only [ht, ↓reduceDIte]
  rw [normalizedSurfaceMetric, metricScalarAt_scaleMetric]
  simp only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar]
  rw [one_div, inv_inv, mul_comm]

theorem normalizedFlowMetric_scalar_rate_of_gauge [ConnectedSpace M] (hdim : Module.finrank ℝ E = 2)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closedOpen 0 T hT))
    (hscal : ∀ x, 0 < S.scalar 0 x) {t₀ : ℝ} (ψ : ℝ → (M ≃ₘ⟮I, I⟯ M))
    {lam B β : ℝ} (hlam : 0 < lam) (kInf : SmoothRiemannianMetric I M)
    (hlow : ∀ t ∈ Ico t₀ T, ∀ x (v : TangentSpace I x), lam * (S.metric 0).inner x v v ≤
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)).inner x v v)
    (hlowInf : ∀ x (v : TangentSpace I x), lam * (S.metric 0).inner x v v ≤
      kInf.inner x v v)
    (hbdd : ∀ t ∈ Ico t₀ T, ∀ x, ∀ q ≤ 2, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) (S.metric 0) x ≤ B)
    (hbddInf : ∀ x, ∀ q ≤ 2, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds.metricCovDerivNorm q kInf (S.metric 0) x ≤ B)
    (hrate : ∀ t ∈ Ico t₀ T, ∀ q ≤ 2, ∀ x,
      metricDerivNorm q (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
        (S.metric 0) x ≤ B * (flowExtinctionTime S - t) ^ β)
    (hround : ∀ x, metricScalarAt kInf x = 2) :
    ∃ C : ℝ, ∀ t ∈ Ico t₀ T, ∀ x,
      |S.scalar t x * (2 * (flowExtinctionTime S - t)) - 2| ≤
        C * (flowExtinctionTime S - t) ^ β := by
  have hTT : T ≤ flowExtinctionTime S := surfaceFlow_le_extinctionTime hT S hS hdim hscal
  obtain ⟨C, hC0, hC⟩ :=
    Curvature.exists_abs_metricScalarAt_sub_le (S.metric 0) isCompact_univ lam B hlam
  refine ⟨C * (3 * B), fun t ht y => ?_⟩
  have htT : t < flowExtinctionTime S := ht.2.trans_le hTT
  set x := (ψ t).symm y with hx
  have hy : ψ t x = y := (ψ t).apply_symm_apply y
  have key := hC (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
    (fun z _ ξ => hlow t ht z ξ) (fun z _ ξ => hlowInf z ξ)
    (fun z _ a ha => hbdd t ht z a ha) (fun z _ a ha => hbddInf z a ha) x (mem_univ x)
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricScalarAt_pullback, hround, hy, metricScalarAt_normalizedFlowMetric S htT] at key
  have hsum : ∑ q ∈ Finset.range 3, metricDerivNorm q
      (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf (S.metric 0) x ≤
      3 * (B * (flowExtinctionTime S - t) ^ β) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    have h0 := hrate t ht 0 (by norm_num) x
    have h1 := hrate t ht 1 (by norm_num) x
    have h2 := hrate t ht 2 (by norm_num) x
    linarith
  calc |S.scalar t y * (2 * (flowExtinctionTime S - t)) - 2|
      ≤ C * ∑ q ∈ Finset.range 3, metricDerivNorm q
          (DifferentialGeometry.Geometry.Metric.Pullback.Diffeomorph.pullbackMetric (normalizedFlowMetric S t) (ψ t)) kInf
          (S.metric 0) x := key
    _ ≤ C * (3 * (B * (flowExtinctionTime S - t) ^ β)) :=
        mul_le_mul_of_nonneg_left hsum hC0.le
    _ = C * (3 * B) * (flowExtinctionTime S - t) ^ β := by ring

end DifferentialGeometry.Geometry
