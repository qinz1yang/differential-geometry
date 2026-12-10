module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Terminal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CovariantContinuity
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Metric.TimeContinuity.CovariantEvolution
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic

public section

noncomputable section

namespace DifferentialGeometry.RicciFlow

open Set
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem exists_metric_covariant_derivative_bounds_from_terminal_values_of_local_solutions
    {c b : ℝ} (hcb : c < b) (gRef : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [SigmaCompactSpace U]
    (N : ℕ) (B : ℝ) (hB : 1 ≤ B) (K : ℝ) (hK : 0 ≤ K)
    (A : ℕ → ℝ) (hA : ∀ q, 0 ≤ A q) :
    ∃ C : ℕ → ℝ, (∀ q, 0 ≤ C q) ∧
      ∀ (gSeq : ℕ → ℝ → SmoothRiemannianMetric I M)
        (D : Analysis.TimeInterval.RealTimeInterval) (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := U)),
      (∀ i, IsSolutionOn (S i) D) →
      (∀ i t, (S i).metric t = (gSeq i t).restrictOpen U) →
      (Icc c b ⊆ D.carrier) → (Ico c b ⊆ D.regular) →
      (∀ i, ∀ t ∈ Icc c b, MetricUniformEquivalentOn U gRef (gSeq i t) B) →
      DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.MovingShiBoundOn U c b gSeq N K →
      (∀ q, 1 ≤ q → q ≤ N → ∀ i, ∀ x ∈ U,
        metricCovDerivNorm q (gSeq i b) gRef x ≤ A q) →
      ∀ q, 1 ≤ q → q ≤ N → ∀ i, ∀ t ∈ Icc c b, ∀ x ∈ U,
        metricCovDerivNorm q (gSeq i t) gRef x ≤ C q := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨C, hC, hbound⟩ :=
    exists_metric_covariant_derivative_bounds_from_terminal_values_of_evolution
      (c := c) (b := b) gRef U U.isOpen N B hB K hK A hA
  refine ⟨C, hC, ?_⟩
  intro gSeq D S hS hmet hslab hreg hequiv hShi hinit
  apply hbound gSeq hequiv hShi hinit
  · intro q _ _ i x hx
    have hc := solution_metricCovDerivNorm_continuousOn_closed_interval
      (S i) (hS i) hcb hslab hreg (gRef.restrictOpen U) q ⟨x, hx⟩
    have heq : (fun t => metricCovDerivNorm q ((S i).metric t)
        (gRef.restrictOpen U) ⟨x, hx⟩) =
        (fun t => metricCovDerivNorm q (gSeq i t) gRef x) := by
      funext t
      rw [hmet i t, DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Restriction.covNorm_restrictOpen]
    rwa [heq] at hc
  · intro q _ _ i x hx t ht v
    exact Compactness.Metric.TimeContinuity.metricCovDeriv_hasDerivAt_of_local_solution
      (gSeq i) gRef U (S i) (hS i) (hmet i) q
      (hreg (Ioo_subset_Ico_self ht)) ⟨x, hx⟩ v

end DifferentialGeometry.RicciFlow
