module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.Calculus.Derivative.MaximumPrincipleLimit

public section

set_option autoImplicit false
noncomputable section

open Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem metricScalarAt_le_max_terminal_of_deriv_nonneg_above
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (g r gRef rRef : SmoothRiemannianMetric I M) (x : M) {a b t q0 : ℝ}
    (ht : t ∈ Icc a b) (q : ℕ → ℝ)
    (hS : ∀ᶠ n in atTop, IsSolutionOn (S n) (D n))
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hderiv : ∀ᶠ n in atTop, ∀ s ∈ Ioo a b, q n < (S n).scalar s x →
      0 ≤ deriv (fun u => (S n).scalar u x) s)
    (hconv : MetricCPConvergenceOn {x} 2 (fun n => (S n).metric t) g gRef)
    (hterminal : MetricCPConvergenceOn {x} 2 (fun n => (S n).metric b) r rRef) :
    metricScalarAt g x ≤ max q0 (metricScalarAt r x) := by
  have hleft :=
    (hconv.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at (mem_singleton x)
  have hright :=
    (hterminal.tendstoUniformlyOn_metricScalarAt isCompact_singleton).tendsto_at
      (mem_singleton x)
  exact DifferentialGeometry.Analysis.le_max_endpoint_of_tendsto_at_of_deriv_nonneg_above
    (f := fun n s => (S n).scalar s x)
    (a := a) (b := b) (q0 := q0) (u := metricScalarAt g x) (v := metricScalarAt r x)
    (q := q)
    (by
      filter_upwards [hS, hslab] with n hn hslabn
      intro s hs
      exact (hn.scalarTime hs hslabn x).continuousWithinAt)
    hq
    (by
      filter_upwards [hS, hslab, hderiv] with n hn hslabn hderivn
      intro s hs hhigh
      exact ⟨(hn.scalarTime hs (Ioo_subset_Icc_self.trans hslabn) x).differentiableAt
        (Ioo_mem_nhds hs.1 hs.2), hderivn s hs hhigh⟩)
    ht
    (by simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hleft)
    (by simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.scalar] using hright)

end DifferentialGeometry.RicciFlow
