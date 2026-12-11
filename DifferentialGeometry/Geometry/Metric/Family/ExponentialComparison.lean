module

public import DifferentialGeometry.Geometry.Metric.Family.Comparison
public import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative

public section

set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

theorem exists_exp_mul_inner_le_of_smoothMetricFamily
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval} {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ}
    (hg : DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn (I := I) (M := M) D g)
    (hcd : Icc c d ⊆ D.regular) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ∈ Icc c d, ∀ t ∈ Icc c d, ∀ (x : M) (v : TangentSpace I x),
      (g s).inner x v v ≤ Real.exp (K * |s - t|) * (g t).inner x v v := by
  obtain ⟨C, hC, hbound⟩ := hg.exists_inner_time_deriv_bound isCompact_Icc hcd
  refine ⟨C, hC, ?_⟩
  intro s hs t ht x v
  have hderiv : ∀ r ∈ Icc c d,
      ∃ e : ℝ, HasDerivWithinAt (fun u => (g u).inner x v v) e (Icc c d) r ∧
        |e| ≤ C * (g r).inner x v v := by
    intro r hr
    exact ⟨_, (DifferentialGeometry.Geometry.Metric.Family.MetricFamilySmoothOn.hasDerivAt_inner
      hg (hcd hr) x v v).hasDerivWithinAt, hbound r hr x v⟩
  exact inner_le_exp_mul_inner_of_abs_deriv_le (a := c) (b := d) (K := C) (s := s) (t := t) g x v hderiv hs ht

end DifferentialGeometry.Geometry.Metric
