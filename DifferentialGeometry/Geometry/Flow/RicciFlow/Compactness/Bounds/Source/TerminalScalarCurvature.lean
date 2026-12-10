module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Limit.Metric.ScalarConvergence
public import DifferentialGeometry.Analysis.Calculus.Derivative.MaximumPrincipleLimit
public import DifferentialGeometry.Geometry.Curvature.Bounds.RiemannTensorOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Topology.LocalHomeomorph.LocalHomeomorphism

public section


set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.RicciFlow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

theorem exists_eventually_scalar_bound_of_terminal_convergence_of_deriv_nonneg_above
    {D : ℕ → Analysis.TimeInterval.RealTimeInterval} (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : ∀ n, IsSolutionOn (S n) (D n)) (R Rref : SmoothRiemannianMetric I M)
    {a b q0 : ℝ} {q : ℕ → ℝ} {K : Set M} (hK : IsCompact K)
    (hslab : ∀ᶠ n in atTop, Icc a b ⊆ (D n).carrier)
    (hterminal : DifferentialGeometry.Geometry.Metric.Convergence.MetricCPConvergenceOn K 2 (fun n => (S n).metric b) R Rref)
    (hq : ∀ᶠ n in atTop, q n ≤ q0)
    (hbound : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ t ∈ Ioo a b,
      q n < (S n).scalar t x →
      0 ≤ derivWithin (fun r => (S n).scalar r x) (Iic t) t) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc a b, ∀ x ∈ K, (S n).scalar t x ≤ B := by
  obtain ⟨A, hA⟩ := (hK.image (metricScalar_smooth R).continuous).bddAbove
  let B := max 1 (max q0 (A + 1))
  refine ⟨B, le_max_left _ _, ?_⟩
  have hconv := hterminal.tendstoUniformlyOn_metricScalarAt hK
  have hclose := Metric.tendstoUniformlyOn_iff.mp hconv 1 zero_lt_one
  filter_upwards [hslab, hq, hbound, hclose] with n hnslab hnq hnbound hnclose
  intro t ht x hx
  have hterminalBound : (S n).scalar b x ≤ A + 1 := by
    have he := hnclose x hx
    rw [Real.dist_eq] at he
    have hA' : metricScalarAt R x ≤ A := hA (mem_image_of_mem _ hx)
    have hd := (abs_lt.mp he).1
    change metricScalarAt R x - (S n).scalar b x > -1 at hd
    linarith
  have hh := DifferentialGeometry.Analysis.le_max_endpoint_of_deriv_nonneg_above
    (q := q n) (fun r hr => ((hS n).scalarTime hr hnslab x).continuousWithinAt) (fun r hr hh => by
      have hd := ((hS n).scalarTime hr (Ioo_subset_Icc_self.trans hnslab) x).differentiableAt
        (Ioo_mem_nhds hr.1 hr.2)
      refine ⟨hd, ?_⟩
      simpa only [hd.derivWithin (uniqueDiffWithinAt_Iic r)] using hnbound x hx r hr hh) ht
  exact hh.trans (max_le (hnq.trans ((le_max_left q0 (A + 1)).trans (le_max_right _ _)))
    (hterminalBound.trans ((le_max_right q0 (A + 1)).trans (le_max_right _ _))))

end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.Source
