module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.OfMetricDerivNorm
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.Comparison

public section

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Comparison

open DifferentialGeometry.Geometry.Metric.Convergence

theorem eventually_mapMetricApproximationOn_of_tendsto_metricDerivNorm
    {α : Type*} {l : Filter α}
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    {g : α → SmoothRiemannianMetric I M} {ginf : SmoothRiemannianMetric I M}
    {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ j ≤ k, TendstoUniformly
      (fun a x => metricDerivNorm j (g a) ginf ginf x) (fun _ => 0) l) :
    ∀ᶠ a in l, Nonempty (Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.MapMetricApproximationOn (I := I) univ (min δ (1 / 2)) k
      (id : M → M) (g a) ginf) := by
  let ε := min δ (1 / 2)
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨η, hη0, hη1, hηdim, hηbud⟩ :=
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.exists_metric_reference_change_delta (E := E) k hε0
  have hconv : ∀ᶠ a in l, ∀ j : Fin (k + 1), ∀ x,
      metricDerivNorm j (g a) ginf ginf x < η := by
    refine eventually_all.mpr fun j => ?_
    have hj := (Metric.tendstoUniformly_iff.mp
      (h j (Nat.lt_succ_iff.mp j.isLt))) η hη0
    filter_upwards [hj] with a ha x
    have hnn : 0 ≤ metricDerivNorm j (g a) ginf ginf x := by
      rw [metricDerivNorm]
      positivity
    have hx := ha x
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hnn] at hx
    exact hx
  filter_upwards [hconv] with a ha
  have hderiv : ∀ j, j ≤ k → ∀ x ∈ (univ : Set M),
      metricDerivNorm j ginf (g a) (g a) x ≤ ε := by
    intro j hj x _
    exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Norm.metric_deriv_norm_reference_change_le (I := I) isOpen_univ ginf (g a) ginf k
      hη0.le hη1.le hηdim hηbud
      (fun y _ q _ => by rw [DerivativeNorm.metricDerivNorm_self]; exact hη0.le)
      (fun y _ q hq => (ha ⟨q, Nat.lt_succ_iff.mpr hq⟩ y).le)
      x (mem_univ x) j hj
  exact ⟨Compactness.CheegerGromov.ApproximateIsometry.MetricApproximation.MapMetricApproximationOn.ofMetricDerivNorm (I := I) ginf (g a) ginf hε0 hε1
    contMDiffOn_id
    (fun x _ v => by
      rw [DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.metricTensorField_apply]
      have hid : ((id : M → M)) = id := rfl
      rw [hid, mfderiv_id]
      rfl)
    hderiv⟩

end DifferentialGeometry.Geometry.Comparison
