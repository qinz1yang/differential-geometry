module

public import DifferentialGeometry.Geometry.Curvature.Bounds.RicciQuadraticForm
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.Sections.Connection

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [BoundarylessManifold I M] [T2Space M]

theorem abs_ricci_le_of_normSq_rm_le
    (g : SmoothRiemannianMetric I M) (x : M)
    (Rm04sec : Tensor04Section (I := I) (M := M))
    (hreal : rm04RealizesConnection (I := I) g (metricCov (I := I) (M := M) g) Rm04sec)
    {C : ℝ} (hnorm : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4 (Rm04sec x) ≤ C)
    (v : TangentSpace I x) :
    |ricciTensor (I := I) g x v v|
      ≤ ((Module.finrank ℝ (TangentSpace I x) : ℝ) ^ 2 * Real.sqrt C) * g.inner x v v := by
  classical
  have hB : rm04RealizesConnection (I := I) g (metricCov (I := I) (M := M) g)
      (metricRm04 (I := I) (M := M) g) := by
    simpa [metricRm04, metricCov] using
      rm04Section_realizes (I := I) (M := M) g
        (metricCov (I := I) (M := M) g) (metricCov_smooth (I := I) (M := M) g)
  have hRm : Rm04sec x = metricRm04At (I := I) (M := M) g x := by
    rw [← metricRm04_apply]
    exact eq_of_realizes (I := I) g (metricCov (I := I) (M := M) g) hreal hB x
  have hnorm' : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
      (metricRm04At (I := I) (M := M) g x) ≤ C := by
    simpa only [hRm] using hnorm
  have hbase := abs_ricciTensor_apply_le_finrank_mul_norm
    (I := I) (M := M) (g := g) x v
  have hsqrt : Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
      (metricRm04At (I := I) (M := M) g x)) ≤ Real.sqrt C :=
    Real.sqrt_le_sqrt hnorm'
  have hcoef : (Module.finrank ℝ E : ℝ) *
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
        (metricRm04At (I := I) (M := M) g x)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C := by
    by_cases hn0 : Module.finrank ℝ E = 0
    · simp [hn0]
    · have hn1 : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn0)
      have hn2 : (Module.finrank ℝ E : ℝ) ≤ (Module.finrank ℝ E : ℝ) ^ 2 := by
        nlinarith [hn1, sq_nonneg ((Module.finrank ℝ E : ℝ) - 1)]
      calc
        (Module.finrank ℝ E : ℝ) *
            Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g x 4
              (metricRm04At (I := I) (M := M) g x))
            ≤ (Module.finrank ℝ E : ℝ) * Real.sqrt C :=
          mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg _)
        _ ≤ (Module.finrank ℝ E : ℝ) ^ 2 * Real.sqrt C :=
          mul_le_mul_of_nonneg_right hn2 (Real.sqrt_nonneg _)
  rw [show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from rfl]
  exact hbase.trans (mul_le_mul_of_nonneg_right hcoef
    (DifferentialGeometry.metric_inner_self_nonneg g x v))

end DifferentialGeometry.Geometry.Curvature

end
