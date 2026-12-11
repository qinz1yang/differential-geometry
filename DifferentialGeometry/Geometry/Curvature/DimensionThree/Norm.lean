module

public import Mathlib.Basic.Real.Basic
public import DifferentialGeometry.Geometry.Curvature.Bounds.ScalarNorm
public import DifferentialGeometry.Topology.ThreeManifold.CapCore

@[expose] public section



set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {M : Type*}

def traceFreeRicciNormSqAtOf (scalar ricciNormSq : Real) : Real :=
  ricciNormSq - scalar ^ 2 / 3

def traceFreeRicciNormSqOf
    (scalar ricciNormSq : Real -> M -> Real) (t : Real) (x : M) : Real :=
  traceFreeRicciNormSqAtOf (scalar t x) (ricciNormSq t x)

section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped _root_.Manifold ContDiff

universe u

theorem sqrt_scalarAt_mul_le_three_of_rm_le {M : Type u} [TopologicalSpace M]
    [ChartedSpace ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel M)
    (x : M)
    {r : ℝ} (hcurv : r ^ 4 * normSq0S g x 4 (metricRm04At g x) ≤ 1) :
    Real.sqrt (metricScalarAt g x) * r ≤ 3 := by
  rcases lt_or_ge r 0 with hr | hr
  · nlinarith [Real.sqrt_nonneg (metricScalarAt g x)]
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  have hbound := scalar_abs_le_div_sq_of_rm_bound g x (ne_of_gt hrpos) hcurv
  have hdim : (Module.finrank ℝ ThreeSpace : ℝ) = 3 := by simp [ThreeSpace]
  rw [hdim] at hbound
  norm_num at hbound
  rcases le_or_gt (metricScalarAt g x) 0 with hQ | hQ
  · rw [Real.sqrt_eq_zero'.mpr hQ, zero_mul]
    norm_num
  have hQr : (Real.sqrt (metricScalarAt g x) * r) ^ 2 ≤ 3 ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hQ.le]
    have hmul := mul_le_mul_of_nonneg_right
      ((le_abs_self (metricScalarAt g x)).trans hbound) (sq_nonneg r)
    have hdiv : (9 / r ^ 2) * r ^ 2 = 9 := by
      field_simp [ne_of_gt (sq_pos_of_pos hrpos)]
    nlinarith
  exact abs_le_of_sq_le_sq' hQr (by norm_num) |>.2

end

end DifferentialGeometry.Geometry.Curvature.DimensionThree
