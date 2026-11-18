module

public import DifferentialGeometry.Analysis.Calculus.PeriodicDistance
public import DifferentialGeometry.Geometry.Metric.Klein.Distance
public import DifferentialGeometry.Geometry.Metric.Klein.Metric
public import DifferentialGeometry.Topology.Surface.Recognition.SolidTorusSphereFacePartition

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

open DifferentialGeometry.Klein

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] Klein.kleinMetricSpace

theorem kleinUnit_strip_dist :
    1 / 4 ≤ dist (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 0, 0]))
        (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 1 / 4, 0])) ∧
      dist (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 0, 0]))
        (Klein.kleinPi kleinUnit (WithLp.toLp 2 ![0, 1 / 4, 0])) ≤
        Real.sqrt (1 / 16 + 1 / 4) := by
  have hr : round ((1 / 4 : ℝ) / 1) = 0 := by
    rw [round_eq_zero_iff]
    norm_num
  have hY0 : Real.periodicDist 1 0 = 0 := by simp [Real.periodicDist]
  have hY1 : Real.periodicDist 1 (1 / 4) = 1 / 4 := by
    rw [Real.periodicDist, hr]
    norm_num
  have hx : Real.periodicDist 1 (0 - 0) = 0 := by simp [Real.periodicDist]
  have hlo := le_dist_kleinPi_collapsed kleinUnit (WithLp.toLp 2 ![0, 0, 0])
    (WithLp.toLp 2 ![0, 1 / 4, 0])
  have hup := dist_kleinPi_le_collapsed kleinUnit (WithLp.toLp 2 ![0, 0, 0])
    (WithLp.toLp 2 ![0, 1 / 4, 0])
  simp only [kleinUnit, Matrix.cons_val_zero, Matrix.cons_val_one] at hlo hup
  rw [hx, hY0, hY1] at hlo hup
  refine ⟨?_, ?_⟩
  · refine le_trans (le_of_eq ?_) hlo
    rw [show (0 : ℝ) ^ 2 + (0 - 1 / 4) ^ 2 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · refine hup.trans (le_of_eq ?_)
    norm_num

end DifferentialGeometry.Geometry.Collapse
