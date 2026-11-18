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

theorem le_dist_kleinPi_collapsed (P : Klein.KleinPeriods) (u v : E3) :
    Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2) ≤
      dist (Klein.kleinPi P u) (Klein.kleinPi P v) :=
  le_dist_kleinPi P u v _ (Klein.collapsed_le_norm_sub_smul P u v)

theorem dist_kleinPi_le_collapsed (P : Klein.KleinPeriods) (u v : E3) :
    dist (Klein.kleinPi P u) (Klein.kleinPi P v) ≤ Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2 + (P.L / 2) ^ 2) := by
  obtain ⟨g, hg⟩ := Klein.exists_smul_norm_le_collapsed P u v
  exact (dist_kleinPi_le_smul P u v g).trans hg

theorem abs_dist_kleinPi_sub_collapsed_le (P : Klein.KleinPeriods) (u v : E3) :
    |dist (Klein.kleinPi P u) (Klein.kleinPi P v) - Real.sqrt (Real.periodicDist P.a (u 0 - v 0) ^ 2 +
      (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2)| ≤ P.L / 2 := by
  have hlo := le_dist_kleinPi_collapsed P u v
  have hup := dist_kleinPi_le_collapsed P u v
  have hL := half_pos P.L_pos
  set A := Real.periodicDist P.a (u 0 - v 0) ^ 2 + (Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)) ^ 2
  have hA : 0 ≤ A := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsq : Real.sqrt (A + (P.L / 2) ^ 2) ≤ Real.sqrt A + P.L / 2 := by
    rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg A) hL.le)]
    have hsqr : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hprod : (0 : ℝ) ≤ Real.sqrt A * (P.L / 2) := mul_nonneg (Real.sqrt_nonneg A) hL.le
    nlinarith only [hsqr, hprod]
  rw [abs_le]
  constructor <;> linarith

theorem abs_perDist_sub_le_dist (P : Klein.KleinPeriods) (u v : E3) :
    |Real.periodicDist P.b (u 1) - Real.periodicDist P.b (v 1)| ≤ dist (Klein.kleinPi P u) (Klein.kleinPi P v) := by
  refine le_trans ?_ (le_dist_kleinPi_collapsed P u v)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have hp : (0 : ℝ) ≤ Real.periodicDist P.a (u 0 - v 0) ^ 2 := sq_nonneg _
  linarith only [hp]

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
