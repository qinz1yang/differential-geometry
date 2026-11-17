module

public import DifferentialGeometry.Geometry.Metric.Klein.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] Klein.kleinMetricSpace

def kleinGlide (P : Klein.KleinPeriods) : Klein.KleinGroup P := ⟨0, 0, 1⟩

theorem kleinGlide_smul (P : Klein.KleinPeriods) (x y t : ℝ) :
    kleinGlide P • (WithLp.toLp 2 ![x, y, t] : E3) =
      (WithLp.toLp 2 ![x, -y, t + P.L / 2] : E3) := by
  have hs : (Klein.kSign 1 : ℝ) = -1 := by simp [Klein.kSign]
  ext i
  fin_cases i <;> simp [Klein.kleinSmul_def, Klein.kleinLin_apply, Klein.kleinVec, kleinGlide, hs]

theorem kleinPi_glide (P : Klein.KleinPeriods) (x y t : ℝ) :
    Klein.kleinPi P (WithLp.toLp 2 ![x, y, t]) =
      Klein.kleinPi P (WithLp.toLp 2 ![x, -y, t + P.L / 2]) :=
  Klein.pi_eq_iff.mpr ⟨kleinGlide P, (kleinGlide_smul P x y t).symm⟩

theorem kleinGlide_lifts_ne (P : Klein.KleinPeriods) (x y t : ℝ) :
    (WithLp.toLp 2 ![x, y, t] : E3) ≠ WithLp.toLp 2 ![x, -y, t + P.L / 2] := by
  intro h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  linarith [half_pos P.L_pos]

theorem dist_kleinPi_le (P : Klein.KleinPeriods) (x y : E3) :
    dist (Klein.kleinPi P x) (Klein.kleinPi P y) ≤ ‖x - y‖ := by
  have h := Klein.edist_kleinPi_le P x y
  rw [Klein.kleinMetricSpace_riemannianEDist_eq_dist P] at h
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

theorem dist_kleinPi_le_smul (P : Klein.KleinPeriods) (x y : E3) (g : Klein.KleinGroup P) :
    dist (Klein.kleinPi P x) (Klein.kleinPi P y) ≤ ‖x - g • y‖ := by
  have hy : Klein.kleinPi P y = Klein.kleinPi P (g • y) := Klein.pi_eq_iff.mpr ⟨g, rfl⟩
  rw [hy]
  exact dist_kleinPi_le P x (g • y)

theorem le_dist_kleinPi (P : Klein.KleinPeriods) (x y : E3) (r : ℝ)
    (h : ∀ g : Klein.KleinGroup P, r ≤ ‖x - g • y‖) :
    r ≤ dist (Klein.kleinPi P x) (Klein.kleinPi P y) := by
  have h' := Klein.le_edist_kleinPi P x y r h
  rw [Klein.kleinMetricSpace_riemannianEDist_eq_dist P] at h'
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h'

def kleinUnit : Klein.KleinPeriods := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

end DifferentialGeometry.Geometry.Collapse
