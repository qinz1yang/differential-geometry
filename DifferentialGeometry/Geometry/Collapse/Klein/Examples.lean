module

public import DifferentialGeometry.Geometry.Collapse.Klein.Metric

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.Geometry.Collapse

local notation "E3" => EuclideanSpace ℝ (Fin 3)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

attribute [local instance] kleinMetricSpace

def kleinGlide (P : KleinPeriods) : KleinGroup P := ⟨0, 0, 1⟩

theorem kleinGlide_smul (P : KleinPeriods) (x y t : ℝ) :
    kleinGlide P • (WithLp.toLp 2 ![x, y, t] : E3) =
      (WithLp.toLp 2 ![x, -y, t + P.L / 2] : E3) := by
  have hs : (kSign 1 : ℝ) = -1 := by simp [kSign]
  ext i
  fin_cases i <;> simp [kleinSmul_def, kleinLin_apply, kleinVec, kleinGlide, hs]

theorem kleinPi_glide (P : KleinPeriods) (x y t : ℝ) :
    kleinPi P (WithLp.toLp 2 ![x, y, t]) =
      kleinPi P (WithLp.toLp 2 ![x, -y, t + P.L / 2]) :=
  pi_eq_iff.mpr ⟨kleinGlide P, (kleinGlide_smul P x y t).symm⟩

theorem kleinGlide_lifts_ne (P : KleinPeriods) (x y t : ℝ) :
    (WithLp.toLp 2 ![x, y, t] : E3) ≠ WithLp.toLp 2 ![x, -y, t + P.L / 2] := by
  intro h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  linarith [half_pos P.L_pos]

theorem dist_kleinPi_le (P : KleinPeriods) (x y : E3) :
    dist (kleinPi P x) (kleinPi P y) ≤ ‖x - y‖ := by
  have h := edist_kleinPi_le P x y
  rw [kleinMetricSpace_riemannianEDist_eq_dist P] at h
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp h

theorem dist_kleinPi_le_smul (P : KleinPeriods) (x y : E3) (g : KleinGroup P) :
    dist (kleinPi P x) (kleinPi P y) ≤ ‖x - g • y‖ := by
  have hy : kleinPi P y = kleinPi P (g • y) := pi_eq_iff.mpr ⟨g, rfl⟩
  rw [hy]
  exact dist_kleinPi_le P x (g • y)

theorem le_dist_kleinPi (P : KleinPeriods) (x y : E3) (r : ℝ)
    (h : ∀ g : KleinGroup P, r ≤ ‖x - g • y‖) :
    r ≤ dist (kleinPi P x) (kleinPi P y) := by
  have h' := le_edist_kleinPi P x y r h
  rw [kleinMetricSpace_riemannianEDist_eq_dist P] at h'
  exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h'

def kleinUnit : KleinPeriods := ⟨1, 1, 1, one_pos, one_pos, one_pos⟩

end DifferentialGeometry.Geometry.Collapse
