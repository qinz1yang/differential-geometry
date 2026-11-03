module

public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace DifferentialGeometry
namespace Geometry
namespace Connection

theorem norm_le_two_mul_of_metric_quadratic_bound {δ na nb nD : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hna : 0 ≤ na) (hnb : 0 ≤ nb) (hnD : 0 ≤ nD)
    (hquad : (1 - δ) * nD ^ 2 ≤ (3 / 2 : ℝ) * (δ * na * nb * nD)) :
    nD ≤ 2 * δ * na * nb := by
  have hP : 0 ≤ δ * na * nb := by positivity
  by_contra hcon
  have hcon' : 2 * δ * na * nb < nD := lt_of_not_ge hcon
  have h1 : 2 * δ * na * nb * nD ≤ nD * nD :=
    mul_le_mul_of_nonneg_right hcon'.le hnD
  nlinarith

end Connection
end Geometry
end DifferentialGeometry
