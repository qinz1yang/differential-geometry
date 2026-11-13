module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.Rank.PlanarFourPoints

@[expose] public section

set_option autoImplicit false

namespace DifferentialGeometry.MetricGeometry

theorem ratio_lt_sqrt_two : (144 : ℝ) / 106 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem ratio_five_le {e : ℝ} (he : e ≤ 19 / 25) :
    (5 + e) / (5 - e) ≤ 144 / 106 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem dist_pair (x y c d : ℝ) :
    dist (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] =
      Real.sqrt ((x - c) ^ 2 + (y - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem plane_no_fourth_point (D : EuclideanSpace ℝ (Fin 2))
    (hA : 106 / 25 ≤ dist D !₂[0, 0] ∧ dist D !₂[0, 0] ≤ 144 / 25)
    (hB : 106 / 25 ≤ dist D !₂[5, 0] ∧ dist D !₂[5, 0] ≤ 144 / 25)
    (hC : 106 / 25 ≤ dist D !₂[5 / 2, 5 * Real.sqrt 3 / 2] ∧
      dist D !₂[5 / 2, 5 * Real.sqrt 3 / 2] ≤ 144 / 25) : False := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have dAB : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5, 0] = 5 := by
    rw [dist_pair, show ((0 : ℝ) - 5) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have dAC : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 5 * Real.sqrt 3 / 2] = 5 := by
    rw [dist_pair, show ((0 : ℝ) - 5 / 2) ^ 2 + (0 - 5 * Real.sqrt 3 / 2) ^ 2 = 5 ^ 2 by
      nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have dBC : dist (!₂[5, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 5 * Real.sqrt 3 / 2] = 5 := by
    rw [dist_pair, show ((5 : ℝ) - 5 / 2) ^ 2 + (0 - 5 * Real.sqrt 3 / 2) ^ 2 = 5 ^ 2 by
      nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have mk : ∀ x y : EuclideanSpace ℝ (Fin 2), 106 / 25 ≤ dist x y ∧ dist x y ≤ 144 / 25 →
      5 - 19 / 25 ≤ dist x y ∧ dist x y ≤ 5 + 19 / 25 := fun x y h => by
    constructor <;> linarith [h.1, h.2]
  have mk5 : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = 5 →
      5 - 19 / 25 ≤ dist x y ∧ dist x y ≤ 5 + 19 / 25 := fun x y h => by
    rw [h]; norm_num
  refine DifferentialGeometry.MetricGeometry.not_four_points_plane_five (e := 19 / 25) le_rfl
    ![!₂[0, 0], !₂[5, 0], !₂[5 / 2, 5 * Real.sqrt 3 / 2], D] (fun i j hij => ?_)
  fin_cases i <;> fin_cases j <;>
    first
      | exact absurd rfl hij
      | exact mk5 _ _ dAB
      | exact mk5 _ _ (by rw [dist_comm]; exact dAB)
      | exact mk5 _ _ dAC
      | exact mk5 _ _ (by rw [dist_comm]; exact dAC)
      | exact mk5 _ _ dBC
      | exact mk5 _ _ (by rw [dist_comm]; exact dBC)
      | exact mk _ _ hA
      | exact mk _ _ (by rw [dist_comm]; exact hA)
      | exact mk _ _ hB
      | exact mk _ _ (by rw [dist_comm]; exact hB)
      | exact mk _ _ hC
      | exact mk _ _ (by rw [dist_comm]; exact hC)

end DifferentialGeometry.MetricGeometry
