module

public import DifferentialGeometry.Geometry.Metric.Rank.PlanarObstruction

public section

set_option autoImplicit false

namespace DifferentialGeometry.Geometry.Metric.Rank

theorem inner_pos_of_dist_bounds {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {a b : ℝ} (hab : b ^ 2 < 2 * a ^ 2) {x y z : V} (hxy : a ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ b)
    (hxz : a ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ b) (hyz : a ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ b)
    (ha : 0 < a) : 0 < inner ℝ (y - x) (z - x) := by
  have h := norm_sub_sq_real (y - x) (z - x)
  rw [sub_sub_sub_cancel_right] at h
  have h1 : a ^ 2 ≤ ‖y - x‖ ^ 2 := pow_le_pow_left₀ ha.le hxy.1 2
  have h2 : a ^ 2 ≤ ‖z - x‖ ^ 2 := pow_le_pow_left₀ ha.le hxz.1 2
  have h3 : ‖y - z‖ ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hyz.2 2
  nlinarith

theorem not_four_points_plane_ratio {a b : ℝ} (ha : 0 < a) (hab : b ^ 2 < 2 * a ^ 2)
    (z : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hz : ∀ i j, i ≠ j → a ≤ dist (z i) (z j) ∧ dist (z i) (z j) ≤ b) : False := by
  refine DifferentialGeometry.Geometry.Metric.Rank.not_acute_four_points_plane z (fun i j k hij hik hjk => ?_)
  have h1 := hz j i hij.symm
  have h2 := hz k i hik.symm
  have h3 := hz j k hjk
  rw [dist_eq_norm] at h1 h2 h3
  exact DifferentialGeometry.Geometry.Metric.Rank.inner_pos_of_dist_bounds hab h1 h2 h3 ha

theorem not_four_points_plane_five {e : ℝ} (he : e ≤ 19 / 25)
    (z : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hz : ∀ i j, i ≠ j → 5 - e ≤ dist (z i) (z j) ∧ dist (z i) (z j) ≤ 5 + e) : False := by
  have h01 := hz 0 1 (by decide)
  have he0 : 0 ≤ e := by linarith [h01.1, h01.2]
  refine DifferentialGeometry.Geometry.Metric.Rank.not_four_points_plane_ratio (a := 5 - e) (b := 5 + e) (by linarith) ?_ z hz
  nlinarith

theorem ratio_lt_sqrt_two : (144 : ℝ) / 106 < Real.sqrt 2 := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

theorem ratio_five_le {e : ℝ} (he : e ≤ 19 / 25) :
    (5 + e) / (5 - e) ≤ 144 / 106 := by
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem plane_no_fourth_point (D : EuclideanSpace ℝ (Fin 2))
    (hA : 106 / 25 ≤ dist D !₂[0, 0] ∧ dist D !₂[0, 0] ≤ 144 / 25)
    (hB : 106 / 25 ≤ dist D !₂[5, 0] ∧ dist D !₂[5, 0] ≤ 144 / 25)
    (hC : 106 / 25 ≤ dist D !₂[5 / 2, 5 * Real.sqrt 3 / 2] ∧
      dist D !₂[5 / 2, 5 * Real.sqrt 3 / 2] ≤ 144 / 25) : False := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have dAB : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5, 0] = 5 := by
    rw [show dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5, 0] =
        Real.sqrt (((0 : ℝ) - 5) ^ 2 + (0 - 0) ^ 2) from by
      rw [EuclideanSpace.dist_eq]
      simp [Fin.sum_univ_two, Real.dist_eq, sq_abs],
      show ((0 : ℝ) - 5) ^ 2 + (0 - 0) ^ 2 = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have dAC : dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 5 * Real.sqrt 3 / 2] = 5 := by
    rw [show dist (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 5 * Real.sqrt 3 / 2] =
        Real.sqrt (((0 : ℝ) - 5 / 2) ^ 2 + (0 - 5 * Real.sqrt 3 / 2) ^ 2) from by
      rw [EuclideanSpace.dist_eq]
      simp [Fin.sum_univ_two, Real.dist_eq, sq_abs],
      show ((0 : ℝ) - 5 / 2) ^ 2 + (0 - 5 * Real.sqrt 3 / 2) ^ 2 = 5 ^ 2 by
        nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have dBC : dist (!₂[5, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 5 * Real.sqrt 3 / 2] = 5 := by
    rw [show dist (!₂[5, 0] : EuclideanSpace ℝ (Fin 2)) !₂[5 / 2, 5 * Real.sqrt 3 / 2] =
        Real.sqrt (((5 : ℝ) - 5 / 2) ^ 2 + (0 - 5 * Real.sqrt 3 / 2) ^ 2) from by
      rw [EuclideanSpace.dist_eq]
      simp [Fin.sum_univ_two, Real.dist_eq, sq_abs],
      show ((5 : ℝ) - 5 / 2) ^ 2 + (0 - 5 * Real.sqrt 3 / 2) ^ 2 = 5 ^ 2 by
        nlinarith]
    exact Real.sqrt_sq (by norm_num)
  have mk : ∀ x y : EuclideanSpace ℝ (Fin 2), 106 / 25 ≤ dist x y ∧ dist x y ≤ 144 / 25 →
      5 - 19 / 25 ≤ dist x y ∧ dist x y ≤ 5 + 19 / 25 := fun x y h => by
    constructor <;> linarith [h.1, h.2]
  have mk5 : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = 5 →
      5 - 19 / 25 ≤ dist x y ∧ dist x y ≤ 5 + 19 / 25 := fun x y h => by
    rw [h]; norm_num
  refine not_four_points_plane_five (e := 19 / 25) le_rfl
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

end DifferentialGeometry.Geometry.Metric.Rank
