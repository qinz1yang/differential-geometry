module

public import DifferentialGeometry.Analysis.Integration.Measure.EuclideanPlane
public import DifferentialGeometry.Geometry.Metric.Approximation.PlaneReferenceRadius

public section

set_option autoImplicit false

noncomputable section

open Set Metric
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation

open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

theorem edgeReference_image_clauses {X : Type*} [MetricSpace X] {x : X} {β γ : ℝ}
    (hβ : 0 < β) (hβγ : β < γ / 1000) (hγ : 0 < γ) (hγ1 : γ < 1 / 100)
    (F : KleinerLottApprox x (0 : EuclideanSpace ℝ (Fin 2)) β)
    (χ : X → EuclideanSpace ℝ (Fin 2)) (hχ0 : χ x = 0)
    (hclose : ∀ y ∈ ball x 100, ‖χ y - F.toFun y‖ < γ)
    (hLip : ∀ y ∈ ball x 100, ∀ z ∈ ball x 100,
      ‖χ y - χ z‖ ≤ (1 + γ / 4) * dist y z) :
    (∀ y ∈ ball x 100, infDist (χ y) (ball (0 : EuclideanSpace ℝ (Fin 2)) 100) < 25 * γ) ∧
      ∀ v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100,
        ∃ y ∈ ball x 100, ‖χ y - v‖ < 25 * γ
    := by
  have hβ1 : β < 1 / 1000 := by linarith
  have hbudget : (200 : ℝ) < β⁻¹ - β := by
    have hi : (1000 : ℝ) < β⁻¹ := (lt_inv_comm₀ (by norm_num) hβ).mpr (by linarith)
    linarith
  have hx : x ∈ ball x 100 := mem_ball_self (by norm_num)
  refine ⟨?_, ?_⟩
  · intro y hy
    let v := (1 + γ / 4)⁻¹ • χ y
    have hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 100 := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (by linarith : 0 < 1 + γ / 4))]
      have hh := hLip y hy x hx
      rw [hχ0, sub_zero] at hh
      rw [← div_eq_inv_mul]
      apply (div_lt_iff₀ (by linarith : 0 < 1 + γ / 4)).mpr
      nlinarith [Metric.mem_ball.mp hy]
    have he : ‖χ y - v‖ < 25 * γ := by
      have hid : χ y - v = (γ / 4) • v := by
        calc
          χ y - v = (1 - (1 + γ / 4)⁻¹) • χ y := by dsimp [v]; module
          _ = (γ / 4) • v := by
            dsimp [v]
            rw [smul_smul]
            congr 1
            field_simp
            ring
      rw [hid, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < γ / 4)]
      have hn : ‖v‖ < 100 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
      nlinarith
    exact (infDist_le_dist_of_mem hv).trans_lt (by simpa only [dist_eq_norm] using he)
  · intro v hv
    have hvnorm : ‖v‖ < 100 := by simpa only [Metric.mem_ball, dist_zero_right] using hv
    let w := (1 - γ / 8) • v
    have hw0 : 0 < 1 - γ / 8 := by linarith
    have hwnorm : ‖w‖ < 100 * (1 - γ / 8) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw0]
      nlinarith
    obtain ⟨y, hy, he⟩ := F.coverage_witness w (by
      rw [dist_zero_right]
      linarith)
    have hyr := (abs_le.mp (F.radial_error y hy)).1
    rw [dist_zero_right] at hyr
    have hnorm := norm_le_norm_sub_add (F.toFun y) w
    have hdist : ‖F.toFun y - w‖ < 2 * β := by
      rw [norm_sub_rev]
      simpa only [dist_eq_norm] using he
    have hy100 : y ∈ ball x 100 := by
      change dist y x < 100
      nlinarith
    refine ⟨y, hy100, ?_⟩
    have hshift : ‖w - v‖ < 25 * γ / 2 := by
      have hid : w - v = -(γ / 8) • v := by dsimp [w]; module
      rw [hid, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity : 0 < γ / 8)]
      nlinarith
    have htri := dist_triangle (χ y) (F.toFun y) v
    simp only [dist_eq_norm] at htri
    have htri' := dist_triangle (F.toFun y) w v
    simp only [dist_eq_norm] at htri'
    linarith [hclose y hy100]

end DifferentialGeometry.Geometry.Metric.Approximation
