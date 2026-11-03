module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import DifferentialGeometry.Geometry.Metric.L2Product

@[expose] public section

set_option autoImplicit false

open Set Metric

namespace DifferentialGeometry.MetricGeometry

theorem dist_lt_ten_of_circle_coordinate {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (F : X → WithLp 2 (EuclideanSpace ℝ (Fin 2) × Y)) (η : X → EuclideanSpace ℝ (Fin 2))
    {p q : X} (hp : (F p).fst = 0)
    (hdist : |dist (F q) (F p) - dist q p| < 1 / 10)
    (hres : dist (F q).snd (F p).snd ≤ 1) (hval : ‖η q - (F q).fst‖ < 1 / 10)
    (hq : ‖η q‖ ≤ 8) : dist q p < 10 := by
  have hsq := WithLp.prod_dist_sq_eq_add_sq (F q) (F p)
  rw [hp, dist_zero_right] at hsq
  have hfst : ‖(F q).fst‖ < 8 + 1 / 10 := by
    have h := norm_sub_norm_le (F q).fst (η q)
    rw [norm_sub_rev] at h
    linarith
  have h1 : dist (F q) (F p) ^ 2 < 81 := by
    have hres2 : dist (F q).snd (F p).snd ^ 2 ≤ 1 := by
      nlinarith [dist_nonneg (x := (F q).snd) (y := (F p).snd)]
    have hfst2 : ‖(F q).fst‖ ^ 2 < (8 + 1 / 10) ^ 2 :=
      pow_lt_pow_left₀ hfst (norm_nonneg _) (by norm_num)
    nlinarith
  have h2 : dist (F q) (F p) < 9 := by
    nlinarith [dist_nonneg (x := F q) (y := F p)]
  linarith [(abs_lt.mp hdist).1]

end DifferentialGeometry.MetricGeometry

namespace DifferentialGeometry.Geometry.Metric

theorem dist_lt_ten_of_approx_product {M Y : Type*} [MetricSpace M] [MetricSpace Y]
    {q : M} {a : Y} {β : ℝ} (F : M → WithLp 2 (EuclideanSpace ℝ (Fin 2) × Y))
    (η : M → EuclideanSpace ℝ (Fin 2)) (hβ0 : 0 < β) (hβ : β ≤ 1 / 200)
    (hbase : F q = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 2)), a))
    (hdist : ∀ x ∈ ball q β⁻¹, |dist (F x) (F q) - dist x q| ≤ β)
    (hres : ∀ x ∈ ball q 200, dist (F x).snd a < 1)
    (hval : ∀ x ∈ ball q 200, ‖η x - (F x).fst‖ < 1 / 10) :
    ∀ x ∈ ball q 200, ‖η x‖ ≤ 8 → x ∈ ball q 10 := by
  intro x hx h8
  have h200 : (200 : ℝ) ≤ β⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hβ0]
    linarith
  have hxβ : x ∈ ball q β⁻¹ := _root_.Metric.ball_subset_ball h200 hx
  have hq : q ∈ ball q β⁻¹ := mem_ball_self (inv_pos.mpr hβ0)
  have hdistq := hdist x hxβ
  have hp : (F q).fst = 0 := by
    rw [hbase]
    rfl
  have hsnd : (F q).snd = a := by
    rw [hbase]
    rfl
  refine DifferentialGeometry.MetricGeometry.dist_lt_ten_of_circle_coordinate F η hp ?_ ?_
    (hval x hx) h8
  · exact hdistq.trans_lt (by linarith)
  · rw [hsnd]
    exact (hres x hx).le


end DifferentialGeometry.Geometry.Metric
