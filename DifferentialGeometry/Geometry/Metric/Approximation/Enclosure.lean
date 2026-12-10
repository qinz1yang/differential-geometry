module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

public section

set_option autoImplicit false

noncomputable section

open Metric
open scoped Topology

namespace DifferentialGeometry.Geometry.Metric.Approximation

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

theorem dist_lt_of_kleinerLottApprox_enclosure {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {p : X} {a : Y} {β R S e : ℝ}
    (F : KleinerLottApproximation.KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ²), a)) β) (hβ : β ≤ 1 / 200)
    (hR : R ≤ β⁻¹) (hres : ∀ x ∈ ball p R, dist (F.toFun x).snd a < S)
    {η : X → ℝ²} (hclose : ∀ x ∈ ball p R, ‖η x - (F.toFun x).fst‖ < e) :
    (∀ x ∈ ball p R, ∀ r, ‖η x‖ < r → dist x p < r + e + S + β) ∧
      (∀ x ∈ ball p R, η x = 0 → dist x p < e + S + β) := by
  have hβpos : 0 < β := F.error_pos
  have hβsmall : β ≤ 1 / 200 := hβ
  have hpβ : p ∈ ball p β⁻¹ := mem_ball_self (inv_pos.mpr hβpos)
  have hdist (x : X) (hx : x ∈ ball p R) :
      dist x p ≤ Real.sqrt (‖(F.toFun x).fst‖ ^ 2 +
        dist (F.toFun x).snd a ^ 2) + β := by
    have hxβ : x ∈ ball p β⁻¹ := mem_ball.mpr ((mem_ball.mp hx).trans_le hR)
    have h := F.distortion x hxβ p hpβ
    have hdist_eq : dist (F.toFun x) (WithLp.toLp 2 ((0 : ℝ²), a)) =
        Real.sqrt (dist (F.toFun x).fst (WithLp.toLp 2 ((0 : ℝ²), a)).fst ^ 2 +
          dist (F.toFun x).snd (WithLp.toLp 2 ((0 : ℝ²), a)).snd ^ 2) := by
      rw [WithLp.prod_dist_eq_add (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    rw [F.basepoint, hdist_eq] at h
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, dist_zero_right] at h
    have habs := (abs_le.mp h).1
    linarith
  have key (x : X) (hx : x ∈ ball p R) (r : ℝ) (hr : ‖η x‖ < r) :
      dist x p < r + e + S + β := by
    have hresx := hres x hx
    have hclosex := hclose x hx
    have hS : 0 < S := lt_of_le_of_lt dist_nonneg hresx
    have hfst : ‖(F.toFun x).fst‖ < r + e := by
      have h1 := norm_sub_norm_le (F.toFun x).fst (η x)
      rw [norm_sub_rev] at h1
      linarith
    have hre : 0 < r + e := lt_of_le_of_lt (norm_nonneg _) hfst
    have hc : 0 < r + e + S := by linarith
    have hfst_sq : ‖(F.toFun x).fst‖ ^ 2 < (r + e) ^ 2 := by
      nlinarith [norm_nonneg (F.toFun x).fst]
    have hsnd_sq : dist (F.toFun x).snd a ^ 2 < S ^ 2 := by
      nlinarith [dist_nonneg (x := (F.toFun x).snd) (y := a)]
    have hsq : ‖(F.toFun x).fst‖ ^ 2 + dist (F.toFun x).snd a ^ 2 <
        (r + e + S) ^ 2 := by
      nlinarith [sq_nonneg (r + e), sq_nonneg S, mul_pos hre hS]
    have hsqrt := (Real.sqrt_lt' hc).mpr hsq
    have hprod := hdist x hx
    linarith
  constructor
  · exact key
  · intro x hx hx0
    have hresx := hres x hx
    have hS : 0 < S := lt_of_le_of_lt dist_nonneg hresx
    have hfst : ‖(F.toFun x).fst‖ < e := by
      have h := hclose x hx
      rw [hx0] at h
      simpa using h
    have he : 0 < e := lt_of_le_of_lt (norm_nonneg _) hfst
    have hc : 0 < e + S := by linarith
    have hfst_sq : ‖(F.toFun x).fst‖ ^ 2 < e ^ 2 := by
      nlinarith [norm_nonneg (F.toFun x).fst]
    have hsnd_sq : dist (F.toFun x).snd a ^ 2 < S ^ 2 := by
      nlinarith [dist_nonneg (x := (F.toFun x).snd) (y := a)]
    have hsq : ‖(F.toFun x).fst‖ ^ 2 + dist (F.toFun x).snd a ^ 2 <
        (e + S) ^ 2 := by
      nlinarith [sq_nonneg e, sq_nonneg S, mul_pos he hS]
    have hsqrt := (Real.sqrt_lt' hc).mpr hsq
    have hprod := hdist x hx
    linarith

end DifferentialGeometry.Geometry.Metric.Approximation
