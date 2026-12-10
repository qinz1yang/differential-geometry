module

public import DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation.Defs
public import DifferentialGeometry.Geometry.Metric.L2Product

public section

noncomputable section

open Metric Set
open scoped Topology

namespace DifferentialGeometry.Geometry

open DifferentialGeometry.Geometry.Metric.Approximation.KleinerLottApproximation

theorem dist_withLp_le_sqrt {Y : Type*} [MetricSpace Y] {u v : WithLp 2 (ℝ × Y)} {c D : ℝ}
    (hc : |u.fst - v.fst| ≤ c) (hD : dist u.snd v.snd ≤ D) :
    dist u v ≤ Real.sqrt (c ^ 2 + D ^ 2) := by
  have h := WithLp.prod_dist_sq_eq_add_sq u v
  rw [← Real.sqrt_sq (dist_nonneg (x := u) (y := v)), h]
  apply Real.sqrt_le_sqrt
  have h1 : dist u.fst v.fst ^ 2 ≤ c ^ 2 := by
    rw [Real.dist_eq]
    exact pow_le_pow_left₀ (abs_nonneg _) hc 2
  have h2 : dist u.snd v.snd ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg hD 2
  linarith

theorem dist_le_of_abs_fst_le {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y]
    {p : X} {y₀ : Y} {β D c : ℝ}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β) (hD : ∀ y : Y, dist y y₀ ≤ D)
    {x : X} (hx : x ∈ ball p β⁻¹) (hc : |(α.toFun x).fst| ≤ c) :
    dist x p ≤ Real.sqrt (c ^ 2 + D ^ 2) + β := by
  have hrad := α.radial_error x hx
  have hq : dist (α.toFun x) (WithLp.toLp 2 ((0 : ℝ), y₀)) ≤ Real.sqrt (c ^ 2 + D ^ 2) := by
    apply dist_withLp_le_sqrt
    · simpa using hc
    · simpa using hD (α.toFun x).snd
  have := (abs_le.mp hrad).1
  linarith

theorem dist_le_of_abs_coord_le {X : Type*} [MetricSpace X] {Y : Type*} [MetricSpace Y]
    {p : X} {y₀ : Y} {β D c e L : ℝ}
    (α : KleinerLottApprox p (WithLp.toLp 2 ((0 : ℝ), y₀)) β) (hD : ∀ y : Y, dist y y₀ ≤ D)
    {η : X → ℝ} (hval : ∀ x ∈ ball p L, |η x - (α.toFun x).fst| < e) (hLβ : L ≤ β⁻¹)
    {x : X} (hx : x ∈ ball p L) (hc : |η x| ≤ c) :
    dist x p ≤ Real.sqrt ((c + e) ^ 2 + D ^ 2) + β := by
  refine dist_le_of_abs_fst_le α hD (_root_.Metric.ball_subset_ball hLβ hx) ?_
  have h1 := hval x hx
  have h2 := abs_sub_abs_le_abs_sub (α.toFun x).fst (η x)
  rw [abs_sub_comm] at h2
  linarith

end DifferentialGeometry.Geometry
