module

public import DifferentialGeometry.Geometry.Comparison.FourPoint
public import DifferentialGeometry.Geometry.Comparison.Toponogov.ComparisonAngleOrder
public import DifferentialGeometry.Geometry.Metric.EuclideanCone
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option autoImplicit false

open Set Metric
open scoped NNReal

namespace DifferentialGeometry.Geometry.Comparison.Toponogov

open Metric.EuclideanCone

variable {Y : Type*} [MetricSpace Y]

theorem comparisonAngle_tip_mk {r s : ℝ≥0} (hr : 0 < (r : ℝ)) (hs : 0 < (s : ℝ))
    (a b : Y) :
    comparisonAngle (dist tip (mk r a)) (dist tip (mk s b))
      (dist (mk r a) (mk s b)) = min Real.pi (dist a b) := by
  rw [tip_dist, radius_mk, tip_dist, radius_mk, dist_mk, comparisonAngle, comparisonCosine]
  have hd := coneDistance_sq (x := ((r : ℝ), a)) (y := ((s : ℝ), b)) hr.le hs.le
  dsimp only [Prod.fst, Prod.snd] at hd
  rw [hd]
  have he : ((r : ℝ) ^ 2 + (s : ℝ) ^ 2 -
      ((r : ℝ) ^ 2 + (s : ℝ) ^ 2 - 2 * r * s * Real.cos (min Real.pi (dist a b)))) /
      (2 * r * s) = Real.cos (min Real.pi (dist a b)) := by
    field_simp
    ring
  rw [he]
  exact Real.arccos_cos (le_min Real.pi_pos.le dist_nonneg) (min_le_left _ _)

theorem dist_add_eq_pi_of_cone_comparison
    (hdiam : ∀ a b : Y, dist a b ≤ Real.pi)
    (hcomp : fourPointComparison 0 (univ : Set (EuclideanCone Y)))
    {a b : Y} (hab : dist a b = Real.pi) (c : Y) :
    dist a c + dist c b = Real.pi := by
  have hn (u : Y) : mk (1 : ℝ≥0) u ≠ tip := by simp
  have h := hcomp tip (mem_univ _) (mk 1 a) (mem_univ _)
    (mk 1 b) (mem_univ _) (mk 1 c) (mem_univ _) (hn a) (hn b) (hn c)
  simp only [comparisonAngleNegCurvature_zero] at h
  rw [comparisonAngle_tip_mk (by norm_num) (by norm_num),
    comparisonAngle_tip_mk (by norm_num) (by norm_num),
    comparisonAngle_tip_mk (by norm_num) (by norm_num),
    min_eq_right (hdiam a b), min_eq_right (hdiam b c), min_eq_right (hdiam c a), hab,
    dist_comm b c, dist_comm c a] at h
  have ht := dist_triangle a c b
  rw [hab] at ht
  linarith

theorem comparisonAngle_self_le_of_dist_le {s gamma D : ℝ} (hs : 0 < s) (hgamma : 0 < gamma)
    (hgamma1 : gamma ≤ 1) (hD0 : 0 ≤ D) (hD : D ≤ gamma / Real.pi * s) :
    comparisonAngle s s D ≤ gamma := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hquarter : 0 ≤ gamma / 4 := by positivity
  have hquarterpi : gamma / 4 ≤ Real.pi / 2 := by
    have := Real.pi_gt_three
    linarith
  have hsin := Real.mul_le_sin hquarter hquarterpi
  have hkey : gamma / Real.pi * s ≤ 2 * s * Real.sin (gamma / 4) := by
    have h2 : 2 * s * (2 / Real.pi * (gamma / 4)) ≤ 2 * s * Real.sin (gamma / 4) :=
      mul_le_mul_of_nonneg_left hsin (by positivity)
    have h3 : 2 * s * (2 / Real.pi * (gamma / 4)) = gamma / Real.pi * s := by
      field_simp
      ring
    rwa [h3] at h2
  have hD' : D ≤ 2 * s * Real.sin (gamma / 4) := hD.trans hkey
  have hsq : D ^ 2 ≤ 4 * s ^ 2 * Real.sin (gamma / 4) ^ 2 := by
    nlinarith [hD', hD0]
  have hcosid : Real.cos (gamma / 2) = 1 - 2 * Real.sin (gamma / 4) ^ 2 := by
    rw [show gamma / 2 = 2 * (gamma / 4) by ring, Real.cos_two_mul_eq_one_sub]
  have htheta0 : 0 ≤ gamma / 2 := by positivity
  have hthetapi : gamma / 2 ≤ Real.pi := by linarith
  have hhalf : comparisonAngle s s D ≤ gamma / 2 :=
    DifferentialGeometry.Toponogov.comparisonAngle_le_of_sq_le_cos (θ := gamma / 2) hs hs htheta0 hthetapi (by
      rw [hcosid]
      nlinarith)
  linarith

end DifferentialGeometry.Geometry.Comparison.Toponogov
