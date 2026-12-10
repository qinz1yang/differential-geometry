/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Geometry.Curvature.Product
public import DifferentialGeometry.Geometry.Hyperbolic.Cusp.Defs
public import DifferentialGeometry.Geometry.Metric.AddCircle
public import DifferentialGeometry.Topology.Manifold.AddCircle.Circle
public import DifferentialGeometry.Geometry.Metric.WarpedProduct.Exponential

@[expose] public section

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Topology.ThreeManifold
open Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Hyperbolic

def HyperbolicCusp.ofFlatMetric (q : SmoothRiemannianMetric torusModel Topology.Torus)
    (hq : ∀ (p : Topology.Torus) (v w : TangentSpace torusModel p),
      metricRm04StandardAt q p v w w v = 0) : HyperbolicCusp where
  torusMetric := q
  torus_flat := hq
  metric := q.exponentialWarpedEnd (1 / 2)
  metric_formula p v w := by
    rw [SmoothRiemannianMetric.exponentialWarpedEnd_inner]
    norm_num

@[simp] theorem HyperbolicCusp.ofFlatMetric_torusMetric
    (q : SmoothRiemannianMetric torusModel Topology.Torus)
    (hq : ∀ (p : Topology.Torus) (v w : TangentSpace torusModel p),
      metricRm04StandardAt q p v w w v = 0) :
    (HyperbolicCusp.ofFlatMetric q hq).torusMetric = q := rfl

theorem HyperbolicCusp.metric_eq_exponentialWarpedEnd (H : HyperbolicCusp) :
    H.metric = H.torusMetric.exponentialWarpedEnd (1 / 2) := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  rw [H.metric_formula, SmoothRiemannianMetric.exponentialWarpedEnd_inner]
  norm_num

theorem circle_product_flat
    (g h : SmoothRiemannianMetric (𝓡 1) Circle) (p : Topology.Torus)
    (v w : TangentSpace torusModel p) :
    metricRm04StandardAt (g.prod h) p v w w v = 0 := by
  change metricRm04At (g.prod h) p (vec4 v w w v) = 0
  rw [metricRm04At_productMetric_apply,
    metricRm04At_eq_zero_of_finrank_le_one g (by simp),
    metricRm04At_eq_zero_of_finrank_le_one h (by simp)]
  change (0 : ℝ) + 0 = 0
  simp

def HyperbolicCusp.ofCircleMetrics
    (g h : SmoothRiemannianMetric (𝓡 1) Circle) : HyperbolicCusp :=
  HyperbolicCusp.ofFlatMetric (g.prod h) (circle_product_flat g h)

@[simp] theorem HyperbolicCusp.ofCircleMetrics_torusMetric
    (g h : SmoothRiemannianMetric (𝓡 1) Circle) :
    (HyperbolicCusp.ofCircleMetrics g h).torusMetric = g.prod h := rfl

def standardCusp : HyperbolicCusp :=
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := Complex.finrank_real_complex_fact
  HyperbolicCusp.ofCircleMetrics
    (DifferentialGeometry.Geometry.roundMetric (E := ℂ) (n := 1))
    (DifferentialGeometry.Geometry.roundMetric (E := ℂ) (n := 1))

def standardCuspCircleMetric : SmoothRiemannianMetric (𝓡 1) Circle :=
  DifferentialGeometry.Geometry.Metric.Pullback.Cross.Diffeomorph.pullbackMetricCross AddCircle.flatMetric AddCircle.diffeomorphCircle.symm

def standardCuspTorusMetric : SmoothRiemannianMetric torusModel Topology.Torus :=
  standardCuspCircleMetric.prod standardCuspCircleMetric

theorem standardCuspTorusMetric_flat (p : Topology.Torus) (v w : TangentSpace torusModel p) :
    metricRm04StandardAt standardCuspTorusMetric p v w w v = 0 :=
  circle_product_flat standardCuspCircleMetric standardCuspCircleMetric p v w

def standardHyperbolicCusp : HyperbolicCusp :=
  HyperbolicCusp.ofCircleMetrics standardCuspCircleMetric standardCuspCircleMetric

theorem standardHyperbolicCusp_inner (p : CuspHalfSpace)
    (v w : TangentSpace halfCollarModel p) :
    standardHyperbolicCusp.metric.inner p v w = v.2 0 * w.2 0 +
      Real.exp (-p.2.val 0) * standardCuspTorusMetric.inner p.1 v.1 w.1 :=
  standardHyperbolicCusp.metric_formula p v w

theorem HyperbolicCusp.abs_exp_mul_torusMetric_inner_le (H : HyperbolicCusp) (p : CuspHalfSpace)
    (a b : TangentSpace halfCollarModel p) :
    |Real.exp (-(p.2.val 0)) * H.torusMetric.inner p.1 a.1 b.1| ≤
      Real.sqrt (H.metric.inner p a a) * Real.sqrt (H.metric.inner p b b) := by
  set c : ℝ := Real.exp (-(p.2.val 0)) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hA := metric_inner_self_nonneg H.torusMetric p.1 a.1
  have hB := metric_inner_self_nonneg H.torusMetric p.1 b.1
  have hcs := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic H.torusMetric p.1
    a.1 b.1
  have ha : c * H.torusMetric.inner p.1 a.1 a.1 ≤ H.metric.inner p a a := by
    rw [H.metric_formula]
    nlinarith [mul_self_nonneg (a.2 0)]
  have hb : c * H.torusMetric.inner p.1 b.1 b.1 ≤ H.metric.inner p b b := by
    rw [H.metric_formula]
    nlinarith [mul_self_nonneg (b.2 0)]
  calc
    |c * H.torusMetric.inner p.1 a.1 b.1|
        = c * |H.torusMetric.inner p.1 a.1 b.1| := by rw [abs_mul, abs_of_pos hc0]
    _ ≤ c * (Real.sqrt (H.torusMetric.inner p.1 a.1 a.1) *
          Real.sqrt (H.torusMetric.inner p.1 b.1 b.1)) :=
        mul_le_mul_of_nonneg_left hcs hc0.le
    _ = Real.sqrt (c * H.torusMetric.inner p.1 a.1 a.1) *
          Real.sqrt (c * H.torusMetric.inner p.1 b.1 b.1) := by
        rw [Real.sqrt_mul hc0.le, Real.sqrt_mul hc0.le]
        have hcc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0.le
        calc
          c * (Real.sqrt (H.torusMetric.inner p.1 a.1 a.1) *
              Real.sqrt (H.torusMetric.inner p.1 b.1 b.1))
              = (Real.sqrt c * Real.sqrt c) * (Real.sqrt (H.torusMetric.inner p.1 a.1 a.1) *
                Real.sqrt (H.torusMetric.inner p.1 b.1 b.1)) := by rw [hcc]
          _ = _ := by ring
    _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)

end DifferentialGeometry.Geometry.Hyperbolic
