/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bennett Chow, OpenAI
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Sign
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
import DifferentialGeometry.Geometry.Metric.Cylinder
import DifferentialGeometry.Geometry.Metric.Evaluation
import DifferentialGeometry.Geometry.Operator.HessianComposition
import DifferentialGeometry.Geometry.VectorField.Product
import DifferentialGeometry.Geometry.Metric.WarpedProduct.Hessian

set_option autoImplicit false
noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.VectorField
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Operator.ExponentialWarpedProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private theorem contDiff_exp_neg_half :
    ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-t / 2)) := by
  fun_prop

private theorem exp_neg_eq_sq_exp_neg_half (t : ℝ) :
    Real.exp (-t) = Real.exp (-t / 2) ^ 2 := by
  rw [sq, ← Real.exp_add]
  congr 1
  ring

private theorem deriv_exp_neg_half (t : ℝ) :
    deriv (fun s : ℝ => Real.exp (-s / 2)) t = -(1 / 2) * Real.exp (-t / 2) := by
  have h : HasDerivAt (fun s : ℝ => Real.exp (-s / 2))
      (Real.exp (-t / 2) * (-1 / 2)) t := by
    simpa using (((hasDerivAt_id t).neg).div_const 2).exp
  rw [h.deriv]
  ring

private theorem exp_neg_half_mul_deriv (t : ℝ) :
    Real.exp (-t / 2) * deriv (fun s : ℝ => Real.exp (-s / 2)) t =
      -(Real.exp (-t) / 2) := by
  rw [deriv_exp_neg_half]
  have h : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [show Real.exp (-t / 2) * (-(1 / 2) * Real.exp (-t / 2)) =
      -(1 / 2) * (Real.exp (-t / 2) * Real.exp (-t / 2)) by ring, h]
  ring

variable (h : SmoothRiemannianMetric I M)
  (G : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) (M × ℝ))

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem warped_metric_eq
    (hmetric : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
      G.inner p v w = v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1) :
    ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
      G.inner p v w = v.2 * w.2 + (fun t : ℝ => Real.exp (-t / 2) ^ 2) p.2 *
        h.inner p.1 v.1 w.1 := by
  intro p v w
  rw [hmetric p v w]
  change v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1 =
    v.2 * w.2 + Real.exp (-p.2 / 2) ^ 2 * h.inner p.1 v.1 w.1
  rw [exp_neg_eq_sq_exp_neg_half]

omit [T2Space M] in
theorem grad_height
    (hmetric : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
      G.inner p v w = v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1)
    (p : M × ℝ) : gradFun G Prod.snd p = cylinderAxis p :=
  DifferentialGeometry.Geometry.Metric.WarpedProduct.gradFun_height h G
    (fun t : ℝ => Real.exp (-t / 2) ^ 2) (warped_metric_eq h G hmetric) p

theorem inner_covariantDerivative_axis
    (hmetric : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
      G.inner p v w = v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1)
    (p : M × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    G.inner p ((LeviCivita G) cylinderAxis p v) w =
      -(Real.exp (-p.2) / 2) * h.inner p.1 v.1 w.1 := by
  have hgen := DifferentialGeometry.Geometry.Metric.WarpedProduct.inner_covariantDerivative_axis
    h G (fun t : ℝ => Real.exp (-t / 2)) contDiff_exp_neg_half
    (warped_metric_eq h G hmetric) p v w
  rw [hgen]
  change Real.exp (-p.2 / 2) * deriv (fun s : ℝ => Real.exp (-s / 2)) p.2 *
    h.inner p.1 v.1 w.1 = -(Real.exp (-p.2) / 2) * h.inner p.1 v.1 w.1
  rw [exp_neg_half_mul_deriv]

variable [I.Boundaryless]

theorem hess_height
    (hmetric : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
      G.inner p v w = v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1)
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    hessFun G Prod.snd p v w = -(Real.exp (-p.2) / 2) * h.inner p.1 v.1 w.1 := by
  have hgen := DifferentialGeometry.Geometry.Metric.WarpedProduct.hess_height
    h G (fun t : ℝ => Real.exp (-t / 2)) contDiff_exp_neg_half
    (warped_metric_eq h G hmetric) p v w
  rw [hgen]
  change Real.exp (-p.2 / 2) * deriv (fun s : ℝ => Real.exp (-s / 2)) p.2 *
    h.inner p.1 v.1 w.1 = -(Real.exp (-p.2) / 2) * h.inner p.1 v.1 w.1
  rw [exp_neg_half_mul_deriv]

private theorem barrier_hasDerivAt (r : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-s) - 1) (-Real.exp (-r)) r := by
  simpa using (((hasDerivAt_id r).neg).exp).sub_const 1

private theorem barrier_second_deriv (r : ℝ) :
    deriv (deriv (fun s : ℝ => Real.exp (-s) - 1)) r = Real.exp (-r) := by
  rw [show deriv (fun s : ℝ => Real.exp (-s) - 1) = fun s => -Real.exp (-s)
    from funext (fun s => (barrier_hasDerivAt s).deriv)]
  simpa using (((hasDerivAt_id r).neg).exp.neg).deriv

theorem hess_exp_neg_height_sub_one
    (hmetric : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
      G.inner p v w = v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1)
    (p : M × ℝ)
    (v w : TangentSpace (I.prod 𝓘(ℝ)) p) :
    hessFun G (fun q : M × ℝ => Real.exp (-q.2) - 1) p v w =
      Real.exp (-p.2) / 2 * (G.inner p v w + v.2 * w.2) := by
  have hb : ContDiff ℝ ∞ (fun r : ℝ => Real.exp (-r) - 1) := by
    fun_prop
  have hgen := DifferentialGeometry.Geometry.Metric.WarpedProduct.hess_height_comp
    h G (fun t : ℝ => Real.exp (-t / 2)) contDiff_exp_neg_half
    (warped_metric_eq h G hmetric) hb p v w
  rw [hgen, barrier_second_deriv, (barrier_hasDerivAt p.2).deriv,
    hmetric p v w]
  change Real.exp (-p.2) * v.2 * w.2 +
      -Real.exp (-p.2) * (Real.exp (-p.2 / 2) *
        deriv (fun s : ℝ => Real.exp (-s / 2)) p.2) *
        h.inner p.1 v.1 w.1 =
    Real.exp (-p.2) / 2 * (v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1 +
      v.2 * w.2)
  rw [exp_neg_half_mul_deriv]
  ring

omit [I.Boundaryless] [T2Space M] in
theorem inner_grad_exp_neg_height_sub_one
    (hmetric : ∀ (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ)) p),
      G.inner p v w = v.2 * w.2 + Real.exp (-p.2) * h.inner p.1 v.1 w.1)
    (p : M × ℝ) :
    G.inner p (gradFun G (fun q : M × ℝ => Real.exp (-q.2) - 1) p)
      (gradFun G (fun q : M × ℝ => Real.exp (-q.2) - 1) p) =
        Real.exp (-2 * p.2) := by
  have hgrad := gradientFun_comp G (barrier_hasDerivAt p.2).differentiableAt
    (mdifferentiableAt_snd (I := I) (I' := 𝓘(ℝ)))
  simp only [gradient_eq_gradFun] at hgrad
  rw [(barrier_hasDerivAt p.2).deriv, grad_height h G hmetric] at hgrad
  change gradFun G (fun q : M × ℝ => Real.exp (-q.2) - 1) p =
    -Real.exp (-p.2) • cylinderAxis p at hgrad
  rw [hgrad, hmetric]
  change (-Real.exp (-p.2) * 1) * (-Real.exp (-p.2) * 1) +
    Real.exp (-p.2) * h.inner p.1 (-Real.exp (-p.2) • 0) (-Real.exp (-p.2) • 0) = _
  simp only [smul_zero, map_zero, mul_zero, add_zero, mul_one, neg_mul_neg]
  rw [← Real.exp_add]
  congr 1
  ring

end DifferentialGeometry.Geometry.Operator.ExponentialWarpedProduct
