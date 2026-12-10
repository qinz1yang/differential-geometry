module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Basic.Real.Sign
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.VectorBundle.ContinuousAlternatingMap
public import DifferentialGeometry.Geometry.Neck.StandardCap.Distance
public import DifferentialGeometry.Geometry.Metric.PolarCoordinates
public import DifferentialGeometry.Geometry.Metric.Tensor.Scaling
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Action.Pi
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Action.Pi
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Torsion.Free
import all Mathlib.Algebra.NoZeroSMulDivisors.Basic
import all Mathlib.Algebra.NoZeroSMulDivisors.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.MulAction
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities

@[expose] public section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Metric.Tensor
open scoped Manifold ContDiff InnerProductSpace ENNReal


namespace DifferentialGeometry.Geometry.Neck

abbrev StandardCapScaling.E3 := EuclideanSpace ℝ (Fin 3)
abbrev StandardCapScaling.Sphere2 := Metric.sphere (0 : StandardCapScaling.E3) 1
abbrev StandardCapScaling.PolarCylinderModel := (𝓡 2).prod 𝓘(ℝ, ℝ)

def scaledPolarDiffeomorph (h : ℝ) (hh : 0 < h) :
    PartialDiffeomorph StandardCapScaling.PolarCylinderModel (𝓡 3) (StandardCapScaling.Sphere2 × ℝ) StandardCapScaling.E3 ∞ :=
  (euclideanPolarDiffeomorph (n := 2)).trans
    ((LinearEquiv.smulOfNeZero ℝ StandardCapScaling.E3 h⁻¹ (inv_ne_zero hh.ne')).toContinuousLinearEquiv.toDiffeomorph.toPartialDiffeomorph)

@[simp] theorem scaledPolarDiffeomorph_apply (h : ℝ) (hh : 0 < h) (q : StandardCapScaling.Sphere2 × ℝ) :
    scaledPolarDiffeomorph h hh q = (q.2 / h) • (q.1 : StandardCapScaling.E3) := by
  change h⁻¹ • (q.2 • (q.1 : StandardCapScaling.E3)) = _
  rw [smul_smul, div_eq_mul_inv, mul_comm]

@[simp] theorem scaledPolarDiffeomorph_source (h : ℝ) (hh : 0 < h) :
    (scaledPolarDiffeomorph h hh).source = {q | 0 < q.2} := by
  ext q
  change (0 < q.2 ∧ euclideanPolarMap q ∈ (Set.univ : Set StandardCapScaling.E3)) ↔ 0 < q.2
  simp only [mem_univ, and_true]

@[simp] theorem scaledPolarDiffeomorph_target (h : ℝ) (hh : 0 < h) :
    (scaledPolarDiffeomorph h hh).target = {0}ᶜ := by
  ext x
  change (x ∈ (Set.univ : Set StandardCapScaling.E3) ∧ (h⁻¹)⁻¹ • x ≠ 0) ↔ x ≠ 0
  simp only [mem_univ, inv_inv, smul_ne_zero_iff, true_and]
  exact and_iff_right hh.ne'

private theorem scaledPolarDiffeomorph_mfderiv (h : ℝ) (hh : 0 < h)
    (q : StandardCapScaling.Sphere2 × ℝ) (v : TangentSpace StandardCapScaling.PolarCylinderModel q) :
    mfderiv StandardCapScaling.PolarCylinderModel (𝓡 3) (scaledPolarDiffeomorph h hh) q v =
      (v.2 / h) • (q.1 : StandardCapScaling.E3) + (q.2 / h) • dIncl q.1 v.1 := by
  change mfderiv StandardCapScaling.PolarCylinderModel (𝓡 3) (h⁻¹ • euclideanPolarMap) q v = _
  rw [const_smul_mfderiv ((euclideanPolarMap_smooth (n := 2)).mdifferentiable (by decide) q)]
  change h⁻¹ • (mfderiv StandardCapScaling.PolarCylinderModel (𝓡 3) euclideanPolarMap q v) = _
  rw [euclideanPolarMap_mfderiv q v]
  have halg (a b : ℝ) (u z : StandardCapScaling.E3) :
      h⁻¹ • (a • u + b • z) = (a / h) • u + (b / h) • z := by
    simp only [smul_add, smul_smul, div_eq_mul_inv, mul_comm]
  exact halg v.2 q.2 q.1 (dIncl q.1 v.1)

theorem scaleMetric_inner_polar (h : ℝ) (hh : 0 < h)
    {e : StandardCapScaling.E3} (he : ‖e‖ = 1) {v w : StandardCapScaling.E3} (hv : ⟪e, v⟫_ℝ = 0) (hw : ⟪e, w⟫_ℝ = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (s t : ℝ) :
    (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric).inner ((ρ / h) • e)
      ((s / h) • e + (ρ / h) • v) ((t / h) • e + (ρ / h) • w) =
      s * t + (h * warpingFunction (ρ / h)) ^ 2 * ⟪v, w⟫_ℝ := by
  rw [scaleMetric_inner (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric ((ρ / h) • e)
    ((s / h) • e + (ρ / h) • v) ((t / h) • e + (ρ / h) • w),
    DifferentialGeometry.Geometry.Neck.metric_inner_polar he hv hw (div_pos hρ hh)]
  field_simp

theorem scaleMetric_polar_pullback (h : ℝ) (hh : 0 < h)
    (q : StandardCapScaling.Sphere2 × ℝ) (hq : 0 < q.2) (v w : TangentSpace StandardCapScaling.PolarCylinderModel q) :
    (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric).inner (scaledPolarDiffeomorph h hh q)
      (mfderiv StandardCapScaling.PolarCylinderModel (𝓡 3) (scaledPolarDiffeomorph h hh) q v)
      (mfderiv StandardCapScaling.PolarCylinderModel (𝓡 3) (scaledPolarDiffeomorph h hh) q w) =
      (h * warpingFunction (q.2 / h)) ^ 2 * (roundMetric (E := StandardCapScaling.E3) (n := 2)).inner q.1 v.1 w.1 +
        v.2 * w.2 := by
  rw [scaledPolarDiffeomorph_mfderiv h hh q v,
    scaledPolarDiffeomorph_mfderiv h hh q w, scaledPolarDiffeomorph_apply h hh q,
    scaleMetric_inner_polar h hh (norm_eq_of_mem_sphere q.1)
      (dIncl_orth q.1 v.1) (dIncl_orth q.1 w.1) hq, roundMetric_inner q.1 v.1 w.1]
  ring

theorem riemannianEDistOf_scaleMetric (h : ℝ) (hh : 0 < h) (x y : StandardCapScaling.E3) :
    riemannianEDistOf (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric) x y =
      ENNReal.ofReal h * riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric x y := by
  rw [edistOf_scale, Real.sqrt_sq hh.le]

theorem distance_scaleMetric (h : ℝ) (hh : 0 < h) (x y : StandardCapScaling.E3) :
    (riemannianEDistOf (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric) x y).toReal =
      h * (riemannianEDistOf DifferentialGeometry.Geometry.Neck.metric x y).toReal := by
  rw [riemannianEDistOf_scaleMetric h hh, ENNReal.toReal_mul, ENNReal.toReal_ofReal hh.le]

theorem distance_scaledPolarDiffeomorph (h : ℝ) (hh : 0 < h)
    (q : StandardCapScaling.Sphere2 × ℝ) (hq : 0 < q.2) :
    (riemannianEDistOf (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric) 0
      (scaledPolarDiffeomorph h hh q)).toReal = q.2 := by
  rw [distance_scaleMetric h hh, Neck.StandardCap.distance_zero, scaledPolarDiffeomorph_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hq hh), norm_eq_of_mem_sphere, mul_one]
  field_simp

theorem metricScalarAt_scale (h : ℝ) (hh : 0 < h) (x : StandardCapScaling.E3) :
    metricScalarAt (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric) x =
      (h⁻¹) ^ 2 * metricScalarAt DifferentialGeometry.Geometry.Neck.metric x := by
  rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric, inv_pow]

theorem norm_iterCov_metricRm04_scale (h : ℝ) (hh : 0 < h) (k : ℕ) (x : StandardCapScaling.E3) :
    Real.sqrt (normSq0S (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric) x (4 + k)
      (iterCov (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric) 4
        (metricRm04 (scaleMetric (h ^ 2) (sq_pos_of_pos hh) DifferentialGeometry.Geometry.Neck.metric)) k x)) =
      (h⁻¹) ^ (2 + k) * Real.sqrt
        (normSq0S DifferentialGeometry.Geometry.Neck.metric x (4 + k) (iterCov DifferentialGeometry.Geometry.Neck.metric 4 (metricRm04 DifferentialGeometry.Geometry.Neck.metric) k x)) :=
  sqrt_normSq0S_iterCov_metricRm04_scaleMetric_sq DifferentialGeometry.Geometry.Neck.metric h hh k x

end DifferentialGeometry.Geometry.Neck
