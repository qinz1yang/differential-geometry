module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CylinderTimeErrorJets

public section

set_option autoImplicit false

noncomputable section

open Bundle Set Filter Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Perelman

open DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

private theorem covNorm_add_le {δ : ℝ}
    (g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ))
    (A B : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) ∞ 2)
    (r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) :
    tensor02CovDerivNormWith r (A + B) g g x ≤
      tensor02CovDerivNormWith r A g g x + tensor02CovDerivNormWith r B g g x := by
  simp only [tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_add, ContMDiffSection.coe_add, Pi.add_apply]
  exact _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le g x (r + 2) _ _

private theorem covNorm_error_decomposition {δ : ℝ}
    (g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ))
    (A T C₀ C₁ : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) ∞ 2)
    (d e c : ℝ) (hcoeff : d * c = e) (r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) :
    tensor02CovDerivNormWith r (e • T - C₁) g g x ≤
      |d| * tensor02CovDerivNormWith r (c • A - C₀) g g x +
      |e| * tensor02CovDerivNormWith r (T - A) g g x +
      tensor02CovDerivNormWith r (d • C₀ - C₁) g g x := by
  have heq : e • T - C₁ = d • (c • A - C₀) + e • (T - A) + (d • C₀ - C₁) := by
    rw [smul_sub, smul_smul, hcoeff, smul_sub]
    abel
  rw [heq]
  have htri := (covNorm_add_le g (d • (c • A - C₀) + e • (T - A))
    (d • C₀ - C₁) r x).trans
      (add_le_add (covNorm_add_le g (d • (c • A - C₀)) (e • (T - A)) r x) le_rfl)
  rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul g g d (c • A - C₀) r x,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul g g e (T - A) r x] at htri
  exact htri

private theorem covNorm_cylinder_time_le {δ u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 0) (hv : v ∈ Icc (-1 : ℝ) 0)
    (A : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) ∞ 2)
    (r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) :
    tensor02CovDerivNormWith r A (strongNeckBackgroundMetric δ v)
      (strongNeckBackgroundMetric δ v) x ≤
      Real.sqrt ((3 : ℝ) ^ (r + 2)) * tensor02CovDerivNormWith r A
        (strongNeckBackgroundMetric δ u) (strongNeckBackgroundMetric δ u) x := by
  have h := strongNeckBackground_backward_forward_covNorm_le δ (1 - u) v
    (by constructor <;> linarith [hu.1, hu.2]) hv A r x
  simp only [sub_sub_cancel] at h
  exact h

theorem tensor02CovDerivNormWith_rescaled_timeJet_error_le
    {δ : ℝ} (A T : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) ∞ 2)
    {q Q : ℝ} (hq : 0 < q) (hQ : 0 < Q) {u v : ℝ}
    (hu : u ∈ Icc (-1 : ℝ) 0) (hv : v ∈ Icc (-1 : ℝ) 0)
    (b r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) :
    tensor02CovDerivNormWith r
      ((Q * Q⁻¹ ^ b) • T - shrinkingCylinderTimeJet δ b v)
      (strongNeckBackgroundMetric δ v) (strongNeckBackgroundMetric δ v) x ≤
      |(Q / q) * (Q / q)⁻¹ ^ b| * Real.sqrt ((3 : ℝ) ^ (r + 2)) *
        tensor02CovDerivNormWith r
          ((q * q⁻¹ ^ b) • A - shrinkingCylinderTimeJet δ b u)
          (strongNeckBackgroundMetric δ u) (strongNeckBackgroundMetric δ u) x +
      |Q * Q⁻¹ ^ b| * Real.sqrt ((3 : ℝ) ^ (r + 2)) *
        tensor02CovDerivNormWith r (T - A)
          (strongNeckBackgroundMetric δ 0) (strongNeckBackgroundMetric δ 0) x +
      (|Q / q - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) := by
  let c := Q / q
  let d := c * c⁻¹ ^ b
  let e := Q * Q⁻¹ ^ b
  let C₀ : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) ∞ 2 := shrinkingCylinderTimeJet δ b u
  let C₁ : Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) ∞ 2 := shrinkingCylinderTimeJet δ b v
  let gV : SmoothRiemannianMetric DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer δ) :=
    strongNeckBackgroundMetric δ v
  have hcoeff : d * (q * q⁻¹ ^ b) = e := by
    dsimp only [d, e, c]
    simp only [inv_div, div_pow]
    field_simp
    simp only [← mul_pow, mul_one_div_cancel hq.ne', mul_one_div_cancel hQ.ne']
  have htri := covNorm_error_decomposition gV A T C₀ C₁ d e (q * q⁻¹ ^ b)
    hcoeff r x
  have hsource := covNorm_cylinder_time_le hu hv ((q * q⁻¹ ^ b) • A - C₀) r x
  have htime := covNorm_cylinder_time_le (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 0)
    hv (T - A) r x
  have hmodel := shrinkingCylinderTimeJet_scale_time_error_covNorm_le δ c u v
    (div_pos hQ hq) hu hv b r x
  have hs := mul_le_mul_of_nonneg_left hsource (abs_nonneg d)
  have ht := mul_le_mul_of_nonneg_left htime (abs_nonneg e)
  refine htri.trans ((add_le_add (add_le_add hs ht) hmodel).trans_eq ?_)
  dsimp only [d, e, c, C₀]
  exact congrArg₂ (fun a b : ℝ => a + b +
    (|Q / q - 1| + 2 * |u - v|) * (3 * Real.sqrt 3))
    (mul_assoc _ _ _).symm (mul_assoc _ _ _).symm

end DifferentialGeometry.RicciFlow.Perelman
