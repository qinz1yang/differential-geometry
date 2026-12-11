module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Order.IsLUB
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.StrongNeck
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.CovariantTwoTensor
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Scaling
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Self
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Cylinder.ShrinkingCylinderOpenCovariantJets
public import DifferentialGeometry.Geometry.Metric.Sphere.Quotient.PositiveSpaceForm

@[expose] public section

section

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle Filter _root_.Manifold Set
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff _root_.Topology

private theorem shrinkingCylinder_scaled_time_error_inner
    (a : ℝ) (ha : 0 < a) (s : ℝ) (hs : s ≤ 0)
    (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    (scaleMetric a ha (Metric.Cylinder.scalarOneShrinkingCylinderMetric (s / a)
      ((div_nonpos_of_nonpos_of_nonneg hs ha.le).trans_lt zero_lt_one))).inner x v w -
      (Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.trans_lt zero_lt_one)).inner x v w =
        (a - 1) * Metric.Cylinder.doubleSphereCylinderMetric.inner x v w := by
  rcases x with ⟨y, z⟩
  rcases v with ⟨v, r⟩
  rcases w with ⟨w, t⟩
  erw [scaleMetric_inner, Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner,
    Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner, DifferentialGeometry.Geometry.Metric.Cylinder.doubleSphereCylinderMetric_inner]
  field_simp [ha.ne']
  ring

private theorem shrinkingCylinder_backward_forward_reference_equivalent
    (theta s : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 0) :
    MetricUniformEquivalentOn (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) univ
      (Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta) (by linarith [htheta.1]))
      (Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.2.trans_lt zero_lt_one)) 3 := by
  refine ⟨by norm_num, ?_⟩
  rintro ⟨y, z⟩ _ ⟨v, r⟩
  have hround : 0 ≤ (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y v v := by
    by_cases hv : v = 0
    · subst v
      exact (map_zero ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner y 0)).ge
    · exact ((roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).pos y v hv).le
  have hlo : 2 * (1 - (1 - theta)) ≤ 3 * (2 * (1 - s)) := by
    linarith [htheta.2, hs.2]
  have hhi : 2 * (1 - s) ≤ 3 * (2 * (1 - (1 - theta))) := by
    linarith [htheta.1, hs.1]
  have hlo' := mul_le_mul_of_nonneg_right hlo hround
  have hhi' := mul_le_mul_of_nonneg_right hhi hround
  erw [Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner, Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner]
  constructor <;> linarith only [hlo', hhi', sq_nonneg r]

private theorem shrinkingCylinder_backward_forward_tensor_norm_le
    (theta s : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3) (hs : s ∈ Icc (-1 : ℝ) 0)
    (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (r : ℕ) (T : TensorField.Tensor0SSpace r DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (Metric.Cylinder.scalarOneShrinkingCylinderMetric s (hs.2.trans_lt zero_lt_one)) x r T) ≤
      Real.sqrt ((3 : ℝ) ^ r) *
        Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (Metric.Cylinder.scalarOneShrinkingCylinderMetric (1 - theta)
          (by linarith [htheta.1])) x r T) := by
  have heq := shrinkingCylinder_backward_forward_reference_equivalent theta s htheta hs
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv _ _ x r (by norm_num) (heq.2 x (mem_univ x)) T

private theorem strongNeckBackground_scaled_time_error_inner
    (epsilon a : ℝ) (ha : 0 < a) (s : ℝ) (hs : s ≤ 0)
    (x : Neck.SpatialNeck.spatialNeckBuffer epsilon) (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    (scaleMetric a ha (strongNeckBackgroundMetric epsilon (s / a))).inner x v w -
      (strongNeckBackgroundMetric epsilon s).inner x v w =
        (a - 1) * (strongNeckBackgroundMetric epsilon 0).inner x v w := by
  have hsa : s / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs ha.le
  have hmodel := shrinkingCylinder_scaled_time_error_inner a ha s hs
    (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) v w
  erw [scaleMetric_inner] at hmodel
  rw [scaleMetric_inner, strongNeckBackgroundMetric_of_nonpos epsilon (s / a) hsa,
    strongNeckBackgroundMetric_of_nonpos epsilon s hs,
    strongNeckBackgroundMetric_of_nonpos epsilon 0 le_rfl,
    Metric.Cylinder.scalarOneShrinkingCylinderMetric_zero]
  simpa only [SmoothRiemannianMetric.restrictOpen_inner] using hmodel

private theorem strongNeckBackground_time_error_hasDerivWithinAt
    (epsilon a : ℝ) (ha : 0 < a) (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 0)
    (x : Neck.SpatialNeck.spatialNeckBuffer epsilon) (v w : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun t =>
      (scaleMetric a ha (strongNeckBackgroundMetric epsilon (t / a))).inner x v w -
        (strongNeckBackgroundMetric epsilon t).inner x v w) 0 (Icc (-1 : ℝ) 0) s := by
  exact (hasDerivWithinAt_const s (Icc (-1 : ℝ) 0)
    ((a - 1) * (strongNeckBackgroundMetric epsilon 0).inner x v w)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht =>
      strongNeckBackground_scaled_time_error_inner epsilon a ha t ht.2 x v w)
    (strongNeckBackground_scaled_time_error_inner epsilon a ha s hs.2 x v w)

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff

private theorem strongNeckBackground_tensor02CovDeriv_eq
    (epsilon s t : ℝ)
    (A : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2) (a : ℕ) :
    tensor02CovDeriv A (strongNeckBackgroundMetric epsilon s) a =
      tensor02CovDeriv A (strongNeckBackgroundMetric epsilon t) a := by
  exact DifferentialGeometry.Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_open_tensor02CovDeriv_eq (min s 0) (min t 0)
    ((min_le_right s 0).trans_lt zero_lt_one)
    ((min_le_right t 0).trans_lt zero_lt_one) (DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) A a

theorem strongNeckBackground_backward_forward_covNorm_le
    (epsilon theta s : ℝ) (htheta : theta ∈ Icc (1 : ℝ) 3)
    (hs : s ∈ Icc (-1 : ℝ) 0)
    (A : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2)
    (a : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) :
    tensor02CovDerivNormWith a A
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x ≤
      Real.sqrt ((3 : ℝ) ^ (a + 2)) * tensor02CovDerivNormWith a A
        (strongNeckBackgroundMetric epsilon (1 - theta))
        (strongNeckBackgroundMetric epsilon (1 - theta)) x := by
  have htheta' : 1 - theta ≤ 0 := sub_nonpos.mpr htheta.1
  have hpoint := (shrinkingCylinder_backward_forward_reference_equivalent
    theta s htheta hs).2 (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (mem_univ _)
  have hpoint' : ∀ v : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
      (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric epsilon (1 - theta)).inner x v v ≤
        (strongNeckBackgroundMetric epsilon s).inner x v v ∧
      (strongNeckBackgroundMetric epsilon s).inner x v v ≤
        3 * (strongNeckBackgroundMetric epsilon (1 - theta)).inner x v v := by
    intro v
    simpa only [strongNeckBackgroundMetric_of_nonpos epsilon s hs.2,
      strongNeckBackgroundMetric_of_nonpos epsilon (1 - theta) htheta',
      SmoothRiemannianMetric.restrictOpen_inner] using hpoint v
  simp only [tensor02CovDerivNormWith,
    strongNeckBackground_tensor02CovDeriv_eq epsilon s (1 - theta) A a]
  exact DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.sqrt_normSq0S_le_of_metric_equiv
    (strongNeckBackgroundMetric epsilon (1 - theta))
    (strongNeckBackgroundMetric epsilon s) x (a + 2)
    (show (1 : ℝ) ≤ 3 by norm_num) hpoint'
    (tensor02CovDeriv A (strongNeckBackgroundMetric epsilon (1 - theta)) a x)

private theorem strongNeckBackground_metric_tensor_parallel
    (epsilon s : ℝ) (a : ℕ) :
    tensor02CovDeriv (metricTensorField (strongNeckBackgroundMetric epsilon 0))
      (strongNeckBackgroundMetric epsilon s) (a + 1) = 0 := by
  rw [strongNeckBackground_tensor02CovDeriv_eq epsilon s 0, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
    ← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField]
  exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDeriv_self_succ _ a

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end

section

set_option autoImplicit false
noncomputable section

open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

open _root_.Bundle _root_.Manifold Set Filter
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Bounds
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped _root_.Manifold ContDiff _root_.Topology

def cylinderTimeErrorJet (epsilon c : ℝ) (q : ℕ) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
      (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) (n := ∞) 2 :=
  if q = 0 then (c - 1) • metricTensorField (strongNeckBackgroundMetric epsilon 0) else 0

theorem cylinderTimeErrorJet_zero (epsilon c : ℝ) (hc : 0 < c)
    (s : ℝ) (hs : s ≤ 0) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    cylinderTimeErrorJet epsilon c 0 x v =
      (scaleMetric c hc (strongNeckBackgroundMetric epsilon (s / c))).inner x (v 0) (v 1) -
        (strongNeckBackgroundMetric epsilon s).inner x (v 0) (v 1) := by
  rw [strongNeckBackground_scaled_time_error_inner epsilon c hc s hs]
  change (c - 1) * metricTensorField (strongNeckBackgroundMetric epsilon 0) x v = _
  rw [metricTensorField_apply]

private theorem cylinderTimeErrorJet_succ (epsilon c : ℝ) (q : ℕ) :
    cylinderTimeErrorJet epsilon c (q + 1) = 0 := by
  simp only [cylinderTimeErrorJet, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false]

theorem cylinderTimeErrorJet_hasDerivWithinAt (epsilon c : ℝ)
    (q : ℕ) (s : ℝ) (times : Set ℝ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon)
    (v : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x) :
    HasDerivWithinAt (fun _ => cylinderTimeErrorJet epsilon c q x v)
      (cylinderTimeErrorJet epsilon c (q + 1) x v) times s := by
  rw [cylinderTimeErrorJet_succ]
  exact hasDerivWithinAt_const s times (cylinderTimeErrorJet epsilon c q x v)

private theorem cylinderTimeErrorJet_spatial_succ (epsilon c s : ℝ) (q a : ℕ) :
    tensor02CovDeriv (cylinderTimeErrorJet epsilon c q)
      (strongNeckBackgroundMetric epsilon s) (a + 1) = 0 := by
  by_cases hq : q = 0
  · rw [cylinderTimeErrorJet, ite_eq_left hq,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_smul,
      ← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
      strongNeckBackground_metric_tensor_parallel, smul_zero]
  · rw [cylinderTimeErrorJet, ite_eq_right hq,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]

theorem cylinderTimeErrorJet_covNorm_le (epsilon c s : ℝ)
    (hs : s ∈ Icc (-1 : ℝ) 0) (q a : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer epsilon) :
    tensor02CovDerivNormWith a (cylinderTimeErrorJet epsilon c q)
        (strongNeckBackgroundMetric epsilon s) (strongNeckBackgroundMetric epsilon s) x ≤
      |c - 1| * (3 * Real.sqrt 3) := by
  cases a with
  | zero =>
    by_cases hq : q = 0
    · have hpoint := (shrinkingCylinder_backward_forward_reference_equivalent
        1 s (by norm_num) hs).2 (x : DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinder) (mem_univ _)
      have hpair : ∀ v : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
          (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric epsilon 0).inner x v v ≤
            (strongNeckBackgroundMetric epsilon s).inner x v v ∧
          (strongNeckBackgroundMetric epsilon s).inner x v v ≤
            3 * (strongNeckBackgroundMetric epsilon 0).inner x v v := by
        intro v
        simpa only [sub_self, strongNeckBackgroundMetric_of_nonpos epsilon 0 le_rfl,
          strongNeckBackgroundMetric_of_nonpos epsilon s hs.2,
          SmoothRiemannianMetric.restrictOpen_inner] using hpoint v
      have hn := DifferentialGeometry.Geometry.Metric.Convergence.covNorm0_le (strongNeckBackgroundMetric epsilon 0)
        (strongNeckBackgroundMetric epsilon s) x (C := 3) (by norm_num) hpair
      have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
      rw [hdim] at hn
      change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (strongNeckBackgroundMetric epsilon s) x 2
        (metricTensorField (strongNeckBackgroundMetric epsilon 0) x)) ≤ 3 * Real.sqrt 3 at hn
      rw [cylinderTimeErrorJet, ite_eq_left hq]
      change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (strongNeckBackgroundMetric epsilon s) x 2
        ((c - 1) • metricTensorField (strongNeckBackgroundMetric epsilon 0) x)) ≤ _
      rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.sqrt_normSq0S_smul]
      exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)
    · rw [cylinderTimeErrorJet, ite_eq_right hq, tensor02CovDerivNormWith,
        DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
      simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
        DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
      positivity
  | succ a =>
    rw [tensor02CovDerivNormWith, cylinderTimeErrorJet_spatial_succ]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

section ReferencePerturbation

private theorem strongNeckBackground_covNorm_le_zero
    (ε v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0)
    (A : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) ∞ 2)
    (r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r A (strongNeckBackgroundMetric ε v)
      (strongNeckBackgroundMetric ε v) x ≤
      Real.sqrt ((3 : ℝ) ^ (r + 2)) * tensor02CovDerivNormWith r A
        (strongNeckBackgroundMetric ε 0) (strongNeckBackgroundMetric ε 0) x := by
  simpa only [sub_self] using strongNeckBackground_backward_forward_covNorm_le ε 1 v
    (by norm_num) hv A r x

private theorem strongNeckBackground_metric_tensor_parallel_at
    (ε u v : ℝ) (r : ℕ) :
    tensor02CovDeriv (metricTensorField (strongNeckBackgroundMetric ε u))
      (strongNeckBackgroundMetric ε v) (r + 1) = 0 := by
  rw [strongNeckBackground_tensor02CovDeriv_eq ε v u,
    DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field, ← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv_eq_covDerivOfField]
  exact DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDeriv_self_succ _ r

private theorem strongNeckBackground_time_difference_tensor
    (ε u v : ℝ) (hu : u ≤ 0) (hv : v ≤ 0) :
    metricTensorField (strongNeckBackgroundMetric ε u) -
      metricTensorField (strongNeckBackgroundMetric ε v) =
    (v - u) • (metricTensorField (strongNeckBackgroundMetric ε (-1)) -
      metricTensorField (strongNeckBackgroundMetric ε 0)) := by
  ext x w
  simp only [ContMDiffSection.coe_sub, Pi.sub_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply,
    ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul,
    metricTensorField_apply]
  rw [strongNeckBackgroundMetric_of_nonpos ε u hu,
    strongNeckBackgroundMetric_of_nonpos ε v hv,
    strongNeckBackgroundMetric_of_nonpos ε (-1) (by norm_num),
    strongNeckBackgroundMetric_of_nonpos ε 0 le_rfl]
  simp only [SmoothRiemannianMetric.restrictOpen_inner]
  have h (t : ℝ) (ht : t < 1) := Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric_inner t ht x.1.1 x.1.2
    (w 0).1 (w 1).1 (w 0).2 (w 1).2
  have heq (t : ℝ) (ht : t < 1) :
      (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric t ht).inner x.1 (w 0) (w 1) =
        2 * (1 - t) * (Geometry.roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).inner
          x.1.1 (w 0).1 (w 1).1 + (w 0).2 * (w 1).2 := h t ht
  change (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric u _).inner x.1 (w 0) (w 1) -
    (Geometry.Metric.Cylinder.scalarOneShrinkingCylinderMetric v _).inner x.1 (w 0) (w 1) = _
  simp only [heq]
  ring

private theorem strongNeckBackground_time_difference_norm_le
    (ε v : ℝ) (hv : v ∈ Icc (-1 : ℝ) 0) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :
    Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (strongNeckBackgroundMetric ε v) x 2
      (metricTensorField (strongNeckBackgroundMetric ε (-1)) x -
        metricTensorField (strongNeckBackgroundMetric ε 0) x)) ≤ 6 * Real.sqrt 3 := by
  have hmetric (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 0) :
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (strongNeckBackgroundMetric ε v) x 2
        (metricTensorField (strongNeckBackgroundMetric ε t) x)) ≤ 3 * Real.sqrt 3 := by
    have h := (shrinkingCylinder_backward_forward_reference_equivalent (1 - t) v
      (by constructor <;> linarith [ht.1, ht.2]) hv).2 x.1 (mem_univ _)
    simp only [sub_sub_cancel] at h
    have heq : ∀ V : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
        (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric ε t).inner x V V ≤
            (strongNeckBackgroundMetric ε v).inner x V V ∧
          (strongNeckBackgroundMetric ε v).inner x V V ≤
            3 * (strongNeckBackgroundMetric ε t).inner x V V := by
      intro V
      rw [strongNeckBackgroundMetric_of_nonpos ε t ht.2,
        strongNeckBackgroundMetric_of_nonpos ε v hv.2,
        SmoothRiemannianMetric.restrictOpen_inner,
        SmoothRiemannianMetric.restrictOpen_inner]
      exact h V
    have hb := DifferentialGeometry.Geometry.Metric.Convergence.covNorm0_le (strongNeckBackgroundMetric ε t)
      (strongNeckBackgroundMetric ε v) x (by norm_num : (1 : ℝ) ≤ 3) heq
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 := by simp
    rw [hdim] at hb
    exact hb
  have hn0 := hmetric 0 (by norm_num)
  have hn1 := hmetric (-1) (by norm_num)
  have htri := _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le
    (strongNeckBackgroundMetric ε v) x 2
    (metricTensorField (strongNeckBackgroundMetric ε (-1)) x)
    (-metricTensorField (strongNeckBackgroundMetric ε 0) x)
  simp only [_root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_neg] at htri
  rw [sub_eq_add_neg]
  exact htri.trans (by linarith only [hn0, hn1])

private theorem strongNeckBackground_time_difference_covNorm_le
    (ε u v : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) (hv : v ∈ Icc (-1 : ℝ) 0)
    (r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r
      (metricTensorField (strongNeckBackgroundMetric ε u) -
        metricTensorField (strongNeckBackgroundMetric ε v))
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
      |u - v| * (6 * Real.sqrt 3) := by
  cases r with
  | zero =>
    rw [strongNeckBackground_time_difference_tensor ε u v hu.2 hv.2,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul, abs_sub_comm v u]
    exact mul_le_mul_of_nonneg_left
      (strongNeckBackground_time_difference_norm_le ε v hv x) (abs_nonneg _)
  | succ r =>
    rw [tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_sub, ← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
      ← DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
      strongNeckBackground_metric_tensor_parallel_at,
      strongNeckBackground_metric_tensor_parallel_at, sub_self]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

private theorem strongNeckBackground_metric_tensor_covNorm_le
    (ε u v : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) (hv : v ∈ Icc (-1 : ℝ) 0)
    (r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r (metricTensorField (strongNeckBackgroundMetric ε u))
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
        3 * Real.sqrt 3 := by
  cases r with
  | zero =>
    have h := (shrinkingCylinder_backward_forward_reference_equivalent (1 - u) v
      (by constructor <;> linarith [hu.1, hu.2]) hv).2 x.1 (mem_univ _)
    have heq : ∀ V : TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
        (3 : ℝ)⁻¹ * (strongNeckBackgroundMetric ε u).inner x V V ≤
            (strongNeckBackgroundMetric ε v).inner x V V ∧
          (strongNeckBackgroundMetric ε v).inner x V V ≤
            3 * (strongNeckBackgroundMetric ε u).inner x V V := by
      intro V
      simpa only [sub_sub_cancel, strongNeckBackgroundMetric_of_nonpos ε u hu.2,
        strongNeckBackgroundMetric_of_nonpos ε v hv.2,
        SmoothRiemannianMetric.restrictOpen_inner] using h V
    have hb := DifferentialGeometry.Geometry.Metric.Convergence.covNorm0_le (strongNeckBackgroundMetric ε u)
      (strongNeckBackgroundMetric ε v) x (by norm_num : (1 : ℝ) ≤ 3) heq
    change Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (strongNeckBackgroundMetric ε v) x 2
      (metricTensorField (strongNeckBackgroundMetric ε u) x)) ≤ 3 * Real.sqrt 3
    simpa only [metricCovDerivNorm, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.metricCovDeriv, Nat.rec_zero,
      show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2) × ℝ) = 3 by simp,
      Nat.cast_ofNat] using hb
  | succ r =>
    rw [tensor02CovDerivNormWith, strongNeckBackground_metric_tensor_parallel_at]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

private theorem strongNeckBackground_scale_time_error_covNorm_le
    (ε c u v : ℝ) (hc : 0 < c) (hu : u ∈ Icc (-1 : ℝ) 0)
    (hv : v ∈ Icc (-1 : ℝ) 0) (r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r
      (metricTensorField (scaleMetric c hc (strongNeckBackgroundMetric ε u)) -
        metricTensorField (strongNeckBackgroundMetric ε v))
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
      (|c - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) := by
  let gV := strongNeckBackgroundMetric ε v
  let A := metricTensorField (strongNeckBackgroundMetric ε u)
  let B := metricTensorField gV
  have heq : metricTensorField (scaleMetric c hc (strongNeckBackgroundMetric ε u)) - B =
      (c - 1) • A + (A - B) := by
    ext y w
    simp only [metricTensorField_apply, scaleMetric_inner, ContMDiffSection.coe_sub,
      ContMDiffSection.coe_add, ContMDiffSection.coe_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.sub_apply, add_apply,
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul]
    dsimp [A, B, gV]
    simp only [metricTensorField_apply]
    ring
  have htri : tensor02CovDerivNormWith r ((c - 1) • A + (A - B)) gV gV x ≤
      tensor02CovDerivNormWith r ((c - 1) • A) gV gV x +
        tensor02CovDerivNormWith r (A - B) gV gV x := by
    simp only [tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_add, ContMDiffSection.coe_add, Pi.add_apply]
    exact _root_.DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.sqrt_normSq0S_add_le gV x (r + 2) _ _
  rw [heq]
  have hfirst : tensor02CovDerivNormWith r ((c - 1) • A) gV gV x ≤
      |c - 1| * (3 * Real.sqrt 3) := by
    rw [DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02CovDerivNormWith_smul]
    exact mul_le_mul_of_nonneg_left
      (strongNeckBackground_metric_tensor_covNorm_le ε u v hu hv r x) (abs_nonneg _)
  have hsecond := strongNeckBackground_time_difference_covNorm_le ε u v hu hv r x
  exact htri.trans ((add_le_add hfirst hsecond).trans_eq (by ring))

def shrinkingCylinderTimeJet (ε : ℝ) (b : ℕ) (v : ℝ) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) ∞ 2 :=
  if b = 0 then metricTensorField (strongNeckBackgroundMetric ε v)
  else if b = 1 then metricTensorField (strongNeckBackgroundMetric ε 0) -
    metricTensorField (strongNeckBackgroundMetric ε (-1)) else 0

theorem shrinkingCylinderTimeJet_hasDerivWithinAt (ε : ℝ) (b : ℕ)
    {v : ℝ} (hv : v ∈ Icc (-1 : ℝ) 0) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :
    ∀ w : Fin 2 → TangentSpace DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel x,
      HasDerivWithinAt (fun u => shrinkingCylinderTimeJet ε b u x w)
        (shrinkingCylinderTimeJet ε (b + 1) v x w) (Icc (-1 : ℝ) 0) v := by
  intro w
  by_cases hb0 : b = 0
  · subst b
    let A := metricTensorField (strongNeckBackgroundMetric ε 0) x w
    let B := metricTensorField (strongNeckBackgroundMetric ε (-1)) x w
    have hd : HasDerivAt (fun u : ℝ => A + u • (A - B)) (A - B) v := by
      simpa only [one_smul, id_eq] using
        ((hasDerivAt_id v).smul_const (A - B)).const_add A
    have heq (u : ℝ) (hu : u ≤ 0) :
        metricTensorField (strongNeckBackgroundMetric ε u) x w = A + u • (A - B) := by
      have hh := congrArg (fun T : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Metric.Product.SpatialNeckCylinderModel)
        (M := DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) ∞ 2 => T x w)
          (strongNeckBackground_time_difference_tensor ε u 0 hu le_rfl)
      change metricTensorField (strongNeckBackgroundMetric ε u) x w - A =
        (0 - u) • (B - A) at hh
      have hmul : (0 - u) • (B - A) = u • (A - B) := by module
      rw [hmul] at hh
      exact sub_eq_iff_eq_add.mp hh |>.trans (add_comm _ _)
    have hpoint : shrinkingCylinderTimeJet ε 0 v x w = A + v • (A - B) := by
      simp only [shrinkingCylinderTimeJet]
      exact heq v hv.2
    have hfun : ∀ᶠ u in 𝓝[Icc (-1 : ℝ) 0] v,
        shrinkingCylinderTimeJet ε 0 u x w = A + u • (A - B) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact heq u hu.2
    have hnext : shrinkingCylinderTimeJet ε (0 + 1) v x w = A - B := by
      simp only [shrinkingCylinderTimeJet, Nat.zero_add, one_ne_zero, ite_false, ite_true]
      rfl
    rw [hnext]
    exact hd.hasDerivWithinAt.congr_of_eventuallyEq hfun hpoint
  · have hnext : shrinkingCylinderTimeJet ε (b + 1) v = 0 := by
      simp only [shrinkingCylinderTimeJet, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ite_false]
      rw [ite_eq_right (by omega)]
    rw [hnext]
    change HasDerivWithinAt _ (0 : ℝ) (Icc (-1 : ℝ) 0) v
    by_cases hb1 : b = 1
    · simpa only [shrinkingCylinderTimeJet, hb1, one_ne_zero, ite_false, ite_true,
        ContMDiffSection.coe_zero,
        Pi.zero_apply, zero_apply] using
        hasDerivWithinAt_const v (Icc (-1 : ℝ) 0)
          ((metricTensorField (strongNeckBackgroundMetric ε 0) -
            metricTensorField (strongNeckBackgroundMetric ε (-1))) x w)
    · simpa only [shrinkingCylinderTimeJet, ite_eq_right hb0, ite_eq_right hb1, ContMDiffSection.coe_zero,
        Pi.zero_apply, zero_apply] using
        hasDerivWithinAt_const v (Icc (-1 : ℝ) 0)
          (0 : ℝ)

theorem shrinkingCylinderTimeJet_scale_time_error_covNorm_le
    (ε c u v : ℝ) (hc : 0 < c) (hu : u ∈ Icc (-1 : ℝ) 0)
    (hv : v ∈ Icc (-1 : ℝ) 0) (b r : ℕ) (x : DifferentialGeometry.Geometry.Neck.SpatialNeck.spatialNeckBuffer ε) :
    tensor02CovDerivNormWith r
      ((c * c⁻¹ ^ b) • shrinkingCylinderTimeJet ε b u - shrinkingCylinderTimeJet ε b v)
      (strongNeckBackgroundMetric ε v) (strongNeckBackgroundMetric ε v) x ≤
      (|c - 1| + 2 * |u - v|) * (3 * Real.sqrt 3) := by
  by_cases hb0 : b = 0
  · subst b
    have heq : (c * c⁻¹ ^ 0) • shrinkingCylinderTimeJet ε 0 u =
        metricTensorField (scaleMetric c hc (strongNeckBackgroundMetric ε u)) := by
      ext y w
      simp only [shrinkingCylinderTimeJet, ite_true, pow_zero, mul_one,
        ContMDiffSection.coe_smul, Pi.smul_apply, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.smul_apply, smul_eq_mul,
        metricTensorField_apply, scaleMetric_inner]
    rw [heq]
    exact strongNeckBackground_scale_time_error_covNorm_le ε c u v hc hu hv r x
  · have heq : (c * c⁻¹ ^ b) • shrinkingCylinderTimeJet ε b u -
        shrinkingCylinderTimeJet ε b v = 0 := by
      by_cases hb1 : b = 1
      · subst b
        simp only [shrinkingCylinderTimeJet, one_ne_zero, ite_false, ite_true,
          pow_one, mul_inv_cancel₀ hc.ne', one_smul, sub_self]
      · simp only [shrinkingCylinderTimeJet, ite_eq_right hb0, ite_eq_right hb1, smul_zero, sub_self]
    rw [heq, tensor02CovDerivNormWith, DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.tensor02_cov_deriv_eq_cov_deriv_of_field,
      DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.covDerivOfField_zero_tensor]
    simp only [ContMDiffSection.coe_zero, Pi.zero_apply, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S, DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.inner0S,
      DifferentialGeometry.Geometry.Metric.MetricFiberData.inner, map_zero, Real.sqrt_zero]
    positivity

end ReferencePerturbation

end DifferentialGeometry.RicciFlow.Perelman.KappaSolutions

end

end
