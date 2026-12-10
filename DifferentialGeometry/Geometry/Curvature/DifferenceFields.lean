module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Geometry.Manifold.DerivationBundle
public import Mathlib.Geometry.Manifold.Metrizable
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.RingTheory.Derivation.Lie
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Curvature.RicciAction
public import DifferentialGeometry.Analysis.Multilinear.Basic
public import DifferentialGeometry.Geometry.Curvature.Metric.Relowering
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.MetricDifference
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.LowerTriNorm
public import DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.TraceBound
public import DifferentialGeometry.Geometry.Operator.Laplacian.Rough

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open _root_.Bundle DifferentialGeometry.Geometry.TensorField DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [SigmaCompactSpace M] [T2Space M]

section Carriers

def rmDiffLowAt (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 4 I x :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
      (I := I) g₁ (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) x -
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
      (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x

omit [SigmaCompactSpace M] [T2Space M] in
theorem rmDiffLowAt_apply (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (v : Fin 4 -> TangentSpace I x) :
    rmDiffLowAt (I := I) g₁ g₂ x v =
      metricRm04At (I := I) g₁ x v -
        DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
          (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x v :=
  Tensor0SSpace.sub_apply (I := I) 4 x _ _ v

omit [SigmaCompactSpace M] [T2Space M] in
theorem rmDiffLowAt_standard (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    rmDiffLowAt (I := I) g₁ g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) =
      metricRm13At (I := I) g₁ x
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g₁ x W))
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) X Y Z) -
        metricRm13At (I := I) g₂ x
          (DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.dualToCotangent (I := I) (DifferentialGeometry.Geometry.Metric.TensorInner.Fiber.MetricData.tangentFlatLinear (I := I) g₁ x W))
          (DifferentialGeometry.Geometry.Curvature.vec3 (I := I) X Y Z) := by
  have hsub : rmDiffLowAt (I := I) g₁ g₂ x
        (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) =
      DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
          (I := I) g₁ (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) -
        DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
          (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x
          (DifferentialGeometry.Geometry.Curvature.vec4 (I := I) X Y Z W) :=
    Tensor0SSpace.sub_apply (I := I) 4 x _ _ _
  rw [hsub,
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_eq_lower_riemannCurvatureAt
      (I := I) g₁ (metricCov (I := I) g₁) (metricCov_smooth (I := I) g₁) X Y Z W,
    DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At_eq_lower_riemannCurvatureAt
      (I := I) g₁ (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) X Y Z W]
  rfl

omit [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem rmDiffLowAt_self (g : SmoothRiemannianMetric I M) (x : M) :
    rmDiffLowAt (I := I) g g x = 0 :=
  sub_self _

end Carriers

section Norms

def rmDiffSq (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) : Real :=
  DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (rmDiffLowAt (I := I) g₁ g₂ x)

omit [SigmaCompactSpace M] [T2Space M] in
theorem rmDiffSq_def (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    rmDiffSq (I := I) g₁ g₂ x =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (rmDiffLowAt (I := I) g₁ g₂ x) := rfl

end Norms

section CurvatureDifferenceBound

variable [I.Boundaryless]

omit [SigmaCompactSpace M] in
theorem riemannCurvature04DiffSq_le (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    {BP : Real}
    (hP : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
      (CovariantDerivative.riemannCurvature04At (I := I) g₁
        (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x) ≤ BP) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
        (metricRm04At (I := I) g₁ x - metricRm04At (I := I) g₂ x) ≤
      2 * rmDiffSq (I := I) g₁ g₂ x +
        2 * (Module.finrank Real E : Real) ^ 6 * BP *
          metricDiffSq (I := I) g₁ g₂ x := by
  let A : TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x →L[Real] TangentSpace I x :=
    riemannOp (metricCov (I := I) g₂) x
  let P : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    CovariantDerivative.riemannCurvature04At (I := I) g₁
      (metricCov (I := I) g₂) (metricCov_smooth (I := I) g₂) x
  have hgap :
      lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A =
        P - metricRm04At (I := I) g₂ x := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    change Tensor0SSpace.eval
        (lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) v =
      Tensor0SSpace.eval (P - metricRm04At (I := I) g₂ x) v
    have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
      funext i
      fin_cases i <;> rfl
    have hmix := DifferentialGeometry.Geometry.Curvature.riemannCurvature04At_eq_inner (I := I) g₁ g₂ x (v 0) (v 1) (v 2) (v 3)
    change Tensor0SSpace.eval P
      (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) = _ at hmix
    have hmetric := metricRm04At_inner (I := I) g₂ x (v 0) (v 1) (v 2) (v 3)
    change Tensor0SSpace.eval (metricRm04At (I := I) g₂ x)
      (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) = _ at hmetric
    rw [hv, lowerTri_apply, Tensor0SSpace.eval_sub, hmix, hmetric]
    have hmetricDiff := metricDiffAt_apply (I := I) g₁ g₂ x
      (fun a : Fin 2 => if a = 0 then ((A (v 0)) (v 1)) (v 2) else v 3)
    change Tensor0SSpace.eval (metricDiffAt (I := I) g₁ g₂ x) _ = _ at hmetricDiff
    exact hmetricDiff
  have hsplit :
      metricRm04At (I := I) g₁ x - metricRm04At (I := I) g₂ x =
        rmDiffLowAt (I := I) g₁ g₂ x +
          lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A := by
    refine ContinuousMultilinearMap.ext fun v => ?_
    change Tensor0SSpace.eval
        (metricRm04At (I := I) g₁ x - metricRm04At (I := I) g₂ x) v =
      Tensor0SSpace.eval
        (rmDiffLowAt (I := I) g₁ g₂ x +
          lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) v
    have hdiff := rmDiffLowAt_apply (I := I) g₁ g₂ x v
    change Tensor0SSpace.eval (rmDiffLowAt (I := I) g₁ g₂ x) v =
      Tensor0SSpace.eval (metricRm04At (I := I) g₁ x) v -
        Tensor0SSpace.eval P v at hdiff
    rw [Tensor0SSpace.eval_sub, Tensor0SSpace.eval_add, hdiff]
    have hg := congrArg (fun T => Tensor0SSpace.eval T v) hgap
    simp only [Tensor0SSpace.eval_sub] at hg
    rw [hg]
    ring
  have hadd := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_add_le (I := I) g₁ x 4
    (rmDiffLowAt (I := I) g₁ g₂ x)
    (lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A)
  have hlow := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Algebra.normSq0S_lowerTri_le (I := I) g₁
    (metricDiffAt (I := I) g₁ g₂ x) A
  have hP' :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
          (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x) A) ≤ BP := by
    have heq :
        lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x) A = P := by
      refine ContinuousMultilinearMap.ext fun v => ?_
      change Tensor0SSpace.eval
          (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x) A) v =
        Tensor0SSpace.eval P v
      have hv : v = vec4 (I := I) (v 0) (v 1) (v 2) (v 3) := by
        funext i
        fin_cases i <;> rfl
      have hmix := DifferentialGeometry.Geometry.Curvature.riemannCurvature04At_eq_inner (I := I) g₁ g₂ x (v 0) (v 1) (v 2) (v 3)
      change Tensor0SSpace.eval P
        (vec4 (I := I) (v 0) (v 1) (v 2) (v 3)) = _ at hmix
      rw [hv, lowerTri_apply, hmix]
      have hmetric := MetricCompatibility.Tensor.metricTensorField_apply (I := I) g₁ x
        (fun a : Fin 2 => if a = 0 then ((A (v 0)) (v 1)) (v 2) else v 3)
      change Tensor0SSpace.eval (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x) _ = _ at hmetric
      exact hmetric
    rw [heq]
    exact hP
  have hmetric0 : 0 ≤ metricDiffSq (I := I) g₁ g₂ x := by
    rw [metricDiffSq_def]
    exact DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := I) g₁ x 2 _
  have hprod :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2 (metricDiffAt (I := I) g₁ g₂ x) *
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
            (lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x) A) ≤
        metricDiffSq (I := I) g₁ g₂ x * BP := by
    rw [metricDiffSq_def]
    exact mul_le_mul_of_nonneg_left hP' (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_nonneg (I := I) g₁ x 2 _)
  have hlow' :
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
          (lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) ≤
        (Module.finrank Real E : Real) ^ 6 *
          (metricDiffSq (I := I) g₁ g₂ x * BP) := by
    refine hlow.trans ?_
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  rw [hsplit]
  calc
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
        (rmDiffLowAt (I := I) g₁ g₂ x +
          lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A)
        ≤ 2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (rmDiffLowAt (I := I) g₁ g₂ x) +
          2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
            (lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) := hadd
    _ ≤ 2 * rmDiffSq (I := I) g₁ g₂ x +
          2 * ((Module.finrank Real E : Real) ^ 6 *
            (BP * metricDiffSq (I := I) g₁ g₂ x)) := by
      rw [rmDiffSq_def]
      have hscaled :
          2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
              (lowerTri (I := I) (metricDiffAt (I := I) g₁ g₂ x) A) ≤
            2 * ((Module.finrank Real E : Real) ^ 6 *
              (BP * metricDiffSq (I := I) g₁ g₂ x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine hlow'.trans ?_
        rw [mul_comm BP (metricDiffSq (I := I) g₁ g₂ x)]
      linarith
    _ = 2 * rmDiffSq (I := I) g₁ g₂ x +
          2 * (Module.finrank Real E : Real) ^ 6 * BP *
            metricDiffSq (I := I) g₁ g₂ x := by ring

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
theorem ricciDiffSq_le (g₁ g₂ : SmoothRiemannianMetric I M) (x : M)
    (V : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x) {B : Real}
    (htr : metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x =
      metricTraceFirstTwo0STensor (I := I) g₁ V)
    (hV : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 V ≤
      rmDiffSq (I := I) g₁ g₂ x + B * metricDiffSq (I := I) g₁ g₂ x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2
        (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x) ≤
      (Module.finrank Real E : Real) ^ 4 *
        (rmDiffSq (I := I) g₁ g₂ x + B * metricDiffSq (I := I) g₁ g₂ x) := by
  rw [htr]
  refine (traceNormSq_le (I := I) (s := 2) g₁ x V).trans ?_
  exact mul_le_mul_of_nonneg_left hV (by positivity)

omit [SigmaCompactSpace M] in
theorem ricciDriftSq_le (g₁ g₂ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
        (ricciDrift (I := I) g₁ x - ricciDrift (I := I) g₂ x) ≤
      32 * (Module.finrank Real E : Real) ^ 6 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2
            (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x) *
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (metricRm04At (I := I) g₁ x) +
        DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2 (metricRicciAt (I := I) g₂ x) *
          rmDiffSq (I := I) g₁ g₂ x) := by
  let U : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowerTri (I := I)
      (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x)
      (riemannOp (metricCov (I := I) g₁) x)
  let V : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
    lowerTri (I := I) (metricRicciAt (I := I) g₂ x)
      (riemannOp (metricCov (I := I) g₁) x - riemannOp (metricCov (I := I) g₂) x)
  have hU0 := normSq0S_lowerTri_le (I := I) g₁
    (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x)
    (riemannOp (metricCov (I := I) g₁) x)
  have hzero : ∀ (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x →L[Real] TangentSpace I x),
      lowerTri (I := I) (0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) A = 0 := by
    intro A
    refine tensor0SSpace_ext (𝕜 := Real) 4 x fun v => ?_
    change Tensor0SSpace.eval
      (lowerTri (I := I) (0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) A) v =
        Tensor0SSpace.eval
          (0 : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x) v
    rw [lowerTri_apply]
    simp
  have hVeq : rmDiffLowAt (I := I) g₁ g₂ x =
      lowerTri (I := I) (MetricCompatibility.Tensor.metricTensorField (I := I) g₁ x)
        (riemannOp (metricCov (I := I) g₁) x - riemannOp (metricCov (I := I) g₂) x) := by
    rw [rmDiffLowAt, ← lowerTri_riemannOp_eq_riemannCurvature04At (I := I) g₁ g₁ x,
      ← lowerTri_riemannOp_eq_riemannCurvature04At (I := I) g₁ g₂ x,
      DifferentialGeometry.Analysis.lowerTri_sub, sub_self, hzero, zero_add]
  have hV0 := normSq0S_lowerTri_le (I := I) g₁
    (metricRicciAt (I := I) g₂ x)
    (riemannOp (metricCov (I := I) g₁) x - riemannOp (metricCov (I := I) g₂) x)
  rw [← hVeq, ← rmDiffSq_def] at hV0
  have hU : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (driftSlots (I := I) U) ≤
      16 * (Module.finrank Real E : Real) ^ 6 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2
            (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x) *
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (metricRm04At (I := I) g₁ x)) := by
    refine (driftSlotsSq_le (I := I) g₁ U).trans ?_
    rw [lowerTri_riemannOp_self_eq_metricRm04At] at hU0
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hU0 (by norm_num : (0 : Real) ≤ 16)
  have hV : DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (driftSlots (I := I) V) ≤
      16 * (Module.finrank Real E : Real) ^ 6 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2 (metricRicciAt (I := I) g₂ x) *
          rmDiffSq (I := I) g₁ g₂ x) := by
    refine (driftSlotsSq_le (I := I) g₁ V).trans ?_
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left hV0 (by norm_num : (0 : Real) ≤ 16)
  have hdrift : ricciDrift (I := I) g₁ x - ricciDrift (I := I) g₂ x =
      driftSlots (I := I) U + driftSlots (I := I) V := by
    rw [ricciDrift, ricciDrift, driftSlots_sub,
      DifferentialGeometry.Analysis.lowerTri_sub, driftSlots_add]
  have houter := DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S_add_le (I := I) g₁ x 4
    (driftSlots (I := I) U) (driftSlots (I := I) V)
  rw [hdrift]
  change DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
      (driftSlots (I := I) U + driftSlots (I := I) V) ≤ _
  calc
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4
        (driftSlots (I := I) U + driftSlots (I := I) V) ≤
      2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (driftSlots (I := I) U) +
        2 * DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (driftSlots (I := I) V) := houter
    _ ≤
      2 * (16 * (Module.finrank Real E : Real) ^ 6 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2
            (metricRicciAt (I := I) g₁ x - metricRicciAt (I := I) g₂ x) *
          DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 4 (metricRm04At (I := I) g₁ x))) +
      2 * (16 * (Module.finrank Real E : Real) ^ 6 *
        (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) g₁ x 2 (metricRicciAt (I := I) g₂ x) *
          rmDiffSq (I := I) g₁ g₂ x)) := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hU (by norm_num))
          (mul_le_mul_of_nonneg_left hV (by norm_num))
    _ = _ := by ring


end CurvatureDifferenceBound

end DifferentialGeometry.Geometry.Curvature

end
