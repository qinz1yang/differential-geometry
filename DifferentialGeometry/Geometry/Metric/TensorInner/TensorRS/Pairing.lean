module

public import DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor.Lowering
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricIneq
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Inner

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS

open DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

noncomputable def unitZeroSec :
    Cₛ^∞⟮I; Tensor0SModel 0 ℝ E, (fun y : M => Tensor0SSpace 0 I y)⟯ :=
  ⟨fun _ : M => Tensor0SSpace.ofModel
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)),
    Connection.contMDiff_unitZeroSection (I := I) (M := M)⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] in
@[simp] lemma unitZeroSec_apply (y : M) :
    unitZeroSec (I := I) (M := M) y =
      Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) := rfl

end DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS

namespace DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS

open _root_.Bundle Manifold
open DifferentialGeometry.Geometry.TensorField
open scoped Manifold ContDiff BigOperators

open DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]
variable [CompactSpace M] [I.Boundaryless]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem lowerAllUpperIndices_zero (g : SmoothRiemannianMetric I M) (s : Nat) (x : M)
    (W : TensorRSSpace 0 s I x) (w : Fin (0 + s) → TangentSpace I x) :
    PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 0 s x (TensorRSSpace.toModel W)
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (w i)) =
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from W)
        (unitZeroSec (I := I) (M := M) x) (fun j : Fin s => w (Fin.natAdd 0 j)) := by
  rw [PointwiseInner.lowerAllUpperIndices_apply, separableFormAt_zero]
  rw [show (ContinuousMultilinearMap.constOfIsEmpty Real (fun _ : Fin 0 => E) (1 : Real)) =
      Tensor0SSpace.toModel (unitZeroSec (I := I) (M := M) x) from rfl]
  rw [← toModel_tensorRS_apply (I := I) (M := M) 0 s x W (unitZeroSec (I := I) (M := M) x)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
private theorem tensorInnerPointwise_self_eq_normSq0S
    (g : SmoothRiemannianMetric I M) (s : Nat) (x : M)
    (W : TensorRSSpace 0 s I x) :
    PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel W) (TensorRSSpace.toModel W) =
      FiberMetric.normSq0S (I := I) g x s
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from W)
          (unitZeroSec (I := I) (M := M) x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) g x
  rw [show PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel W) (TensorRSSpace.toModel W) =
      PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (0 + s) g x
        (PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 0 s x (TensorRSSpace.toModel W))
        (PointwiseInner.lowerAllUpperIndices (I := I) (M := M) g 0 s x (TensorRSSpace.toModel W)) from rfl]
  rw [FiberNorm.tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) g x (0 + s)
    basis hON _ _]
  rw [Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) g x s basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) g basis hON) _]
  symm
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (Nat.zero_add s).symm) (Equiv.refl _)) _ _ ?_
  intro slots
  rw [Coordinates.component0S_apply]
  rw [lowerAllUpperIndices_zero (I := I) g s x W]
  rw [sq]
  congr 1 <;>
    (congr 1; funext a;
     simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq];
     congr 1;
     apply Fin.ext;
     simp)

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [CompactSpace M] [I.Boundaryless] in
theorem tensorInnerPointwise_eq_inner0S (g : SmoothRiemannianMetric I M) (s : Nat) (x : M)
    (W₁ W₂ : TensorRSSpace 0 s I x) :
    PointwiseInner.tensorInnerPointwise (I := I) (M := M) g 0 s x
        (TensorRSSpace.toModel W₁) (TensorRSSpace.toModel W₂) =
      FiberMetric.inner0S (I := I) g x s
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from W₁)
          (unitZeroSec (I := I) (M := M) x))
        ((show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from W₂)
          (unitZeroSec (I := I) (M := M) x)) := by
  have hunit :
      (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from W₁ + W₂)
          (unitZeroSec (I := I) (M := M) x) =
        (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from W₁)
            (unitZeroSec (I := I) (M := M) x) +
          (show Tensor0SSpace 0 I x →L[Real] Tensor0SSpace s I x from W₂)
            (unitZeroSec (I := I) (M := M) x) := rfl
  have h := tensorInnerPointwise_self_eq_normSq0S (I := I) g s x (W₁ + W₂)
  rw [TensorRSSpace.toModel_add, hunit, FiberMetric.normSq0S_add,
    PointwiseInner.tensorInnerPointwise_add_left, PointwiseInner.tensorInnerPointwise_add_right,
    PointwiseInner.tensorInnerPointwise_add_right,
    tensorInnerPointwise_self_eq_normSq0S (I := I) g s x W₁,
    tensorInnerPointwise_self_eq_normSq0S (I := I) g s x W₂,
    PointwiseInner.tensorInnerPointwise_symm (I := I) (M := M) g 0 s x
      (TensorRSSpace.toModel W₂) (TensorRSSpace.toModel W₁)] at h
  linarith

end DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS
