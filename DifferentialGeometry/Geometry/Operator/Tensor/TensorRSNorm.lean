module

public import DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.MetricPerturbation
public import DifferentialGeometry.Geometry.Connection.ChartTensorNabla.Agreement.Nabla0SFunAgreement
public import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Arity
public import DifferentialGeometry.Geometry.TensorField.Mixed.Fiber
import all DifferentialGeometry.Geometry.TensorField.Mixed.CovariantTwoTensor
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Defs
import all Mathlib.Topology.Algebra.MulAction
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Analysis.Integration.L2.Tensor.InverseMetricSlotCoefficient

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ResidualCoefficient
open DifferentialGeometry.Geometry.TensorField.Mixed
open DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

namespace DifferentialGeometry.Geometry.Operator.Tensor


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

local instance tensorRSNormedAddCommGroupOfRiemannianBundle
    (r s : ℕ) [Bundle.RiemannianBundle (fun y : M => TensorRSSpace r s I y)] (x : M) :
    NormedAddCommGroup (TensorRSSpace r s I x) :=
  Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
    (E := fun y : M => TensorRSSpace r s I y) x

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
private lemma iterCovGrad_unit_eq_iterCov
    (h gBase : SmoothRiemannianMetric I M) (j : ℕ) :
    (fun x : M => (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace (2 + j) I x from
        (CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 j
          (metricCcTensor (I := I) (M := M) gBase h)).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) =
      (fun x : M => iterCov (I := I) gBase 2
        (MetricCompatibility.Tensor.metricTensorField (I := I) h) j x) := by
  induction j with
  | zero =>
    funext x
    change (metricCcTensor (I := I) (M := M) gBase h).toSection x
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      MetricCompatibility.Tensor.metricTensorField (I := I) h x
    have h1 :
        (metricCcTensor (I := I) (M := M) gBase h).toSection x
            (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
          metricCcTensorFib (I := I) h x := by
      rw [show (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x : Tensor0SSpace 0 I x) =
          ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ) from rfl,
        ← ccTensorMultilinear_apply (I := I) gBase
          (metricCcTensor (I := I) (M := M) gBase h) x]
      let _ := TensorField.tensor0SBundleTopology
        (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
      unfold ccTensorMultilinear metricCcTensor
      unfold MixedSection.toMultilinearSection MixedSection.fromMultilinearSection
      change
        (MixedSection.eval₀ (𝕜 := ℝ) (F := E)
          (E := (TangentSpace I : M → Type _)) x).smulRight
            (metricCcTensorFib (I := I) h x)
            (ContinuousMultilinearMap.constOfIsEmpty ℝ
              (fun _ : Fin 0 => TangentSpace I x) 1) =
          metricCcTensorFib (I := I) h x
      rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
        ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
    rw [h1]
    ext m
    rw [metricCcTensorFib_apply, MetricCompatibility.Tensor.metricTensorField_apply]
  | succ j ih =>
    funext x
    set Tj : SmoothCcTensor gBase 0 (2 + j) :=
      CovariantGradient.iteratedCovGrad (I := I) gBase 0 2 j
        (metricCcTensor (I := I) (M := M) gBase h) with hTj
    change (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace ((2 + j) + 1) I x from
        (CovariantGradient.covGrad (I := I) (M := M) gBase 0 (2 + j) Tj).toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) =
      iterCov (I := I) gBase 2 (MetricCompatibility.Tensor.metricTensorField (I := I) h) (j + 1) x
    apply TensorField.tensor0SSpace_ext (I := I) (2 + j + 1) x
    intro v
    change Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace ((2 + j) + 1) I x from
          (CovariantGradient.covGrad (I := I) (M := M) gBase 0 (2 + j) Tj).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) v =
      Tensor0SSpace.eval
        (iterCov (I := I) gBase 2
          (MetricCompatibility.Tensor.metricTensorField (I := I) h) (j + 1) x) v
    obtain ⟨X, hXx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
      (F := E) (V := (TangentSpace I : M → Type _)) x (v 0)
    have hcons : v = Fin.cons (v 0) (Matrix.vecTail v) := by
      funext i
      refine Fin.cases ?_ ?_ i
      · simp
      · intro k; simp [Matrix.vecTail]
    rw [covGrad_apply_unit_eval (I := I) (M := M) gBase (2 + j) Tj x v]
    rw [CovariantGradient.tensorCovDerivAt_def (I := I) (M := M) gBase 0 (2 + j) Tj x
      (tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0)),
      ContinuousLinearEquiv.symm_apply_apply]
    rw [covDeriv_unit_eval_eq (I := I) (M := M) gBase (2 + j) (Tj.toSection) x (v 0)]
    rw [ih]
    rw [← hXx]
    rw [← nabla0SFun_eq_tensor0SCovariantDerivative (I := I) gBase (2 + j) X
      (iterCov (I := I) gBase 2 (MetricCompatibility.Tensor.metricTensorField (I := I) h) j) x]
    rw [iterCov_succ, covStep_apply]
    have hcons2 : v = Fin.cons (X x) (Matrix.vecTail v) := by rw [hXx]; exact hcons
    conv_rhs => rw [hcons2]
    rw [TensorNabla.Iterated.totalNabla0SFun_eval_section (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (2 + j) (leviCivitaConnection (I := I) gBase) X
      (iterCov (I := I) gBase 2 (MetricCompatibility.Tensor.metricTensorField (I := I) h) j) x
      (Matrix.vecTail v)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] in
private lemma lowerAllUpper_zero_eq_unit
    (gBase : SmoothRiemannianMetric I M) (s : ℕ) (x : M)
    (W : SmoothCcTensor gBase 0 s) (w : Fin (0 + s) → TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) gBase 0 s x
        (TensorRSSpace.toModel
          (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x))
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (w i)) =
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun j : Fin s => w (Fin.natAdd 0 j)) := by
  rw [DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices_apply, separableFormAt_zero]
  rw [show (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) =
      Tensor0SSpace.toModel (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) from rfl]
  rw [← toModel_tensorRS_apply (I := I) (M := M) 0 s x (W.toSection x)
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] in
lemma riemannianFiberNormSq_eq_normSq0S_unit
    (gBase : SmoothRiemannianMetric I M) (s : ℕ) (x : M) (W : SmoothCcTensor gBase 0 s) :
    DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq (I := I) (M := M) gBase 0 s x (W.toSection x) =
      DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gBase x s
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace s I x from W.toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) := by
  classical
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gBase x
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.riemannianFiberNormSq_eq_tensorInnerPointwise (I := I) (M := M) gBase 0 s x
    (W.toSection x)]
  rw [show DifferentialGeometry.Geometry.Metric.PointwiseInner.tensorInnerPointwise (I := I) (M := M) gBase 0 s x
        (TensorRSSpace.toModel (W.toSection x)) (TensorRSSpace.toModel (W.toSection x)) =
      DifferentialGeometry.Geometry.Metric.PointwiseInner.covariantTensorInnerPointwise (I := I) (M := M) (0 + s) gBase x
        (DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) gBase 0 s x
          (TensorRSSpace.toModel (W.toSection x)))
        (DifferentialGeometry.Geometry.Metric.PointwiseInner.lowerAllUpperIndices (I := I) (M := M) gBase 0 s x
          (TensorRSSpace.toModel (W.toSection x))) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.tensorInnerPointwise_0s_eq_diag_sum_orthoFrame (I := I) (M := M) gBase x (0 + s)
    basis hON _ _]
  rw [DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.normSq0S_identity_eq_sum_sq (I := I) gBase x s basis
    (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) gBase basis hON) _]
  symm
  refine Fintype.sum_equiv
    (Equiv.arrowCongr (finCongr (Nat.zero_add s).symm)
      (finCongr (show Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E from by
        with_unfolding_all rfl))) _ _ ?_
  intro slots
  rw [Coordinates.component0S_apply]
  rw [lowerAllUpper_zero_eq_unit (I := I) gBase s x W]
  rw [sq]
  congr 1 <;>
    (congr 1; funext a;
     simp only [Equiv.arrowCongr_apply, Function.comp_apply];
     congr 1;
     apply Fin.ext;
     simp)

omit [NeZero (Module.finrank ℝ E)] in
attribute [-instance] TensorField.tensorRSSpaceNormedAddCommGroup
  TensorField.tensorRSSpaceNormedSpace
  Bundle.continuousMultilinearMap.mixedInstNormedAddCommGroup
  Bundle.continuousMultilinearMap.mixedInstNormedSpace in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem normBridge (h gBase : SmoothRiemannianMetric I M) (j : ℕ) (x : M) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
      DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + j)
    ‖((CovariantGradient.iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase h)).toSection x :
        TensorRSSpace 0 (2 + j) I x)‖ =
      Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gBase x (j + 2)
        (metricCovDeriv (I := I) h gBase j x)) := by
  classical
  let : Bundle.RiemannianBundle (fun b : M => TensorRSSpace 0 (2 + j) I b) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.tensorRSRiemannianBundle (I := I) (M := M) gBase 0 (2 + j)
  obtain ⟨basis, hON⟩ := DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.exists_orthonormal_basis (I := I) gBase x
  have hinv : DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.MetricInverseInBasis (I := I) gBase x basis
      (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric
        (Idx := Fin (Module.finrank Real (TangentSpace I x)))) :=
    DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.metricInverseInBasis_of_orthonormal (I := I) gBase basis hON
  rw [Analysis.Integration.L2.Tensor.norm_toSection_eq_sqrt_riemannianFiberNormSq (I := I) (M := M) gBase 0 (2 + j) x
    (CovariantGradient.iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase h))]
  rw [riemannianFiberNormSq_eq_normSq0S_unit (I := I) gBase (2 + j) x
    (CovariantGradient.iteratedCovGrad gBase 0 2 j (metricCcTensor (I := I) (M := M) gBase h))]
  have hiter := congrFun (iterCovGrad_unit_eq_iterCov (I := I) h gBase j) x
  rw [hiter]
  rw [show Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S (I := I) gBase x (j + 2)
        (metricCovDeriv (I := I) h gBase j x)) =
      Bounds.metricCovDerivNorm (I := I) j h gBase x from rfl]
  rw [DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.metricCovDerivNorm_eq_iterCov (I := I) h gBase j basis hinv]


end DifferentialGeometry.Geometry.Operator.Tensor
