module

public import DifferentialGeometry.Analysis.Parabolic.MaximalRegularity.Operator.Equation
public import DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Basic.FractionalPower
public import DifferentialGeometry.Geometry.Connection.Laplacian.RankZero
public import DifferentialGeometry.Geometry.Operator.Laplacian.LeviCivitaIdentification
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Equivalence
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.InnerProductSpace.Completion
import all Mathlib.Analysis.Normed.Group.Completion
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.Real.Star
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative

@[expose] public section

open DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Sobolev.TensorHilbert.Hilbert.SmoothCcTensorHs
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

noncomputable def scalarScaleLap (g : SmoothRiemannianMetric I M) :
    Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2 →L[ℝ]
      Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 0 :=
  (tensorScaleLaplacian (I := I) (M := M)
    (g := g) (r := 0) (s := 0) 0).comp
      (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0)
        (by norm_num : (2 : ℝ) = 0 + 2)).toContinuousLinearEquiv.toContinuousLinearMap

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem scalarScaleLap_coeff
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (i : Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx
      (I := I) (M := M) g 0 0) :
    (scalarScaleLap (I := I) (M := M) g v).coeff i =
      -Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i * v.coeff i := by
  simp only [scalarScaleLap, ContinuousLinearMap.comp_apply,
    tensorScaleLaplacian_coeff]
  change -Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i *
      (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0) _ v).coeff i =
    -Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.TensorEigenIdx.lambda (I := I) (M := M) i * v.coeff i
  rw [Tensor.SobolevScale.TensorHs.castEquiv_coeff]

omit [BoundarylessManifold I M] in
theorem tensorScaleLaplacian_apply_ccTensorToHs
    (g : SmoothRiemannianMetric I M)
    (m : ℝ) (S : SmoothCcTensor g 0 0) :
    tensorScaleLaplacian (I := I) (M := M)
        (g := g) (r := 0) (s := 0) m
        (TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 (m + 2) S) =
      TensorHilbert.CovariantJet.ccTensorToHs (I := I) (M := M) g 0 m
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S) := by
  refine Tensor.SobolevScale.TensorHs.ext ?_
  funext i
  rw [tensorScaleLaplacian_coeff, TensorHilbert.CovariantJet.ccTensorToHs_coeff,
    TensorHilbert.CovariantJet.ccTensorToHs_coeff,
    rawLap_coeff (I := I) (M := M) g 0
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0) S i]

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
theorem rawLap_cc_scalar
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0) (x : M) :
    TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S).toSection x =
      DifferentialGeometry.Geometry.Operator.ΔG (I := I) g ⟨_, (TensorRSField.scalar0_smooth
          (n := (∞ : WithTop ℕ∞)) S.toSection)⟩ x := by
  let f := TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection
  let hf := TensorRSField.scalar0_smooth
    (n := (∞ : WithTop ℕ∞)) S.toSection
  have hraw := rawLap_scalar (I := I) (M := M) g hf x
  have hlift :
      (Tensor0SField.fromScalarField (∞ : WithTop ℕ∞) f hf).toTensorRSField
          (∞ : WithTop ℕ∞) = S.toSection := by
    simpa only [f, hf] using
      (TensorRSField.lift_scalar0
        (n := (∞ : WithTop ℕ∞)) S.toSection)
  rw [hlift] at hraw
  change (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
      ((DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S).toSection x
        (Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M) (∞ : WithTop ℕ∞) x)) = _
  rw [DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth_toSection_apply (I := I) (M := M) g 0 0 S x,
    hraw, DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toRS0_apply]
  have hone : (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
      (Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
        (I := I) (M := M) (∞ : WithTop ℕ∞) x) = 1 := by
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.evalScalar_apply]
    exact Tensor0SField.one0_apply (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (∞ : WithTop ℕ∞) x Fin.elim0
  rw [hone, one_smul]
  change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
        (laplacian (I := I) (leviCivitaConnection (I := I) g) g f x)) = _
  have hlap := DifferentialGeometry.Geometry.Operator.laplacian_levi_eq
    (I := I) g hf x
  rw [ContinuousLinearEquiv.apply_symm_apply, hlap]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem norm_scalarLap_le
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2) :
    ‖scalarScaleLap (I := I) (M := M) g v‖ ≤ ‖v‖ := by
  change ‖scaleLaplacianFun (I := I) (M := M)
      (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0) _ v)‖ ≤ ‖v‖
  calc
    _ ≤ ‖Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
        (g := g) (r := 0) (s := 0) _ v‖ :=
      norm_scaleLaplacianFun_le (I := I) (M := M) _
    _ = ‖v‖ := (Tensor.SobolevScale.TensorHs.castEquiv (I := I) (M := M)
      (g := g) (r := 0) (s := 0) _).norm_map v

noncomputable def reprScalar0
    {g : SmoothRiemannianMetric I M}
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) : M → ℝ :=
  TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞))
    (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection

omit [BoundarylessManifold I M] in
theorem reprScalar0_smooth
    {g : SmoothRiemannianMetric I M}
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ContMDiff I 𝓘(ℝ) ∞ (reprScalar0 (I := I) (M := M) v hv) :=
  TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞))
    (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection

omit [BoundarylessManifold I M] in
theorem repr_eq_lift
    {g : SmoothRiemannianMetric I M}
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    (Tensor0SField.fromScalarField ∞
      (reprScalar0 (I := I) (M := M) v hv)
      (reprScalar0_smooth (I := I) (M := M) v hv)).toTensorRSField ∞ =
        (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection := by
  simpa [reprScalar0] using
    (TensorRSField.lift_scalar0 (n := (∞ : WithTop ℕ∞))
      (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection)

omit [BoundarylessManifold I M] in
theorem grad_repr_apply
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) (x : M)
    (X : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x from
          (CovariantGradient.iteratedCovGrad (I := I) (M := M) g 0 0 1
            (tensorHsSmoothRepr (I := I) (M := M) v hv)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (fun _ : Fin 1 => X) =
      duSec (I := I) (reprScalar0 (I := I) (M := M) v hv)
        (reprScalar0_smooth (I := I) (M := M) v hv) x
        (fun _ : Fin 1 => X) := by
  let A : Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Tensor0SField.fromScalarField ∞
      (reprScalar0 (I := I) (M := M) v hv)
      (reprScalar0_smooth (I := I) (M := M) v hv)
  have hunit (y : M) :
      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) = 1 := by
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.evalScalar_apply, DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  have hsection :
      (fun y : M =>
        (show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I y from
          (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection y)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
        fun y : M => A y := by
    funext y
    rw [← repr_eq_lift (I := I) (M := M) v hv,
      Tensor0SField.toRS0_apply, hunit, one_smul]
  have hscalar :
      DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M (fun y : M => A y) =
        reprScalar0 (I := I) (M := M) v hv := by
    funext y
    rw [DifferentialGeometry.Geometry.Connection.Realization.scalarFn_eq_apply_zero]
    change Tensor0SField.toScalarField ∞ A y =
      reprScalar0 (I := I) (M := M) v hv y
    exact congrFun (Tensor0SField.toScalarField_fromScalarField ∞
      (reprScalar0 (I := I) (M := M) v hv)
      (reprScalar0_smooth (I := I) (M := M) v hv)) y
  rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
  rw [CovariantGradient.covGrad_toSection_apply_natural (I := I) (M := M) g 0 0
    (tensorHsSmoothRepr (I := I) (M := M) v hv) x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun _ : Fin 1 => X)]
  rw [CovariantGradient.tensorCovDerivAt_def,
    covDeriv_unit_eval_eq, hsection,
    TensorNabla.Tensor0S.tensor0SCovariantDerivative_apply_zero, hscalar,
    duSec_apply, differential1FormFun_apply_eq_mvfderiv]
  change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
        (mvfderiv (I := I)
          (reprScalar0 (I := I) (M := M) v hv) x X)) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [BoundarylessManifold I M] in
theorem grad2_repr_diag
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite)
    (B : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) (x : M) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
        ((show DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x →L[ℝ] DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 2 I x from
          (CovariantGradient.iteratedCovGrad (I := I) (M := M) g 0 0 2
            (tensorHsSmoothRepr (I := I) (M := M) v hv)).toSection x)
          (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x))
        (vec2 (I := I) (B x) (B x)) =
      hessianSec (I := I) (leviCivitaConnection (I := I) g)
        (by
          exact
            (leviCivitaConnection_contMDiffCovariantDerivativeLocally
              (I := I) (M := M) g))
        (reprScalar0 (I := I) (M := M) v hv)
        (reprScalar0_smooth (I := I) (M := M) v hv) x
        (vec2 (I := I) (B x) (B x)) := by
  let hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnection (I := I) g) ∞ := by
    exact
      (leviCivitaConnection_contMDiffCovariantDerivativeLocally
        (I := I) (M := M) g)
  let m0 : Fin 0 → TangentSpace I x := fun i => Fin.elim0 i
  have hslots :
      Fin.cons (B x) (Fin.cons (B x) m0) =
        vec2 (I := I) (B x) (B x) := by
    funext i
    fin_cases i <;> rfl
  have hiter :
      CovariantGradient.iteratedCovGrad (I := I) (M := M) g 0 0 2
          (tensorHsSmoothRepr (I := I) (M := M) v hv) =
        CovariantGradient.covGrad (I := I) (M := M) g 0 1
          (CovariantGradient.covGrad (I := I) (M := M) g 0 0
            (tensorHsSmoothRepr (I := I) (M := M) v hv)) := by
    rw [CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_succ, CovariantGradient.iteratedCovGrad_zero]
  have hbridge :=
    tensorSecondCovDeriv_eq_covGrad_succ_twoSlotEval
      (I := I) (M := M) g 0
      (tensorHsSmoothRepr (I := I) (M := M) v hv)
      (X := fun y => B y) (Y := fun y => B y)
      B.contMDiff B.contMDiff x m0
  rw [hiter, ← hslots]
  rw [hbridge]
  have hrepr : (fun y : M =>
        (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection y) =
      fun y : M =>
        (Tensor0SField.fromScalarField ∞
          (reprScalar0 (I := I) (M := M) v hv)
          (reprScalar0_smooth (I := I) (M := M) v hv)).toTensorRSField ∞ y := by
    funext y
    exact congrArg (fun T => T y)
      (repr_eq_lift (I := I) (M := M) v hv).symm
  rw [hrepr]
  rw [tensorSecondCovDeriv_def,
    secondRS_scalar (I := I) (M := M) g hcov
      (reprScalar0_smooth (I := I) (M := M) v hv) B x]
  rw [hslots]
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toRS0_apply]
  have hunit :
      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) = 1 := by
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.evalScalar_apply, DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  rw [hunit, one_smul]
  change DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x
      ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
        (hessianSec (I := I) (leviCivitaConnection (I := I) g) hcov
          (reprScalar0 (I := I) (M := M) v hv)
          (reprScalar0_smooth (I := I) (M := M) v hv) x
          (vec2 (I := I) (B x) (B x)))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]

omit [BoundarylessManifold I M] in
theorem rawLap_repr_scalar
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) (x : M) :
    rawTensorConnLap (I := I) g 0 0
        (tensorHsSmoothRepr (I := I) (M := M) v hv).toSection x =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.toTensorRSSpace
        ((DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.tensor0Iso I M x).symm
          (laplacian (I := I) (leviCivitaConnection (I := I) g) g
            (reprScalar0 (I := I) (M := M) v hv) x)) := by
  rw [← repr_eq_lift (I := I) (M := M) v hv]
  exact rawLap_scalar (I := I) (M := M) g
    (reprScalar0_smooth (I := I) (M := M) v hv) x

omit [BoundarylessManifold I M] in
theorem rawLap_repr_toL2
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0
          (tensorHsSmoothRepr (I := I) (M := M) v hv)) =
      Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M)
        (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
        (show (0 : ℝ) ≤ 0 by norm_num)
        (scalarScaleLap (I := I) (M := M) g v) := by
  let hc := tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0
  apply (Tensor.Spectrum.tensorResolventHilbertEigenbasisSigma (I := I) (M := M) hc).repr.injective
  ext i
  change Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
      (SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0
          (tensorHsSmoothRepr (I := I) (M := M) v hv))) i =
    Tensor.SobolevScale.tensorL2Coeff (I := I) (M := M) hc
      (Tensor.SobolevScale.tensorHsToL2 (I := I) (M := M) hc
        (show (0 : ℝ) ≤ 0 by norm_num)
        (scalarScaleLap (I := I) (M := M) g v)) i
  rw [rawLap_coeff (I := I) (M := M) g 0 hc
      (tensorHsSmoothRepr (I := I) (M := M) v hv) i]
  have hrepr := tensorHsSmoothRepr_toL2 (I := I) (M := M)
    (show (0 : ℝ) ≤ 2 by norm_num) v hv
  rw [SmoothCcTensor.toL2_apply, hrepr, Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff,
    Tensor.SobolevScale.tensorHsToL2_tensorL2Coeff, scalarScaleLap_coeff]

omit [BoundarylessManifold I M] in
theorem rawLap_repr_norm
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ‖SmoothCcTensor.toL2
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0
          (tensorHsSmoothRepr (I := I) (M := M) v hv))‖ ≤ ‖v‖ := by
  rw [rawLap_repr_toL2 (I := I) (M := M) g v hv,
    Tensor.SobolevScale.tensorHsToL2_apply]
  exact (Tensor.SobolevScale.TensorHs.norm_toL2Fun_ofCompact_le (I := I) (M := M)
    (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
    (show (0 : ℝ) ≤ 0 by norm_num)
    (scalarScaleLap (I := I) (M := M) g v)).trans
      (norm_scalarLap_le (I := I) (M := M) g v)

omit [BoundarylessManifold I M] in
theorem grad_repr_norm
    (g : SmoothRiemannianMetric I M)
    (v : Tensor.SobolevScale.TensorHs (I := I) (M := M) g 0 0 2)
    (hv : (Function.support v.coeff).Finite) :
    ‖SmoothCcTensor.toL2
        (CovariantGradient.covGrad (I := I) (M := M) g 0 0
          (tensorHsSmoothRepr (I := I) (M := M) v hv))‖ ≤ ‖v‖ := by
  let S : SmoothCcTensor g 0 0 :=
    tensorHsSmoothRepr (I := I) (M := M) v hv
  rw [SmoothCcTensor.norm_toL2]
  have hgreen :
      ‖CovariantGradient.covGrad (I := I) (M := M) g 0 0 S‖ ^ 2 ≤
        ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S‖ * ‖S‖ := by
    rw [SmoothCcTensor.norm_def (I := I) (M := M)
        (CovariantGradient.covGrad (I := I) (M := M) g 0 0 S),
      SmoothCcTensor.norm_def (I := I) (M := M)
        (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S),
      SmoothCcTensor.norm_def (I := I) (M := M) S]
    exact covGrad_l2NormSq_le_rawConnLap_mul_self_covariantTensor
      (I := I) (M := M) g 0 S
  have hLap : ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S‖ ≤ ‖v‖ := by
    rw [← SmoothCcTensor.norm_toL2]
    simpa [S] using rawLap_repr_norm (I := I) (M := M) g v hv
  have hS : ‖S‖ ≤ ‖v‖ := by
    rw [← SmoothCcTensor.norm_toL2]
    change ‖SmoothCcTensor.toL2
      (tensorHsSmoothRepr (I := I) (M := M) v hv)‖ ≤ ‖v‖
    rw [SmoothCcTensor.toL2_apply,
      tensorHsSmoothRepr_toL2 (I := I) (M := M)
        (show (0 : ℝ) ≤ 2 by norm_num) v hv,
      Tensor.SobolevScale.tensorHsToL2_apply]
    exact Tensor.SobolevScale.TensorHs.norm_toL2Fun_ofCompact_le (I := I) (M := M)
      (tensorResolventL2_isCompactOperator (I := I) (M := M) g 0 0)
      (show (0 : ℝ) ≤ 2 by norm_num) v
  have hprod :
      ‖DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g 0 0 S‖ * ‖S‖ ≤ ‖v‖ ^ 2 := by
    calc
      _ ≤ ‖v‖ * ‖v‖ :=
        mul_le_mul hLap hS (norm_nonneg S) (norm_nonneg v)
      _ = ‖v‖ ^ 2 := by ring
  nlinarith [le_trans hgreen hprod,
    norm_nonneg (CovariantGradient.covGrad (I := I) (M := M) g 0 0 S), norm_nonneg v]

end Spectral
end Analysis
end DifferentialGeometry

end
