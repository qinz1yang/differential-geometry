module

public import DifferentialGeometry.Geometry.Metric.Contraction.CometricDoubleTrace
public import DifferentialGeometry.Geometry.Connection.OperatorField.Calculus.Covariant
public import DifferentialGeometry.Geometry.Curvature.RoughLaplacian.Commutator.GradientField
import all DifferentialGeometry.Geometry.TensorField.Defs

@[expose] public section

section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Connection.Realization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

noncomputable def covectorEvaluationField
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) :
    TensorRSField (𝕜 := ℝ) (I := I) (M := M) ∞ 1 0 where
  toFun x := DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 0 x (X x)
  contMDiff_toFun := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 1 ℝ E) (V₁ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x)
      (F₂ := DifferentialGeometry.Geometry.TensorField.Tensor0SModel 0 ℝ E) (V₂ := fun x : M => DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 0 I x)
      (φ := fun x => DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 0 x (X x))
    intro β
    exact DifferentialGeometry.Geometry.Metric.Contraction.interiorProductField_contMDiff (I := I) 0
      (fun x => β x) β.contMDiff X

noncomputable def covectorEvaluationCcTensor [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _)) : SmoothCcTensor g 1 0 where
  toSection := covectorEvaluationField X
  hasCompactSupport := HasCompactSupport.of_compactSpace _

theorem covectorEvaluationField_apply
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (α : DifferentialGeometry.Geometry.TensorField.Tensor0SSpace 1 I x) :
    DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
      (covectorEvaluationField X x α) = DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval α (fun _ => X x) := by
  rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.evalScalar_apply]
  change DifferentialGeometry.Geometry.TensorField.Algebra.interiorProduct (𝕜 := ℝ) (I := I) 0 x (X x) α Fin.elim0 = _
  rw [DifferentialGeometry.Geometry.TensorField.Algebra.interior_product_apply]
  congr 1
  funext i
  fin_cases i
  rfl

theorem scalar0_covectorEvaluationCcTensor_apply [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (W : SmoothCcTensor g 0 1) (x : M) :
    TensorRSField.scalar0
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 1 0 (covectorEvaluationCcTensor g X) W).toSection x =
      DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval (W.toSection x (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (fun _ => X x) := by
  change DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x
    (covectorEvaluationField X x (W.toSection x (Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) ∞ x))) = _
  rw [covectorEvaluationField_apply]
  rfl

end DifferentialGeometry.Analysis.Spectral

end

section

open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Geometry.TensorField.Coordinates.Field
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection.CovariantGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] [I.Boundaryless] in
theorem covGrad_scalar0_apply
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0)
    (x : M) (X : TangentSpace I x) :
    DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.eval
      ((covGrad (I := I) (M := M) g 0 0 S).toSection x
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x)) (fun _ : Fin 1 => X) =
      mfderiv I 𝓘(ℝ) (TensorRSField.scalar0 S.toSection) x X := by
  let f := TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection
  let hf := TensorRSField.scalar0_smooth (n := (∞ : WithTop ℕ∞)) S.toSection
  let A : Tensor0SField ∞ 0 (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) :=
    Tensor0SField.fromScalarField ∞ f hf
  have hunit (y : M) :
      (DifferentialGeometry.Geometry.TensorField.Coordinates.tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) y)
        (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y) = 1 := by
    rw [DifferentialGeometry.Geometry.TensorField.Tensor0SSpace.evalScalar_apply, DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec_apply]
    change ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) 1
      Fin.elim0 = 1
    rw [ContinuousMultilinearMap.constOfIsEmpty_apply]
  have hlift : A.toTensorRSField ∞ = S.toSection :=
    TensorRSField.lift_scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection
  have hsection :
      (fun y : M => S.toSection y (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) y)) =
        fun y : M => A y := by
    funext y
    rw [← hlift, Tensor0SField.toRS0_apply, hunit, one_smul]
  have hscalar : DifferentialGeometry.Geometry.Connection.Realization.Tensor0SBridge.scalarFn I M (fun y : M => A y) = f := by
    funext y
    rw [DifferentialGeometry.Geometry.Connection.Realization.scalarFn_eq_apply_zero]
    change Tensor0SField.toScalarField ∞ A y = f y
    exact congrFun (Tensor0SField.toScalarField_fromScalarField ∞ f hf) y
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g 0 0 S x
    (DifferentialGeometry.Geometry.Metric.TensorInner.TensorRS.unitZeroSec (I := I) (M := M) x) (fun _ : Fin 1 => X)]
  rw [tensorCovDerivAt_def, DifferentialGeometry.Geometry.Curvature.covDeriv_unit_eval_eq,
    hsection, (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm_apply_apply]
  have hvec : Matrix.vecTail (fun _ : Fin 1 => X) = (fun i : Fin 0 => Fin.elim0 i) := by
    funext i
    exact i.elim0
  rw [hvec]
  rw [tensor0SCovariantDerivative_zero_eval_apply, hscalar]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] [I.Boundaryless] in
theorem scalar0_covectorEvaluationCcTensor_covGrad
    (g : SmoothRiemannianMetric I M)
    (X : ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (S : SmoothCcTensor g 0 0) (x : M) :
    TensorRSField.scalar0
      (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g 1 0 (covectorEvaluationCcTensor g X)
        (covGrad (I := I) (M := M) g 0 0 S)).toSection x =
      mfderiv I 𝓘(ℝ) (TensorRSField.scalar0 S.toSection) x (X x) := by
  rw [scalar0_covectorEvaluationCcTensor_apply, covGrad_scalar0_apply]

end DifferentialGeometry.Analysis.Spectral

end
