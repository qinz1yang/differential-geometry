module

public import DifferentialGeometry.Geometry.Connection.OperatorField.Defs
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel
public import DifferentialGeometry.Geometry.TensorField.Mixed.Field
public import DifferentialGeometry.Geometry.Coordinates.Frame.Coordinate

public section

noncomputable section

open Bundle Manifold
open scoped Manifold
open DifferentialGeometry.Geometry.TensorField

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Analysis.Integration.L2.SmoothSections
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] [T2Space M]

theorem operatorFieldApply_ext {a b : ℕ} {g : SmoothRiemannianMetric I M}
    {C D : SmoothCcTensor g a b}
    (h : ∀ W : SmoothCcTensor g 0 a,
      Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g a b C W =
        Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g a b D W) :
    C = D := by
  classical
  refine SmoothCcTensor.ext ?_
  refine ContMDiffSection.ext (fun x => ?_)
  refine ContinuousLinearMap.ext (fun u => ?_)
  let V : TensorRSSpace 0 a I x :=
    (show TensorRSSpace 0 a I x from
      ((MixedSection.eval₀ (F := E) (E := (TangentSpace I : M → Type _)) x).smulRight u))
  obtain ⟨σW, hσW⟩ := ContMDiffSection.exists_eq_at
    (I := I) (n := (⊤ : ℕ∞)) (F := TensorRSModel 0 a ℝ E)
    (V := fun z : M => TensorRSSpace 0 a I z) x V
  let W : SmoothCcTensor g 0 a :=
    { toSection := σW
      hasCompactSupport := HasCompactSupport.of_compactSpace _ }
  have happ : (Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g a b C W).toSection x =
      (Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g a b D W).toSection x := by
    rw [h W]
  have happ' :
      (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from C.toSection x)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace a I x from W.toSection x)
            (unitTensor (I := I) (M := M) x)) =
        (show Tensor0SSpace a I x →L[ℝ] Tensor0SSpace b I x from D.toSection x)
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace a I x from W.toSection x)
            (unitTensor (I := I) (M := M) x)) := by
    exact congrArg
      (fun T : TensorRSSpace 0 b I x =>
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace b I x from T)
          (unitTensor (I := I) (M := M) x))
      happ
  have hW :
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace a I x from W.toSection x)
          (unitTensor (I := I) (M := M) x) = u := by
    rw [show W.toSection x = V from hσW]
    change
      ((MixedSection.eval₀ (F := E) (E := TangentSpace I) x).smulRight u)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) 1) = u
    rw [ContinuousLinearMap.smulRight_apply, MixedSection.eval₀_apply,
      ContinuousMultilinearMap.constOfIsEmpty_apply, one_smul]
  rw [hW] at happ'
  exact happ'

end DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.UnitModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  [CompactSpace M] [T2Space M]

theorem ext_of_operatorFieldApply (g : SmoothRiemannianMetric I M) (r s : ℕ)
    {C D : SmoothCcTensor g r s}
    (h : ∀ W : SmoothCcTensor g 0 r,
      DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s C W =
        DifferentialGeometry.Geometry.Connection.OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g r s D W) :
    C = D :=
  DifferentialGeometry.Geometry.Operator.operatorFieldApply_ext (g := g) h

end DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor
