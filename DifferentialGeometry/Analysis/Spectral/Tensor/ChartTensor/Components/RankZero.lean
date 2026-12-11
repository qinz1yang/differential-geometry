module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.SlotCorrectionComponent
public import DifferentialGeometry.Geometry.TensorField.RankZero
import all DifferentialGeometry.Geometry.TensorField.Defs

public section


section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components




open DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
theorem scalar0_raw_eq
    (g : SmoothRiemannianMetric I M) (S : SmoothCcTensor g 0 0)
    (α : M) {x : M} (hx : x ∈ (chartAt H α).source) :
    DifferentialGeometry.Geometry.Coordinates.Tensor.Components.tensorChartComponentRaw (I := I) (M := M) g 0 0 S α
        Fin.elim0 Fin.elim0 x =
      Coordinates.Field.TensorRSField.scalar0 (n := (∞ : WithTop ℕ∞)) S.toSection x := by
  classical
  rw [tensorChartComponentRaw_eq_chartFrame (I := I) (M := M)
    g 0 0 S α hx Fin.elim0 Fin.elim0]
  have hunit :
      chartFrameBasisModel (I := I) (M := M) α x 0 Fin.elim0 =
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).symm
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) := by
    apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).injective
    apply ContinuousMultilinearMap.ext
    intro v
    rw [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, chartFrameBasisModel_apply, Fin.prod_univ_zero,
      ContinuousMultilinearMap.constOfIsEmpty_apply]
  rw [hunit]
  have hone :
      Coordinates.Field.Tensor0SField.one0 (𝕜 := ℝ) (E := E) (H := H)
          (I := I) (M := M) (∞ : WithTop ℕ∞) x =
        (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).symm
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ)) := by
    apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).injective
    apply ContinuousMultilinearMap.ext
    intro v
    rw [tensor0SSpaceFiberContinuousLinearEquiv_apply_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousMultilinearMap.constOfIsEmpty_apply]
    exact Coordinates.Field.Tensor0SField.one0_apply (𝕜 := ℝ) (E := E) (H := H)
      (I := I) (M := M) (∞ : WithTop ℕ∞) x v
  rw [Coordinates.Field.TensorRSField.scalar0, Coordinates.Field.Tensor0SField.toScalarField,
    Coordinates.Field.TensorRSField.rs0_apply, hone, Tensor0SSpace.toModel,
    tensor0SSpace_continuousLinearEquiv_apply]
  exact congrArg
    (S.toSection x
      ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 0 x).symm
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))))
    (Subsingleton.elim _ _)




end DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Components
