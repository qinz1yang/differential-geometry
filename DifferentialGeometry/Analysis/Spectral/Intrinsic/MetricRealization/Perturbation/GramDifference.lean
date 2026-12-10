module

public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.DeTurckNonlinearity
public import DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Order.Notation
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section


noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorMultilinear_sub (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M) :
    (Mixed.ccTensorMultilinear (I := I) g (S - T) x : Tensor0SSpace 2 I x)
      = (Mixed.ccTensorMultilinear (I := I) g S x : Tensor0SSpace 2 I x)
        - (Mixed.ccTensorMultilinear (I := I) g T x : Tensor0SSpace 2 I x) := by
  unfold Mixed.ccTensorMultilinear
  rw [SmoothCcTensor.toSection_sub]
  change ((S.toSection - T.toSection) x)
      (ContinuousMultilinearMap.constOfIsEmpty ℝ
        (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
    = (S.toSection x)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ
          (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
      - (T.toSection x)
          (ContinuousMultilinearMap.constOfIsEmpty ℝ
            (fun _ : Fin 0 => TangentSpace I x) (1 : ℝ))
  rw [ContMDiffSection.coe_sub, Pi.sub_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorModel_sub (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M) :
    Reconstruction.ccTensorModel (I := I) g (S - T) x =
      Reconstruction.ccTensorModel (I := I) g S x - Reconstruction.ccTensorModel (I := I) g T x := by
  unfold Reconstruction.ccTensorModel
  rw [ccTensorMultilinear_sub, Tensor0SSpace.toModel_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorBilin_sub (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    Reconstruction.smoothCcTensorBilinForm (I := I) g (S - T) x v w =
      Reconstruction.smoothCcTensorBilinForm (I := I) g S x v w - Reconstruction.smoothCcTensorBilinForm (I := I) g T x v w := by
  rw [Reconstruction.ccTensorBilin_apply, Reconstruction.ccTensorBilin_apply, Reconstruction.ccTensorBilin_apply,
    ccTensorModel_sub, sub_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem ccTensorBilinSymm_sub (g : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g 0 2) (x : M) (v w : TangentSpace I x) :
    Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g (S - T) x v w =
      Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g S x v w -
        Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g T x v w := by
  simp only [Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm_apply, ccTensorBilin_sub]
  ring

def realizableRepr (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu : isRealizableMetricPerturbationAt (I := I) g_bg u) :
    SmoothCcTensor g_bg 0 2 :=
  Tensor.EllipticBridge.EigenvectorWeakSolution.Regularity.tensorHsSmoothRepr
    (I := I) (M := M) u hu.choose

omit [BoundarylessManifold I M] in
theorem realizeMetricAt_inner_eq_repr (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu : isRealizableMetricPerturbationAt (I := I) g_bg u) (x : M) (v w : TangentSpace I x) :
    (realizeMetricAt (I := I) g_bg u).inner x v w =
      g_bg.inner x v w +
        Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g_bg (realizableRepr (I := I) g_bg hu) x v w := by
  classical
  obtain ⟨hu_fs, δ', hδ'_lt, hδ'⟩ := id hu
  rw [realizeMetricAt_inner_of_realizable (I := I) g_bg u hu_fs hδ'_lt hδ' x v w]
  rfl

omit [BoundarylessManifold I M] in
theorem chartGramMatrix_realizeMetricAt_sub_eq_reprDiff
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) (x : M) (i j : Fin (Module.finrank ℝ E)) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (realizeMetricAt (I := I) g_bg u₁) α x i j -
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (I := I) (realizeMetricAt (I := I) g_bg u₂) α x i j =
      Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g_bg
        (realizableRepr (I := I) g_bg hu₁ - realizableRepr (I := I) g_bg hu₂) x
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i x)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j x) := by
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix_apply,
    realizeMetricAt_inner_eq_repr (I := I) g_bg hu₁ x _ _,
    realizeMetricAt_inner_eq_repr (I := I) g_bg hu₂ x _ _,
    ccTensorBilinSymm_sub]
  ring

omit [BoundarylessManifold I M] in
theorem chartGramOnE_realizeMetricAt_sub_eq_reprDiff
    (g_bg : SmoothRiemannianMetric I M) {σ : ℝ}
    {u₁ u₂ : Tensor.SobolevScale.TensorHs (I := I) (M := M) g_bg 0 2 σ}
    (hu₁ : isRealizableMetricPerturbationAt (I := I) g_bg u₁)
      (hu₂ : isRealizableMetricPerturbationAt (I := I) g_bg u₂)
    (α : M) (i j : Fin (Module.finrank ℝ E)) (y : E) :
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (realizeMetricAt (I := I) g_bg u₁) α i j y -
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) (realizeMetricAt (I := I) g_bg u₂) α i j y =
      Reconstruction.TensorHilbertSobolev.ccTensorBilinSymm (I := I) g_bg
        (realizableRepr (I := I) g_bg hu₁ - realizableRepr (I := I) g_bg hu₂)
        ((extChartAt I α).symm y)
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α i ((extChartAt I α).symm y))
        (DifferentialGeometry.Geometry.Coordinates.Frame.chartBasisVecFiber (I := I) α j ((extChartAt I α).symm y)) := by
  rw [DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def, DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE_def]
  exact chartGramMatrix_realizeMetricAt_sub_eq_reprDiff (I := I) g_bg hu₁ hu₂ α _ i j




end DifferentialGeometry.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation

end
