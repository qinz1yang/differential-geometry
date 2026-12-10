module

public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Geometry.TensorField
open scoped Manifold Topology ContDiff BigOperators Matrix InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference





open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle (contMDiffAt_section_apply contMDiff_section_apply)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


private local instance sharpFlatTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedAddCommGroup r s

private local instance sharpFlatTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSModelNormedSpace r s

private local instance sharpFlatTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleTopology r s

private local instance sharpFlatTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  DifferentialGeometry.Geometry.TensorField.tensorRSBundleFiber r s

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem sharpFlatEndo_eval (g₀ g₁ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I)
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
          (sharpFlatEndoCc (I := I) g₀ g₁).toSection x) om) w =
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) om (metricComparisonEndomorphism (I := I) g₀ g₁ x w) := by
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 1 I x from
        (sharpFlatEndoCc (I := I) g₀ g₁).toSection x) om =
      DifferentialGeometry.Geometry.Metric.ComparisonEndomorphism.g0FlatCLM (I := I) g₀ x (inverseMetricSharpFib (I := I) g₁ x om) from rfl]
  rw [DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  have h₁ : ∀ v : TangentSpace I x,
      g₁.inner x (metricComparisonEndomorphism (I := I) g₀ g₁ x w) v =
        g₀.inner x w v := by
    intro v
    rw [metricComparisonEndomorphism_apply, inverseMetricSharpFib_inner,
      DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDualLinear_apply, DifferentialGeometry.Geometry.Metric.cotangentToDual_g0FlatCLM]
  rw [show DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent.cotangentToDual (I := I) (x := x) om
        (metricComparisonEndomorphism (I := I) g₀ g₁ x w) =
      g₁.inner x (inverseMetricSharpFib (I := I) g₁ x om)
        (metricComparisonEndomorphism (I := I) g₀ g₁ x w) by
      rw [inverseMetricSharpFib_inner]
      rfl]
  rw [g₁.symm, h₁]
  exact g₀.symm x _ _




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference
