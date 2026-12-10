module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import DifferentialGeometry.Analysis.Integration.L2.SmoothSections.Defs
public import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq)

namespace DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct

open scoped ContDiff _root_.Manifold _root_.Topology ENNReal
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

noncomputable def fiberLpFun
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (S : SmoothCcTensor g r s) : M → ℝ := fun x =>
  Real.sqrt
    (riemannianFiberNormSq (I := I) (M := M) g r s x (S.toSection x))

end DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct

namespace DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct

open DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm (riemannianFiberNormSq
  riemannianFiberNormSq_nonneg)

open scoped ContDiff _root_.Manifold _root_.Topology ENNReal
open MeasureTheory
open DifferentialGeometry.Analysis.Integration.L2.SmoothSections

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

end DifferentialGeometry.Analysis.Integration.L2.Tensor.FiberNormProduct
