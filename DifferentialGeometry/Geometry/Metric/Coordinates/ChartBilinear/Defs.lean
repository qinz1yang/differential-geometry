module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram

@[expose] public section

noncomputable section

open Bundle Set IsManifold ContinuousLinearMap
open scoped Manifold Topology Bundle ContDiff BigOperators Matrix

namespace DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartCoordCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ E) => ℝ) i).comp
    (DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).equivFunL.toContinuousLinearMap

def chartGramBilin (g : SmoothRiemannianMetric I M) (α b : M) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  ∑ j : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g α b j k • (chartCoordCLM E j).smulRight (chartCoordCLM E k)

end DifferentialGeometry.Geometry.Metric.Coordinates.ChartBilinear

end
