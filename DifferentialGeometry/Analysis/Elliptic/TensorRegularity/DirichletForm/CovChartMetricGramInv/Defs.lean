module

public import DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ChartForm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix
open DifferentialGeometry.Tensor0SBundle

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace TensorRegularity

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

abbrev CompIdx (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r s : ℕ) : Type _ :=
  (Fin r → Fin (Module.finrank ℝ E)) × (Fin s → Fin (Module.finrank ℝ E))

noncomputable def covChartMetricGramMatrix
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (CompIdx E r s) (CompIdx E r s) ℝ :=
  Matrix.of (fun P Q => covChartMetricGram (I := I) (M := M) g r s α P Q y)

noncomputable def covChartMetricGramInv
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (y : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (CompIdx E r s) (CompIdx E r s) ℝ :=
  (covChartMetricGramMatrix (I := I) (M := M) g r s α y)⁻¹

end TensorRegularity
end Laplacian
end Analysis
end DifferentialGeometry
