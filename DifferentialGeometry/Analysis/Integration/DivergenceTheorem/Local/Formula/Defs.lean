module

public import DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative
public import DifferentialGeometry.Geometry.Coordinates.Fields.Vector

@[expose] public section

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Analysis.Integration.Measure.Chart
export DifferentialGeometry.Analysis.Integration.Measure.Chart
  (chartDensityOnE chartDensityOnE_contDiffOn)
export DifferentialGeometry.Geometry.Coordinates.Fields.Vector (chartCoeff chartCoeffOnE)
export DifferentialGeometry.Geometry.Coordinates.Fields (chartCoeff_contMDiffOn chartCoeff_def chartCoeff_recompose chartCoeffOnE_contDiffOn)

def localDivergence (g : SmoothRiemannianMetric I M)
    (α : M) (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    M → ℝ := fun x =>
  (∑ i : Fin (Module.finrank ℝ E),
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) i
        (fun y => chartCoeffOnE (I := I) α X i y * chartDensityOnE (I := I) g α y)
        (extChartAt I α x))
    / chartDensity (I := I) g α x

def divergenceG (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun x => localDivergence (I := I) g x X x



end DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
