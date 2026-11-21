module

public import DifferentialGeometry.Geometry.Curvature.Riemann.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

noncomputable section

open Bundle Manifold Set Finset
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Geometry.Curvature

def chartRiemannLower (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ E),
    chartGramOnE (I := I) g α l m y *
      chartRiemannTensor (I := I) g α i j k m y

def sectionalCurvatureNumerator (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v) l *
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w) i *
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr v) j *
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr w) k *
                  chartRiemannLower (I := I) g p i j k l (extChartAt I p p)

def sectionalCurvatureDenominator (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  g.inner p v v * g.inner p w w - (g.inner p v w) ^ 2

def sectionalCurvature (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  sectionalCurvatureNumerator (I := I) g p v w /
    sectionalCurvatureDenominator (I := I) g p v w

end Riemannian
end Geometry
end DifferentialGeometry
