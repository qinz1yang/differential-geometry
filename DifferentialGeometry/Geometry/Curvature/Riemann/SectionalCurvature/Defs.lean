module

public import DifferentialGeometry.Geometry.Curvature.Riemann.Defs

@[expose] public section


noncomputable section

open Bundle Manifold Set Finset
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature



variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


def chartRiemannLower (g : SmoothRiemannianMetric I M) (α : M)
    (i j k l : Fin (Module.finrank ℝ E)) (y : E) : ℝ :=
  ∑ m : Fin (Module.finrank ℝ E),
    DifferentialGeometry.Geometry.Metric.Coordinates.chartGramOnE (I := I) g α l m y *
      chartRiemannTensor (I := I) g α i j k m y

def sectionalCurvatureNumerator (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ∑ j : Fin (Module.finrank ℝ E),
      ∑ k : Fin (Module.finrank ℝ E),
        ∑ l : Fin (Module.finrank ℝ E),
          ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) l *
            ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) i *
              ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr v) j *
                ((DifferentialGeometry.Analysis.Multilinear.Coordinates.chartModelBasis E).repr w) k *
                  chartRiemannLower (I := I) g p i j k l (extChartAt I p p)

def sectionalCurvatureDenominator (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  g.inner p v v * g.inner p w w - (g.inner p v w) ^ 2

def sectionalCurvature (g : SmoothRiemannianMetric I M) (p : M)
    (v w : TangentSpace I p) : ℝ :=
  sectionalCurvatureNumerator (I := I) g p v w /
    sectionalCurvatureDenominator (I := I) g p v w



end DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature
