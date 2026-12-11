module

public import DifferentialGeometry.Analysis.Matrix.Entrywise
public import DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
public import DifferentialGeometry.Analysis.Multilinear.Coordinates.PartialDerivative

@[expose] public section

noncomputable section

open scoped Manifold Topology ContDiff BigOperators
open DifferentialGeometry.Geometry.Metric.Coordinates (chartGramOnE)

namespace DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def chartGramDiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α x : M) : ℝ :=
  Matrix.entrywiseL1 (DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₁ α x - DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix g₂ α x)

section

attribute [local instance] Fintype.ofFinite Classical.propDecidable

def chartGramPartialAbsDiffEntry (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (p : (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E)) ×
      (Fin (Module.finrank ℝ E))) : ℝ :=
  |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₁ α p.1 p.2.2) y -
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₂ α p.1 p.2.2) y|

def chartGramPartialDiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  ∑ p, chartGramPartialAbsDiffEntry (I := I) (M := M) g₁ g₂ α y p

def chartGramPartial2AbsDiffEntry (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E)
    (p : (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E)) ×
      (Fin (Module.finrank ℝ E)) × (Fin (Module.finrank ℝ E))) : ℝ :=
  |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₁ α p.2.2.1 p.2.2.2)) y -
    DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1
      (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1 (chartGramOnE (I := I) g₂ α p.2.2.1 p.2.2.2)) y|

def chartGramPartial2DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  ∑ p, chartGramPartial2AbsDiffEntry (I := I) (M := M) g₁ g₂ α y p

def chartMetricJet1DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  chartGramDiffSum (I := I) (M := M) g₁ g₂ α ((extChartAt I α).symm y)
    + chartGramPartialDiffSum (I := I) (M := M) g₁ g₂ α y

def chartMetricJet2DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  chartMetricJet1DiffSum (I := I) (M := M) g₁ g₂ α y
    + chartGramPartial2DiffSum (I := I) (M := M) g₁ g₂ α y

end

section

variable [NeZero (Module.finrank ℝ E)]

local notation "D3Idx" =>
  Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
    Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) ×
      Fin (Module.finrank ℝ E)

def chartGramPartial3DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  ∑ p : D3Idx,
    |DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.2.1
            (chartGramOnE (I := I) g₁ α p.2.2.2.1 p.2.2.2.2))) y -
      DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.1
        (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.1
          (DifferentialGeometry.Analysis.Multilinear.Coordinates.partialDeriv (E := E) p.2.2.1
            (chartGramOnE (I := I) g₂ α p.2.2.2.1 p.2.2.2.2))) y|

def chartMetricJet3DiffSum (g₁ g₂ : SmoothRiemannianMetric I M) (α : M) (y : E) : ℝ :=
  DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference.chartMetricJet2DiffSum (I := I) (M := M) g₁ g₂ α y +
    chartGramPartial3DiffSum (I := I) (M := M) g₁ g₂ α y

end

end DifferentialGeometry.Geometry.Metric.Coordinates.JetDifference
