module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.W.Potential.Defs
public import DifferentialGeometry.Geometry.Metric.Family.Curvature

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

namespace DifferentialGeometry.RicciFlow.Entropy

noncomputable section

open MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology

universe u uE uH

variable {M : Type u}
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

local instance instMeasurableSpaceSpanDefs : MeasurableSpace M := borel M
private local instance instBorelSpaceSpanDefs : BorelSpace M := ⟨rfl⟩

noncomputable def flowW
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (t theta : Real) (v : M → Real) : Real :=
  let g := S.metric t
  let f := perelmanPotential (Module.finrank Real E) theta v
  wFunctional (riemannianVolumeMeasure (I := I) (M := M) g)
    (Module.finrank Real E) theta (S.scalar t)
    (fun x => g.inner x
      (gradientFun (I := I) g f x)
      (gradientFun (I := I) g f x)) f

end

end DifferentialGeometry.RicciFlow.Entropy
