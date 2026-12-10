module

public import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Bounds.InjectivityRadius
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.Defs

@[expose] public section

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations


variable {E : Type uE} [NormedAddCommGroup E]
variable [InnerProductSpace Real E] [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable [I.Boundaryless]

abbrev FlowScaleInjectivityBound
    (X : PointedFlowSeq.{u, uE, uH} (I := I)) :=
  Compactness.CheegerGromov.Pointed.Bounds.BaseInjBound (I := I) (X.atZero (I := I))


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations
