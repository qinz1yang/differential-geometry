module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Foundations.PointedMaps

@[expose] public section

set_option autoImplicit false

noncomputable section

universe u uE uH

namespace DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits


open scoped _root_.Manifold ContDiff

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}

def HasSmoothCheegerGromovLimit (X : Foundations.PointedFlowSeq.{u, uE, uH} (I := I)) : Prop :=
  exists L : Foundations.PointedFlowData.{u, uE, uH} (I := I) X.D, exists subseq : Nat -> Nat,
    StrictMono subseq /\
      Nonempty.{max (max uE uH) u + 1} (Foundations.SmoothCGHConverges (I := I) X L subseq)


end DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Limits
