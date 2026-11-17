module

public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckVectorField.CovariantDerivative
public import DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality
public import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Linear

@[expose] public section

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Integral
namespace Connection

open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
theorem deTurckVectorFieldCovariantDerivativeLoweredBase_backgroundDifference_eq
    (g g_bg gm : SmoothRiemannianMetric I M) :
    deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g_bg -
        deTurckVectorFieldCovariantDerivativeLoweredBase (I := I) (M := M) g gm g =
      domDomCongrSection (I := I) g (Equiv.swap (0 : Fin 2) 1)
        (covGrad (I := I) (M := M) g 0 1
          (deTurckVectorFieldCovector (I := I) (M := M) g gm g_bg -
            deTurckVectorFieldCovector (I := I) (M := M) g gm g)) := by
  unfold deTurckVectorFieldCovariantDerivativeLoweredBase
  rw [← domDomCongrSection_sub, ← covGrad_sub]

end Connection
end Integral
end DifferentialGeometry
