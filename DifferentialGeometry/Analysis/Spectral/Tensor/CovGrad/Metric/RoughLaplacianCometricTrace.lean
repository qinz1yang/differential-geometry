module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

@[expose] public section

open DifferentialGeometry.RicciFlow

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Sobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2 (rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) =
      unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) := by
  have hcoeff : cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀ =
      DeTurck.cometricDoubleTraceField (I := I) g₀ 2 := by
    apply DifferentialGeometry.Integral.L2.SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro y
    rw [cometricDoubleTraceCoefficient_toSection, DeTurck.cometricDoubleTraceField_toSection]
  rw [rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace_of_rank
    (I := I) (M := M) g₀ 2 S, ← hcoeff]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
