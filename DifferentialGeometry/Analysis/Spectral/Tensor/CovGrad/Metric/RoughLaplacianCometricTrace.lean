module

public import DifferentialGeometry.Analysis.Elliptic.ConnectionLaplacian.Commutation.CovariantDivergence
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.Metrizable.Basic

public section


open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric




open DifferentialGeometry.Analysis.Integration.L2.SmoothSections


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]


omit [BoundarylessManifold I M] [SigmaCompactSpace M] [I.Boundaryless] in
theorem rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    UnitModel.unitModel (I := I) (M := M) g₀ 2 (DifferentialGeometry.Geometry.Connection.Laplacian.rawTensorConnLapSmooth (I := I) g₀ 0 2 S) x
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) =
      UnitModel.unitModel (I := I) (M := M) g₀ 2
        (OperatorField.Defs.Spectral.operatorFieldApply (I := I) (M := M) g₀ 4 2
          (RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀)
          (CovariantGradient.iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)) := by
  have hcoeff : RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₀ =
      DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField (I := I) g₀ 2 := by
    apply DifferentialGeometry.Analysis.Integration.L2.SmoothSections.SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro y
    rw [RicciDeTurck.SectionDifference.cometricDoubleTraceCoefficient_toSection, DifferentialGeometry.Geometry.Metric.Contraction.cometricDoubleTraceField_toSection]
  rw [rawTensorConnLapSmooth_eq_operatorFieldApplication_cometricDoubleTrace_of_rank
    (I := I) (M := M) g₀ 2 S, ← hcoeff]




end DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric

end
