module

public import DifferentialGeometry.Geometry.Connection.TensorNabla.TensorRS.Basic
public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Defs

@[expose] public section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter CovariantDerivative
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle

section TensorBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [BoundarylessManifold I M]

omit [T2Space M] [BoundarylessManifold I M] in
noncomputable abbrev tensorCov (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    CovariantDerivative I (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  let : CovariantDerivative.ContMDiffCovariantDerivative
      (leviCivitaConnection (I := I) g) ∞ :=leviCivitaConnection_contMDiffCovariantDerivative (I := I) g
  TensorRSNabla.tensorRSCovariantDerivative I M r s (leviCivitaConnection (I := I) g)

noncomputable def tensorSecondCovDeriv
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (X Y : Π b : M, TangentSpace I b) (T : Π b : M, TensorRSSpace r s I b) (x : M) :
    TensorRSSpace r s I x :=
  (tensorCov (I := I) g r s).toFun (covApply (tensorCov (I := I) g r s) Y T) x (X x) -
    (tensorCov (I := I) g r s).toFun T x ((leviCivitaConnection (I := I) g).toFun Y x (X x))

end TensorBundle

end Curvature
end Geometry
end DifferentialGeometry
