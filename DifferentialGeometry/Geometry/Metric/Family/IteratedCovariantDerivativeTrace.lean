module

public import DifferentialGeometry.Geometry.Metric.Trace
public import DifferentialGeometry.Geometry.Curvature.Bounds.Tower
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Iterated.Defs
public import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
public import DifferentialGeometry.Geometry.Curvature.Metric.Defs
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Algebra
public import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
public import DifferentialGeometry.Geometry.Metric.Family.Curvature
public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantDerivativeFields
public import DifferentialGeometry.Geometry.Metric.SolutionBasic.Defs

public section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Tensor0SBundle

open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem nablaKRm_eq_iterCov
    (S : SolutionFamily (I := I) (M := M)) (t : Real) (k : Nat) :
    nablaKRm04Field (I := I) S t k =
      iterCov (I := I) (S.metric t) 4 (S.rm04 t) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hleft := nablaKRm04Field_realizes (I := I) S t k
      have hleft' :
          TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (4 + k) (leviCivitaConnection (I := I) (S.metric t))
            (iterCov (I := I) (S.metric t) 4 (S.rm04 t) k)
            (nablaKRm04Field (I := I) S t (k + 1)) := by
        simpa [SolutionFamily.family, SolutionFamily.connection, metricCov, ih] using hleft
      exact Tensor0SBundle.totalNabla0SRealizes_unique (I := I) hleft'
        (Geometry.Metric.Convergence.iterCov_realizes (I := I) (S.metric t) (S.rm04 t) k)

end DifferentialGeometry.RicciFlow
