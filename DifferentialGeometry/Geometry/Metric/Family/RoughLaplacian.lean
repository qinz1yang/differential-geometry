module

public import DifferentialGeometry.Geometry.Metric.Family.IteratedCovariantCurvatureFields
public import DifferentialGeometry.Geometry.Connection.LeviCivita.Metric

public section

open DifferentialGeometry.Geometry.Connection.MetricTrace
open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Metric.Family

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.Cotangent

open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [IsManifold I 1 M] [IsManifold I 2 M]
variable [CompleteSpace E] [SigmaCompactSpace M] [T2Space M]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem totalNabla_metricTraceFirstTwo_iteratedCurvature
    [FiniteDimensional Real E]
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) (S.metric t) x basis gInv)
    (X : TangentSpace I x) (tail : Fin (4 + k) -> TangentSpace I x) :
    TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.connection t)
        (metricTraceFirstTwoField (I := I) (M := M) (S.metric t)
          (nablaKRm04Field (I := I) S t (k + 2))) x (Fin.cons X tail) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          nablaKRm04Field (I := I) S t (k + 3) x
            (Fin.cons X (metricTraceInput (I := I) (basis i) (basis j) tail)) := by
  have hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I)
      (S.connection t) (S.metric t) := by
    simpa [SolutionBasic.SolutionFamily.connection, metricCov] using
      leviCivitaConnection_isMetricCompatible (I := I) (S.metric t)
  refine (nabla_metricTraceFirstTwo0S (I := I) (M := M) (S.connection t)
    (S.metric t) hmc (nablaKRm04Field (I := I) S t (k + 2)) basis gInv hinv X
    tail).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem spatialComm_nablaKRm_traceDiff
    [FiniteDimensional Real E]
    (S : SolutionBasic.SolutionFamily (I := I) (M := M)) (t : Real) (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) (S.metric t) x basis gInv)
    (X : TangentSpace I x) (tail : Fin (4 + k) -> TangentSpace I x) :
    metricTraceFirstTwo0STensor (I := I) (S.metric t)
        (nablaKRm04Field (I := I) S t (k + 3) x)
        (Fin.cons X tail) -
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.connection t)
        (metricTraceFirstTwoField (I := I) (M := M) (S.metric t)
          (nablaKRm04Field (I := I) S t (k + 2))) x (Fin.cons X tail) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          (nablaKRm04Field (I := I) S t (k + 3) x
              (metricTraceInput (I := I) (basis i) (basis j) (Fin.cons X tail)) -
            nablaKRm04Field (I := I) S t (k + 3) x
              (Fin.cons X (metricTraceInput (I := I) (basis i) (basis j) tail))) := by
  rw [metricTraceFirstTwo0STensor_apply (I := I) (S.metric t)
    (nablaKRm04Field (I := I) S t (k + 3) x) (Fin.cons X tail)]
  rw [metricTraceFirstTwo0SAt_eq_sum_basis (I := I) (S.metric t) basis gInv hinv
    (nablaKRm04Field (I := I) S t (k + 3) x) (Fin.cons X tail)]
  rw [metricTrace0S2InBasis]
  rw [totalNabla_metricTraceFirstTwo_iteratedCurvature (I := I) (M := M) S t k basis gInv hinv X tail]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_sub]

omit [I.Boundaryless] in
omit [Module.Finite ℝ E] in
omit [SigmaCompactSpace M] in
theorem spatialComm_nablaKRm_split
    [FiniteDimensional Real E]
    {D : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval}
    (S : SolutionBasic.SolutionFamily (I := I) (M := M))
    (t : DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    (k : ℕ)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) (M := M) (S.metric (t : Real)) x basis gInv)
    (X : TangentSpace I x) (tail : Fin (4 + k) -> TangentSpace I x) :
    metricTraceFirstTwo0STensor (I := I) (S.metric (t : Real))
        (nablaKRm04Field (I := I) S (t : Real) (k + 3) x)
        (Fin.cons X tail) -
      TensorNabla.Iterated.totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (4 + k) (S.connection (t : Real))
        (metricTraceFirstTwoField (I := I) (M := M) (S.metric (t : Real))
          (nablaKRm04Field (I := I) S (t : Real) (k + 2))) x (Fin.cons X tail) =
      ∑ i : Idx, ∑ j : Idx,
        gInv i j *
          ((nablaKRm04Field (I := I) S (t : Real) (k + 3) x
                (metricTraceInput (I := I) (basis i) (basis j) (Fin.cons X tail)) -
              nablaKRm04Field (I := I) S (t : Real) (k + 3) x
                (metricTraceInput (I := I) (basis i) X (Fin.cons (basis j) tail))) +
            RicciIdentity.Tensor0S.curvatureAction0SAt (I := I) (S.rm13 (t : Real))
              (nablaKRm04Field (I := I) S (t : Real) (k + 1) x)
              (basis i) X (Fin.cons (basis j) tail)) := by
  rw [spatialComm_nablaKRm_traceDiff (I := I) S (t : Real) k basis gInv hinv X tail]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have h := (nablaKRm04_ricciIdentityAt (I := I) S t (k + 1) x)
    (basis i) X (Fin.cons (basis j) tail)
  have hCC :
      (nablaKRm04Field (I := I) S (t : Real) (k + 3) x)
          (Fin.cons X (metricTraceInput (I := I) (basis i) (basis j) tail)) =
        (nablaKRm04Field (I := I) S (t : Real) (k + 3) x)
          (metricTraceInput (I := I) X (basis i) (Fin.cons (basis j) tail)) := rfl
  rw [hCC]
  linarith [h]

end DifferentialGeometry.Geometry.Metric.Family
