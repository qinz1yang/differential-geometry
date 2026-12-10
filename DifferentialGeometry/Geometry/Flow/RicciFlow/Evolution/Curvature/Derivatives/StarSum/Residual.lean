module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Derivatives.StarSum.ResidualCost
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.HamiltonEquation

public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Operator

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow

open _root_.Bundle DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable [NeZero (Module.finrank Real E)] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [IsManifold I 1 M] [IsManifold I 2 M]
variable [SigmaCompactSpace M] [T2Space M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem e0Residual
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] :
    StarSum2Cost (I := I) Idx S D (t : Real) 0
        (e0Field (I := I) S (t : Real))
        (rmResidualCost (Fintype.card Idx) 0) ∧
      ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x))
          (_horth : ∀ i j : Idx,
            (S.metric (t : Real)).inner x (basis i) (basis j) =
              if i = j then (1 : Real) else 0)
          (m : Fin 4 → Idx),
        HasDerivWithinAt
          (fun r : Real ↦
            tensor0SComponent (I := I)
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r 0 x) (fun i ↦ basis i) m)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) basis
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x) +
              e0Field (I := I) S (t : Real) x)
            (fun i ↦ basis i) m)
          D.carrier (t : Real) := by
  refine ⟨?_, ?_⟩
  · simpa only [rmResidualCost] using
      e0Field_cost_any (I := I) (Idx := Idx) S (t : Real)
  · intro x basis _horth m
    have hlhs :
        (fun r : Real ↦
          tensor0SComponent (I := I)
            (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r 0 x) (fun i ↦ basis i) m) =
          (fun r : Real ↦ S.rm04 r x (fun p ↦ basis (m p))) := rfl
    have hval :
        tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) basis
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x) +
              e0Field (I := I) S (t : Real) x)
            (fun i ↦ basis i) m =
          tensor0SComponent (I := I)
              (metricTrace0S2TensorInBasis (I := I) basis
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x))
              (fun i ↦ basis i) m +
            e0Field (I := I) S (t : Real) x (fun p ↦ basis (m p)) := rfl
    have horth' : ∀ i j : Idx,
        (S.metric (t : Real)).inner x (basis i) (basis j) =
          if i = j then (1 : Real) else 0 := by
      simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric] using _horth
    rw [hlhs, hval,
      e0Field_comp_any (I := I) S (t : Real) basis horth' m]
    simpa only [rmBaseReact, DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field_zero] using
      rm04Base_of_solution_any (I := I) S hS t x basis _horth m

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem rmResidual_zero
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D)
    (t : Analysis.TimeInterval.RealTimeInterval.RegularTime D)
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] :
    ∃ T : DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 4,
      StarSum2Cost (I := I) Idx S D (t : Real) 0 T
          (rmResidualCost (Fintype.card Idx) 0) ∧
      ∀ (x : M) (basis : Module.Basis Idx Real (TangentSpace I x))
          (_horth : ∀ i j : Idx,
            (S.metric (t : Real)).inner x (basis i) (basis j) =
              if i = j then (1 : Real) else 0)
          (m : Fin 4 → Idx),
        HasDerivWithinAt
          (fun r : Real ↦
            tensor0SComponent (I := I)
              (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S r 0 x) (fun i ↦ basis i) m)
          (tensor0SComponent (I := I)
            (metricTrace0S2TensorInBasis (I := I) basis
                (DifferentialGeometry.Geometry.Metric.TensorInner.Tensor0S.Coordinates.identityInvMetric (Idx := Idx))
                (DifferentialGeometry.Geometry.Metric.Family.nablaKRm04Field (I := I) S (t : Real) 2 x) + T x)
            (fun i ↦ basis i) m)
          D.carrier (t : Real) := by
  exact ⟨e0Field (I := I) S (t : Real), e0Residual (I := I) S hS t⟩

end DifferentialGeometry.RicciFlow
