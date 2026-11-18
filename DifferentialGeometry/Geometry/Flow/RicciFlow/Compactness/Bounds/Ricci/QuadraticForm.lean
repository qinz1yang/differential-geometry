module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Curvature.Raising
public import DifferentialGeometry.Geometry.Metric.Convergence.Metric.UniformEquivalence
public import DifferentialGeometry.Geometry.Metric.Family.CurvatureBounds

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Tensor0SBundle
open scoped _root_.Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
variable [IsManifold I ∞ M] [SigmaCompactSpace M]

omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem twoTensorQuadBound_of_solutions
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : Nat -> DifferentialGeometry.RicciFlow.SolutionOn (I := I) (M := M) D)
    (K : Set M) (β ψ C : Real)
    (hcurv : forall i : Nat, forall t : Real, t ∈ Set.Icc β ψ -> forall x : M, x ∈ K ->
      normSq0S (I := I) ((S i).base.metric t) x 4 ((S i).base.rm04 t x) <= C) :
    DifferentialGeometry.CheegerGromovCompactness.TwoTensorQuadBoundOnWindow (I := I) K β ψ
      (fun i s => (S i).base.metric s) (fun i t x => (S i).ricciAt t x)
      ((Module.finrank Real E : Real) ^ 2 * Real.sqrt C) := by
  refine DifferentialGeometry.CheegerGromovCompactness.twoTensorQuadBound_of_unit_bound K β ψ
    ((Module.finrank Real E : Real) ^ 2 * Real.sqrt C)
    (fun i s => (S i).base.metric s) (fun i t x => (S i).ricciAt t x)
    (by positivity) ?_
  intro i t ht x hx u hu
  calc |(S i).ricciAt t x (vec2 (I := I) u u)|
      ≤ (Module.finrank Real (TangentSpace I x) : Real) ^ 2
          * Real.sqrt (normSq0S (I := I) ((S i).base.metric t) x 4 ((S i).base.rm04 t x)) :=
        ricci_unit_quad_le_of_solution (S i) x u hu
    _ ≤ (Module.finrank Real E : Real) ^ 2 * Real.sqrt C := by
        have hfr : Module.finrank Real (TangentSpace I x) = Module.finrank Real E := rfl
        rw [hfr]
        exact mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (hcurv i t ht x hx)) (by positivity)

end DifferentialGeometry.Geometry.Curvature
