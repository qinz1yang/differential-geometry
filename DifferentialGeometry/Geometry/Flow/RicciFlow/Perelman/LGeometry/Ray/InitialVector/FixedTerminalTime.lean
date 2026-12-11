module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Ray.InitialVector.VariableTerminalTime

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.Perelman

open _root_.Bundle Set
open scoped _root_.Manifold ContDiff _root_.Topology


universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace Real E]
  [InnerProductSpace Real E] [FiniteDimensional Real E]
  [NeZero (Module.finrank Real E)]
variable {H : Type uH} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H} [I.Boundaryless]
variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
variable {D : Analysis.TimeInterval.RealTimeInterval}

omit [InnerProductSpace Real E] [SigmaCompactSpace M] in
theorem isBounded_range_initialVector_of_lRegularizedAction_le_fixed_parameter
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hS : IsSolutionOn (I := I) S D) (T : Real) (x : M)
    (Z : Nat → TangentSpace I x) (B A : Real) (hB : 0 < B)
    (hslab : Set.Icc (T - B ^ 2) T ⊆ D.regular)
    (hdom : ∀ n, B ∈ lRegularizedDomain S D T x (Z n))
    (hact : ∀ n,
      lRegularizedAction S T (lRegularizedCurve S D T x (Z n)) 0 B ≤ A) :
    Bornology.IsBounded (Set.range Z) := by
  exact isBounded_range_initialVector_of_lRegularizedAction_le
    (I := I) S hS T x Z (fun _ ↦ B) B B A hB
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hslab hdom hact

end DifferentialGeometry.RicciFlow.Perelman
