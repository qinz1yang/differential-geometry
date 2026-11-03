module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Entropy.ConjugateHeat.Potential.Basic
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Continuity
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Order.Group
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.Compact
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section

open DifferentialGeometry.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.RicciFlow.Entropy

open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E] [NeZero (Module.finrank Real E)]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M]

local instance PotentialSpan.instCompleteSpace_differentialGeometry : CompleteSpace E := FiniteDimensional.complete Real E

omit [BoundarylessManifold I M] in
theorem exists_conjugateHeatPotentialOperator_bound_on_interval
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S) (T : D.RegularTime)
    {h : Real}
    (hreg : ∀ s ∈ Set.Icc (0 : Real) h, (T : Real) - s ∈ D.regular) :
    ∃ C1 : NNReal,
      ContinuousOn (fun s : Real ↦ conjugateHeatPotentialOperator (I := I) (M := M) S T s)
        (Set.Icc (0 : Real) h) ∧
      ∀ s ∈ Set.Icc (0 : Real) h,
        ‖conjugateHeatPotentialOperator (I := I) (M := M) S T s‖ ≤ (C1 : Real) := by
  let : SeminormedAddCommGroup
      (TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 1 →L[Real]
        TensorHs (I := I) (M := M) (S.family.metric (T : Real)) 0 0 0) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  have hcont : ContinuousOn
      (fun s : Real ↦ conjugateHeatPotentialOperator (I := I) (M := M) S T s)
      (Set.Icc (0 : Real) h) :=
    continuousOn_conjugateHeatPotentialOperator (I := I) (M := M) S hS T hreg
  have hnorm : ContinuousOn
      (fun s : Real ↦ ‖conjugateHeatPotentialOperator (I := I) (M := M) S T s‖)
      (Set.Icc (0 : Real) h) :=
    continuous_norm.comp_continuousOn hcont
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hnorm
  let C1 : NNReal := ⟨max C 0, le_max_right _ _⟩
  refine ⟨C1, hcont, ?_⟩
  intro s hs
  change ‖conjugateHeatPotentialOperator (I := I) (M := M) S T s‖ ≤ max C 0
  exact (hC ⟨s, hs, rfl⟩).trans (le_max_left _ _)

omit [NeZero (Module.finrank Real E)] [I.Boundaryless]
  [BoundarylessManifold I M] in
theorem conjCoeff_span
    {D : DifferentialGeometry.Geometry.Curvature.RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn (I := I) S)
    {a b : Real} (hab : Set.Icc a b ⊆ D.regular) :
    ∃ C : Real, 0 ≤ C ∧
      ∀ t ∈ Set.Icc a b, ∀ x : M,
        |(conjCoeff (I := I) (M := M) S t : M → Real) x| ≤ C := by
  let K : Set (Real × M) := Set.Icc a b ×ˢ (Set.univ : Set M)
  have hK : IsCompact K := by
    simpa only [K] using isCompact_Icc.prod (isCompact_univ (X := M))
  have hcont : ContinuousOn
      (fun p : Real × M =>
        |(conjCoeff (I := I) (M := M) S p.1 : M → Real) p.2|) K := by
    exact ((conjCoeff_joint (I := I) S hS).continuousOn.mono
      (Set.prod_mono hab Set.Subset.rfl)).abs
  obtain ⟨C, hC⟩ := hK.bddAbove_image hcont
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro t ht x
  exact (hC ⟨(t, x), ⟨ht, Set.mem_univ x⟩, rfl⟩).trans
    (le_max_left _ _)

end DifferentialGeometry.RicciFlow.Entropy

end
