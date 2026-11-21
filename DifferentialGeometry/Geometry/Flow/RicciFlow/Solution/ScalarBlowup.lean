module

public import Mathlib.Topology.Order.Compact
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
public import DifferentialGeometry.Analysis.Calculus.BlowupTime

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.RicciFlow

open Filter Set
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff _root_.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

theorem IsSolutionOn.eventually_lt_time_of_scalar_tendsto_atTop
    {a T : ℝ} {haT : a < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a T haT)}
    (hS : IsSolutionOn S) {α : Type*} {l : Filter α} {x : α → M} {t : α → ℝ}
    (htmem : ∀ᶠ i in l, t i ∈ Ico a T)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) l atTop)
    {b : ℝ} (hb : b < T) : ∀ᶠ i in l, b < t i := by
  have htend : Tendsto t l (𝓝 T) :=
    DifferentialGeometry.Analysis.tendsto_time_of_tendsto_atTop_of_compact
      (M := M) (f := fun q : ℝ × M => S.scalar q.1 q.2)
      (a := a) (T := T) (l := l) (x := x) (t := t) hS.scalarCont htmem hscalar
  exact (tendsto_order.mp htend).1 b hb

theorem IsSolutionOn.tendsto_time_of_scalar_tendsto_atTop
    {a T : ℝ} {haT : a < T}
    {S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen a T haT)}
    (hS : IsSolutionOn S) {α : Type*} {l : Filter α} {x : α → M} {t : α → ℝ}
    (htmem : ∀ᶠ i in l, t i ∈ Ico a T)
    (hscalar : Tendsto (fun i => S.scalar (t i) (x i)) l atTop) :
    Tendsto t l (𝓝 T) := by
  exact DifferentialGeometry.Analysis.tendsto_time_of_tendsto_atTop_of_compact
    (M := M) (f := fun q : ℝ × M => S.scalar q.1 q.2)
    (a := a) (T := T) (l := l) (x := x) (t := t) hS.scalarCont htmem hscalar

end DifferentialGeometry.RicciFlow
