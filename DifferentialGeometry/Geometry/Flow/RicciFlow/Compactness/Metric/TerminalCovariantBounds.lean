module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.TerminalLocalBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Metric.CovariantBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Bounds.CovariantDerivative.Tail
public import DifferentialGeometry.Geometry.Metric.Family.UniformComparison
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.Star.Real
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Basic.Real.Star
import all Mathlib.Data.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Positivity.Core
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.Compactness.LocallyCompact
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.Compact

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff BigOperators

namespace DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

theorem exists_local_metric_covariant_bounds_before_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ (U : Set M) (c : ℝ) (C : ℕ → ℝ), IsOpen U ∧ p ∈ U ∧
      IsCompact (closure U) ∧ a < c ∧ c < b ∧ (∀ r, 0 ≤ C r) ∧
      ∀ r : ℕ, ∀ t ∈ Set.Ico c b, ∀ x ∈ closure U,
        metricCovDerivNorm (I := I) r (S.base.metric t) (S.base.metric c) x ≤ C r := by
  classical
  obtain ⟨V, d, C₀, hV, hpV, hVc, had, hdb, hcurv⟩ :=
    exists_local_curvature_derivative_bounds_before_terminal S hS hab hslab hreg p
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨K, hK, hpK, hKV⟩ := exists_compact_between isCompact_singleton hV
    (Set.singleton_subset_iff.mpr hpV)
  let c := (d + b) / 2
  have hdc : d < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hbound := _root_.DifferentialGeometry.PDE.RicciFlow.Estimates.metric_covariant_bounds_of_local_curvature_bounds S hS
    (a := c) (b := b) (fun t ht => hslab ⟨had.le.trans (hdc.le.trans ht.1), ht.2⟩)
    (fun t ht => hreg ⟨had.trans (hdc.trans_le ht.1), ht.2⟩)
    hV hVc (S.base.metric c) C₀
    (fun m t ht x hx => hcurv m t ⟨hdc.trans_le ht.1, ht.2⟩ x hx) hK hKV
  choose C hC0 hC using hbound
  have hclosure : closure (interior K) ⊆ K :=
    closure_minimal interior_subset hK.isClosed
  exact ⟨interior K, c, C, isOpen_interior, hpK (Set.mem_singleton p),
    hK.of_isClosed_subset isClosed_closure hclosure, had.trans hdc, hcb, hC0,
    fun r t ht x hx => hC r t ht x (hclosure hx)⟩

end DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
