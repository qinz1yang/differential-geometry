module

public import DifferentialGeometry.Geometry.Metric.TerminalRegion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.CurvatureBounds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Topology.Connected.CompactComponentUnion
public import DifferentialGeometry.Topology.Compactness.LocallyUniformBound
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Uniform
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.LocallyConvex
import all Mathlib.Topology.Connected.LocallyConnected
import all Mathlib.Topology.MetricSpace.ProperSpace
import all Mathlib.Topology.Neighborhoods

public section

noncomputable section
open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

theorem terminalRegularRegion_eq_top_of_isSolutionOn_closedInterval
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ D.carrier) :
    DifferentialGeometry.Geometry.Metric.terminalRegularRegion S.metric a b = ⊤ := by
  obtain ⟨C, _hC, hbound⟩ :=
    exists_curvature_bound_on_carrier_interval_of_isSolutionOn (I := I) S hS hsub
  refine DifferentialGeometry.Geometry.Metric.terminalRegularRegion_eq_top_of_uniform_bound (I := I) S.metric a b hab
    (Real.sqrt C) (Real.sqrt_nonneg C) (fun t ht y => ?_)
  refine Real.sqrt_le_sqrt ?_
  simpa only [DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily.family_metric, metricRm04_apply]
    using hbound t (Ico_subset_Icc_self ht) y

theorem mapsTo_terminalRegularRegion_of_isSolutionOn_closedInterval
    {D : Analysis.TimeInterval.RealTimeInterval} (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M)) (hS : IsSolutionOn S D)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ D.carrier)
    {A : Type*} (f : A → M) (u : Set A) :
    MapsTo f u (DifferentialGeometry.Geometry.Metric.terminalRegularRegion S.metric a b) := by
  rw [terminalRegularRegion_eq_top_of_isSolutionOn_closedInterval S hS hab hsub]
  exact fun _ _ => Set.mem_univ _

end DifferentialGeometry.RicciFlow

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace OrientedThreeStage

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.mem_terminalRegularRegion {u v : ℝ} (G : P.ClosedSlab u v)
    (x : P.Carrier) :
    x ∈ (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularRegion := by
  rw [G.terminalRegularRegion_eq_univ P]
  exact Set.mem_univ x

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.mapsTo_retainedCore {u v : ℝ} {Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) (G : P.ClosedSlab u v) :
    MapsTo (Subtype.val : X.trace.tubes.core → P.Carrier) X.trace.retainedCore
      (G.restrictIncoming le_rfl G.lt le_rfl).terminalRegularRegion :=
  fun _ _ => G.mem_terminalRegularRegion _

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_ne_univ_of_singularEndpoint {a s : ℝ}
    (G : P.IncomingSlab a s) (h : G.SingularEndpoint) :
    G.terminalRegularRegion ≠ Set.univ := by
  intro htop
  have hloc : ∀ x : P.Carrier, ∃ U ∈ 𝓝 x, ∃ d ∈ Ico a s, ∃ K : ℝ,
      ∀ t ∈ Ioo d s, ∀ y ∈ U, G.riemannNorm t y ≤ K := by
    intro x
    have hx : x ∈ G.terminalRegularRegion := by
      rw [htop]
      exact Set.mem_univ x
    obtain ⟨U, hU, hxU, d, hd, K, _hK, hb⟩ := hx
    exact ⟨U, hU.mem_nhds hxU, d, hd, K, fun t ht y hy => hb y hy t ⟨ht.1.le, ht.2⟩⟩
  obtain ⟨d, hd, K, hK⟩ :=
    DifferentialGeometry.Topology.exists_forall_le_of_locally_eventually_le
      (X := P.Carrier) (f := fun t y => G.riemannNorm t y) (a := a) (s := s) G.lt hloc
  let e : ℝ := (d + s) / 2
  have hde : d < e := by dsimp [e]; linarith [hd.2]
  have hes : e < s := by dsimp [e]; linarith [hd.2]
  have he : e ∈ Ico a s := ⟨hd.1.trans hde.le, hes⟩
  have hbound : ∀ y : P.Carrier, ∀ t ∈ Ico e s, G.riemannNorm t y ≤ K :=
    fun y t ht => hK t ⟨hde.trans_le ht.1, ht.2⟩ y
  obtain ⟨t, ht, y, hyt⟩ := h (max K 0 + 1) (by linarith [le_max_right K 0]) e he
  exact absurd (hbound y t ⟨ht.1.le, ht.2⟩)
    (not_le.mpr (lt_of_le_of_lt (le_max_left K 0) (lt_trans (lt_add_one (max K 0)) hyt)))

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.not_isCompact_connectedComponent_of_singularEndpoint
    {a s : ℝ} (G : P.IncomingSlab a s) [PreconnectedSpace P.Carrier]
    (hsingular : G.SingularEndpoint) (x : G.terminalRegularOpen) :
    ¬ IsCompact (connectedComponent x) := by
  let _ : LocallyConnectedSpace G.terminalRegularOpen :=
    ChartedSpace.locallyConnectedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace G.terminalRegularOpen
  intro hcompact
  have htop := DifferentialGeometry.Topology.eq_univ_of_isOpen_of_isCompact_connectedComponent
    (U := (G.terminalRegularOpen : Set P.Carrier)) G.terminalRegularOpen.isOpen x hcompact
  exact G.terminalRegularRegion_ne_univ_of_singularEndpoint hsingular htop

end OrientedThreeStage

theorem GeometricCutoffRecord.terminalRegularRegion_ne_univ
    {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
    (R : GeometricCutoffRecord H i parameters) :
    (H.event i).incoming.terminalRegularRegion ≠ Set.univ :=
  DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_ne_univ_of_singularEndpoint _
    R.singular

end DifferentialGeometry.RicciFlow.Surgery.Topology
