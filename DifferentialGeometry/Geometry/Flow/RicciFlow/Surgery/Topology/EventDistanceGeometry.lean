module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Topology.MetricSpace.TruncatedDistanceLipschitz
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalCapWindows

public section

section EventDistanceScalarPresentationSource


set_option autoImplicit false
noncomputable section

open Set Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open scoped Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem scalar_data_transport
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {α : Type u} [TopologicalSpace α]
    {U V : TopologicalSpace.Opens P.Carrier} (hU : U = V)
    {old old' : Set α} (hold : old = old')
    {g : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U}
    {g' : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel V} (hg : HEq g g')
    {output output' : Q.Metric} (hout : output = output')
    {i : C(old, U)} {i' : C(old', V)} (hi : HEq i i')
    {o : C(old, Q.Carrier)} {o' : C(old', Q.Carrier)} (ho : HEq o o')
    {C : ℝ≥0}
    (h : ∀ (p : U) (N : ℝ≥0), ∃ G : Q.Carrier → ℝ,
      (∀ z : old, G (o z) =
        (min (riemannianEDistOf g (i z) p) (N : ℝ≥0∞)).toReal) ∧
      ∀ y z, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf output y z) :
    ∀ (p : V) (N : ℝ≥0), ∃ G : Q.Carrier → ℝ,
      (∀ z : old', G (o' z) =
        (min (riemannianEDistOf g' (i' z) p) (N : ℝ≥0∞)).toReal) ∧
      ∀ y z, edist (G y) (G z) ≤ (C : ℝ≥0∞) * riemannianEDistOf output' y z := by
  cases hU
  cases hold
  cases eq_of_heq hg
  cases hout
  cases eq_of_heq hi
  cases eq_of_heq ho
  exact h

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.HasUniformDistanceScalar.oldTerminal_edist_le
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {C : ℝ≥0}
    {E : EventData.MetricCutCapEvent P Q a s} (h : E.HasUniformDistanceScalar C)
    (z w : E.old) :
    riemannianEDistOf E.terminal.metric (E.oldTerminal z) (E.oldTerminal w) ≤
      (C : ℝ≥0∞) * riemannianEDistOf E.outputMetric (E.oldOutput z) (E.oldOutput w) := by
  exact DifferentialGeometry.Topology.edist_le_of_forall_truncated_distance_lipschitz
    E.oldTerminal E.oldOutput
    (fun y z => riemannianEDistOf E.terminal.metric y z)
    (fun y z => riemannianEDistOf E.outputMetric y z)
    C (fun p => riemannianEDistOf_self E.terminal.metric p)
    (fun p N => h p N) z w

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.SamePresentation.hasUniformDistanceScalar
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ} {C : ℝ≥0}
    {E : EventData.MetricCutCapEvent P Q a s} {F : EventData.MetricCutCapEvent P' Q' a' s'}
    (R : E.SamePresentation F) (h : E.HasUniformDistanceScalar C) :
    F.HasUniformDistanceScalar C := by
  cases R.incomingStage_eq
  cases R.outgoingStage_eq
  cases R.leftTime_eq
  cases R.eventTime_eq
  cases E
  cases F
  cases R.discarded_eq
  cases R.capped_eq
  cases eq_of_heq R.transition_heq
  exact scalar_data_transport (eq_of_heq R.terminalRegion_heq)
    (eq_of_heq R.old_heq) R.terminalMetric_heq (eq_of_heq R.outputMetric_heq)
    R.oldTerminal_heq R.oldOutput_heq h

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end EventDistanceScalarPresentationSource

section EventCapCaptureSource


set_option autoImplicit false

noncomputable section

open Set
open scoped Manifold

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.regularCrossing_oldOutput_of_isInteriorPoint (w : E.old)
    (hw : letI : ChartedSpace (EuclideanHalfSpace 3) E.old := E.oldCharts
      (𝓡∂ 3).IsInteriorPoint w) :
    E.RegularCrossing w.1.1 (E.oldOutput w) :=
  ⟨w, hw, rfl, rfl⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.retainedBoundary_of_presentation_cap_eq_inl {b : E.transition.trace.tubes.Boundary}
    {z : Topology.Manifold.ThreeBall} {q : Q.Carrier}
    (h : E.transition.trace.presentation (E.transition.trace.capping.cap b z) = Sum.inl q) :
    E.RetainedBoundary b := by
  intro y
  have : ConnectedSpace Topology.Manifold.ThreeBall := isConnected_iff_connectedSpace.mp
    ((convex_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1).isConnected ⟨0, by simp⟩)
  have hpre : IsPreconnected (range
      (E.transition.trace.presentation ∘ E.transition.trace.capping.cap b)) :=
    isPreconnected_range
      (E.transition.trace.presentation.continuous.comp
        (E.transition.trace.capping.cap b).continuous)
  have hsub := hpre.subset_isClopen isClopen_range_inl ⟨_, ⟨z, rfl⟩, ⟨q, h.symm⟩⟩
  obtain ⟨q', hq'⟩ := hsub ⟨Topology.Manifold.sphereToThreeBall ((E.transition.trace.capping.attaching b).symm y),
    rfl⟩
  refine ⟨q', ?_⟩
  rw [hq']
  change _ = E.transition.trace.presentation (E.transition.trace.capping.cap b _)
  rw [E.transition.trace.capping.boundary_eq, Homeomorph.apply_symm_apply]

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.exists_retained_cap_of_not_regularCrossing
    (hOld : E.old = E.transition.trace.retainedCore) {q : Q.Carrier}
    (hq : ∀ p : P.Carrier, ¬ E.RegularCrossing p q) :
    ∃ (b : E.RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      E.transition.trace.presentation (E.transition.trace.capping.cap b.1 z) = Sum.inl q := by
  let T := E.transition.trace
  let S : Set Q.Carrier := ⋃ b : T.tubes.Boundary,
    Sum.inl ⁻¹' (T.presentation '' range (T.capping.cap b))
  have hS : IsClosed S := isClosed_iUnion_of_finite fun b =>
    ((isCompact_range (T.capping.cap b).continuous).image
      T.presentation.continuous).isClosed.preimage continuous_inl
  have hcompl : Sᶜ ⊆ range E.oldOutput := by
    intro q' hq'
    have hn : T.presentation.symm (Sum.inl q') ∈
        range T.capping.coreInclusion ∪ ⋃ b, range (T.capping.cap b) := by
      rw [T.capping.exhaustive]
      exact mem_univ _
    rcases hn with ⟨x, hx⟩ | hn
    · have hxq : T.presentation (T.capping.coreInclusion x) = Sum.inl q' := by
        rw [hx, Homeomorph.apply_symm_apply]
      have hxold : x ∈ E.old := by
        rw [hOld]
        exact ⟨q', hxq⟩
      refine ⟨⟨x, hxold⟩, ?_⟩
      have h := E.oldOutput_eq ⟨x, hxold⟩
      rw [hxq] at h
      exact (Sum.inl_injective h).symm
    · obtain ⟨b, z, hz⟩ := mem_iUnion.mp hn
      have hmem : q' ∈ S := mem_iUnion.mpr ⟨b, T.capping.cap b z, ⟨z, rfl⟩, by
        rw [hz, Homeomorph.apply_symm_apply]⟩
      exact absurd hmem hq'
  have hqS : q ∈ S := by
    by_contra hqS
    obtain ⟨p, hp⟩ := E.exists_regularCrossing_of_mem_interior_oldOutput q
      (mem_interior.mpr ⟨Sᶜ, hcompl, hS.isOpen_compl, hqS⟩)
    exact hq p hp
  obtain ⟨b, hb⟩ := mem_iUnion.mp hqS
  obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hb
  exact ⟨⟨b, E.retainedBoundary_of_presentation_cap_eq_inl hz⟩, z, hz⟩

end MetricCutCapEvent

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {j : Fin H.eventCount} {p : CutoffParameters}

theorem exists_cap_of_not_regularCrossing_target (R : GeometricCutoffRecord H j p)
    {q : (H.stage j.succ).Carrier}
    (hq : ∀ p' : (H.stage j.castSucc).Carrier, ¬ (H.event j).RegularCrossing p' q) :
    ∃ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      q = (R.static b).inclusion ((R.static b).witness.cap z) := by
  obtain ⟨b, z, hz⟩ := (H.event j).exists_retained_cap_of_not_regularCrossing
    R.old_eq_retained hq
  refine ⟨b, z, Sum.inl_injective (β := (H.event j).discarded.Carrier) ?_⟩
  rw [← hz]
  exact (R.static b).cap_eq z

theorem exists_regularCrossing_or_exists_cap (R : GeometricCutoffRecord H j p)
    (q : (H.stage j.succ).Carrier) :
    (∃ p' : (H.stage j.castSucc).Carrier, (H.event j).RegularCrossing p' q) ∨
      ∃ (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
        q = (R.static b).inclusion ((R.static b).witness.cap z) := by
  by_cases h : ∃ p' : (H.stage j.castSucc).Carrier, (H.event j).RegularCrossing p' q
  · exact Or.inl h
  · exact Or.inr (R.exists_cap_of_not_regularCrossing_target fun p' hp' => h ⟨p', hp'⟩)

end GeometricCutoffRecord

namespace ObservedHistory

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_latest_event_without_regularCrossing (H : EventData.ObservedHistory.{u})
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last) (y : (H.stage last).Carrier)
    (hy : IsEmpty (BackwardPointTrace H first last hle y)) :
    ∃ (j : Fin H.eventCount) (_ : first ≤ j.castSucc) (hl : j.succ ≤ last)
      (A : BackwardPointTrace H j.succ last hl y),
      ∀ p' : (H.stage j.castSucc).Carrier,
        ¬ (H.event j).RegularCrossing p' (A.point j.succ le_rfl hl) := by
  classical
  let good : Finset (Fin (H.eventCount + 1)) := Finset.univ.filter fun k =>
    first ≤ k ∧ ∃ hk : k ≤ last, Nonempty (BackwardPointTrace H k last hk y)
  have hlast : last ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hle, le_rfl, ⟨BackwardPointTrace.singleton H last y⟩⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k ∈ good, ∀ k' ∈ good, k ≤ k' :=
    ⟨good.min' ⟨last, hlast⟩, good.min'_mem _, fun k' hk' => good.min'_le k' hk'⟩
  obtain ⟨-, hfk, hkl, ⟨A⟩⟩ := Finset.mem_filter.mp hk
  have hne : first ≠ k := by
    intro he
    subst he
    exact hy.false A
  have hlt : first < k := lt_of_le_of_ne hfk hne
  obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (ne_of_gt ((Fin.zero_le first).trans_lt hlt))
  have hf : first ≤ j.castSucc := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hlt)
  refine ⟨j, hf, hkl, A, fun p' hp' => ?_⟩
  have hmem : j.castSucc ∈ good := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hf, j.castSucc_lt_succ.le.trans hkl, ⟨A.prepend p' hp'⟩⟩
  exact (not_le_of_gt j.castSucc_lt_succ) (hmin _ hmem)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_cap_capture (H : EventData.ObservedHistory.{u}) {p : CutoffParameters}
    (records : ∀ j, GeometricCutoffRecord H j p)
    (hcan : ∀ j b, ((records j).static b).hasCanonicalWindow)
    {first last : Fin (H.eventCount + 1)} (hle : first ≤ last) (y : (H.stage last).Carrier)
    (hy : IsEmpty (BackwardPointTrace H first last hle y)) :
    ∃ (j : Fin H.eventCount) (_ : first ≤ j.castSucc) (hl : j.succ ≤ last)
      (A : BackwardPointTrace H j.succ last hl y)
      (b : (H.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall)
      (x : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow p.modelRadius),
      (∀ p' : (H.stage j.castSucc).Carrier,
        ¬ (H.event j).RegularCrossing p' (A.point j.succ le_rfl hl)) ∧
      A.point j.succ le_rfl hl =
        ((records j).static b).inclusion (((records j).static b).witness.cap z) ∧
      ‖x.1‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      A.point j.succ le_rfl hl = ((records j).static b).window x := by
  obtain ⟨j, hf, hl, A, hno⟩ := H.exists_latest_event_without_regularCrossing hle y hy
  obtain ⟨b, z, hz⟩ := (records j).exists_cap_of_not_regularCrossing_target hno
  obtain ⟨_, _, _, _, _, _, _, hwin⟩ := hcan j b
  obtain ⟨x, hxn, hx⟩ := hwin z
  exact ⟨j, hf, hl, A, b, z, x, hno, hz, hxn, hz.trans hx.symm⟩

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end EventCapCaptureSource
