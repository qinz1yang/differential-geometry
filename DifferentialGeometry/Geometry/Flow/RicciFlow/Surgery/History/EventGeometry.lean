module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedComponentGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedDiscardedLabels
public import DifferentialGeometry.Topology.Combinatorics.SigmaGet
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerWidthReconstruction
public import Mathlib.Order.Interval.Set.Infinite
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Interval.Set.Infinite
import all Mathlib.Order.Notation
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common

@[expose] public section

section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
set_option autoImplicit false
universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem finite_prefix_exact (T : ObservationTower P g) (b : ℝ) (hb : 0 ≤ b) :
    (T.observe b hb).eventTimes = T.eventTimes ∩ Ioc 0 b ∧
      (T.eventTimes ∩ Ioc 0 b).Finite :=
  ⟨(T.eventTimes_inter b hb).symm, T.eventTimes_finite b hb⟩

theorem non_event_time_after (T : ObservationTower P g) (B : ℝ) :
    ∃ t : ℝ, max B 0 < t ∧ t < max B 0 + 1 ∧ t ∉ T.eventTimes := by
  obtain ⟨t, ht, hn⟩ := (Ioo_infinite (show max B 0 < max B 0 + 1 by linarith)).exists_notMem_finite
    (T.eventTimes_finite_Icc (max B 0) (max B 0 + 1))
  exact ⟨t, ht.1, ht.2, fun he => hn ⟨he, ht.1.le, ht.2.le⟩⟩

theorem time_lt_of_non_event (H : EventData.ObservedHistory.{u})
    (hpos : 0 < H.horizon) (hn : H.horizon ∉ H.eventTimes) :
    H.time (Fin.last H.eventCount) < H.horizon := by
  apply lt_of_le_of_ne H.time_le_horizon
  intro he
  by_cases hc : H.eventCount = 0
  · have hf : Fin.last H.eventCount = 0 := Fin.ext (by simpa using hc)
    rw [hf, H.time_zero] at he
    exact (ne_of_gt hpos) he.symm
  · let i : Fin H.eventCount := ⟨H.eventCount - 1, by omega⟩
    have hi : i.succ = Fin.last H.eventCount := Fin.ext (by dsimp [i]; omega)
    apply hn
    exact ⟨i, by change H.time i.succ = H.horizon; rw [hi, he]⟩

theorem regular_prefix_after (T : ObservationTower P g) (B : ℝ) :
    ∃ (t : ℝ) (ht : 0 < t), B < t ∧ t ∉ T.eventTimes ∧
      (T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount) < t := by
  obtain ⟨t, ht, _, hn⟩ := non_event_time_after T B
  have hp : 0 < t := (le_max_right B 0).trans_lt ht
  refine ⟨t, hp, (le_max_left B 0).trans_lt ht, hn, ?_⟩
  apply time_lt_of_non_event (T.observe t hp.le) hp
  intro he
  rw [← T.eventTimes_inter t hp.le] at he
  exact hn he.1

noncomputable def selectedSlab (T : ObservationTower P g) (B : ℝ) :
    let t := Classical.choose (regular_prefix_after T B)
    let ht := Classical.choose (Classical.choose_spec (regular_prefix_after T B))
    ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).ClosedSlab
      ((T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount)) t := by
  dsimp
  exact (T.observe _ _).finalSlab
    (Classical.choose_spec (Classical.choose_spec (regular_prefix_after T B))).2.2

end DifferentialGeometry.RicciFlow.Surgery
end

section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology Set
set_option autoImplicit false
universe u
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem late_prefix_with_initial (T : ObservationTower P g) (B : ℝ) :
    ∃ (t : ℝ) (ht : 0 < t), B < t ∧ t ∉ T.eventTimes ∧
      (T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount) < t ∧
      Nonempty (InitialIdentification P g (T.observe t ht.le)) := by
  obtain ⟨t, ht, hB, hn, hs⟩ := regular_prefix_after T B
  exact ⟨t, ht, hB, hn, hs, ⟨T.observeInitial t ht.le⟩⟩

theorem prefix_slice_coherence (T : ObservationTower P g)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) (t : Icc (0 : ℝ) a) :
    (T.observe a ha).stageAt t =
      (T.observe b hb).stageAt ⟨t.1, t.2.1, t.2.2.trans hab⟩ ∧
    HEq ((T.observe a ha).stageMetric ((T.observe a ha).activeStage t) t.1)
      ((T.observe b hb).stageMetric
        ((T.observe b hb).activeStage ⟨t.1, t.2.1, t.2.2.trans hab⟩) t.1) :=
  ⟨T.observe_slice_stage a b ha hb hab t, T.observe_slice_metric a b ha hb hab t⟩

theorem late_nonempty_or_absorbing_empty (T : ObservationTower P g) :
    (∃ (a : ℝ) (_ha : 0 ≤ a),
      (∀ (b : ℝ) (hb : 0 ≤ b), a ≤ b →
        IsEmpty ((T.observe b hb).stage (Fin.last (T.observe b hb).eventCount)).Carrier) ∧
      (∀ s ∈ T.eventTimes, s ≤ a)) ∨
    (∀ B : ℝ, ∃ (t : ℝ) (ht : 0 < t), B < t ∧ t ∉ T.eventTimes ∧
      (T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount) < t ∧
      Nonempty ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).Carrier) := by
  classical
  by_cases h : ∃ (a : ℝ) (ha : 0 ≤ a),
      IsEmpty ((T.observe a ha).stage (Fin.last (T.observe a ha).eventCount)).Carrier
  · obtain ⟨a, ha, hempty⟩ := h
    let := hempty
    exact Or.inl ⟨a, ha, (fun b hb hab => T.empty_absorbing a b ha hb hab),
      T.empty_no_later_events a ha⟩
  · right
    intro B
    obtain ⟨t, ht, hB, hn, hs⟩ := regular_prefix_after T B
    refine ⟨t, ht, hB, hn, hs, ?_⟩
    by_contra he
    exact h ⟨t, ht.le, not_nonempty_iff.mp he⟩

theorem no_event_strictly_after_empty (T : ObservationTower P g)
    (a : ℝ) (ha : 0 ≤ a)
    [IsEmpty ((T.observe a ha).stage (Fin.last (T.observe a ha).eventCount)).Carrier]
    (t : ℝ) (hat : a < t) : t ∉ T.eventTimes := by
  intro he
  exact (not_lt_of_ge (T.empty_no_later_events a ha t he)) hat

end DifferentialGeometry.RicciFlow.Surgery
end

section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.Topology
set_option autoImplicit false
universe u

theorem exists_classified_reconstruction
    {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q) :
    ∃ R : CutCapSumData E,
      Function.Bijective (presentationComponentEquiv E ∘ componentSlot R) ∧
      ∀ s : (Σ w : R.Group, Fin (R.factors w).length),
        (∃ q : Q.Carrier,
          presentationComponentEquiv E (componentSlot R s) =
            ConnectedComponents.mk (Sum.inl q) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (E.capped.component (componentSlot R s)).toClosedOrientedManifold
            (Q.component (ConnectedComponents.mk q)).toClosedOrientedManifold)) ∨
        (∃ d : E.discarded.Carrier,
          presentationComponentEquiv E (componentSlot R s) =
            ConnectedComponents.mk (Sum.inr d) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (E.capped.component (componentSlot R s)).toClosedOrientedManifold
            (E.discarded.component (ConnectedComponents.mk d)).toClosedOrientedManifold)) := by
  obtain ⟨R⟩ := cutCapSumData E
  exact ⟨R, target_slot_bijective R,
    fun s => cap_component_retained_or_discarded E (componentSlot R s)⟩

end DifferentialGeometry.RicciFlow.Surgery

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
set_option autoImplicit false
universe u

theorem marked_late_or_empty_prefixes
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g) :
    (∃ (a : ℝ) (ha : 0 ≤ a) (A : InitialIdentification P g (T.observe a ha)),
      A = T.observeInitial a ha ∧
      (∀ (b : ℝ) (hb : 0 ≤ b), a ≤ b →
        IsEmpty ((T.observe b hb).stage (Fin.last (T.observe b hb).eventCount)).Carrier) ∧
      (∀ s ∈ T.eventTimes, s ≤ a)) ∨
    (∀ B : ℝ, ∃ (t : ℝ) (ht : 0 < t)
      (A : InitialIdentification P g (T.observe t ht.le)), B < t ∧ t ∉ T.eventTimes ∧
      (T.observe t ht.le).time (Fin.last (T.observe t ht.le).eventCount) < t ∧
      A = T.observeInitial t ht.le ∧
      Nonempty ((T.observe t ht.le).stage (Fin.last (T.observe t ht.le).eventCount)).Carrier) := by
  rcases late_nonempty_or_absorbing_empty T with ⟨a, ha, hempty, hevents⟩ | hlate
  · exact Or.inl ⟨a, ha, T.observeInitial a ha, rfl, hempty, hevents⟩
  · right
    intro B
    obtain ⟨t, ht, hB, hn, hs, hnonempty⟩ := hlate B
    exact ⟨t, ht, T.observeInitial t ht.le, hB, hn, hs, rfl, hnonempty⟩

end DifferentialGeometry.RicciFlow.Surgery
end

section

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.Geometry
set_option autoImplicit false
noncomputable section
universe u
variable {M Q : ClosedOrientedManifold.{u} 3}

structure DiscardedSlotGeometry (E : SphericalCutCapTransition M Q)
    (K : ConnectedComponents E.capped.Carrier) where
  point : E.discarded.Carrier
  target_label : presentationComponentEquiv E K = ConnectedComponents.mk (Sum.inr point)
  comparison : ClosedOrientedManifold.OrientedDiffeomorph
    (E.capped.component K).toClosedOrientedManifold
    (E.discarded.component (ConnectedComponents.mk point)).toClosedOrientedManifold
  geometric : StandardGeometricPresentation
    (E.discarded.component (ConnectedComponents.mk point)).toClosedOrientedManifold

def DiscardedSlotGeometry.atCap
    {E : SphericalCutCapTransition M Q} {K : ConnectedComponents E.capped.Carrier}
    (D : DiscardedSlotGeometry E K) :
    StandardGeometricPresentation (E.capped.component K).toClosedOrientedManifold :=
  D.geometric.pullback D.comparison

theorem DiscardedSlotGeometry.atCap_data
    {E : SphericalCutCapTransition M Q} {K : ConnectedComponents E.capped.Carrier}
    (D : DiscardedSlotGeometry E K) :
    D.atCap.presentation.diffeomorph = D.comparison.trans D.geometric.presentation.diffeomorph ∧
    D.atCap.presentation.factors = D.geometric.presentation.factors ∧
    Nonempty (Fin D.atCap.presentation.factors.length) := by
  obtain ⟨hl,hm⟩ := D.geometric.pullback_data D.comparison
  exact ⟨hm,hl,D.atCap.factor_index_nonempty⟩

theorem marked_reconstruction_with_discarded_geometry
    (E : SphericalCutCapTransition M Q) (h : E.poincareControlled) :
    ∃ R : CutCapSumData E,
      Function.Bijective (presentationComponentEquiv E ∘ componentSlot R) ∧
      ∀ s : (Σ w : R.Group, Fin (R.factors w).length),
        (∃ q : Q.Carrier,
          presentationComponentEquiv E (componentSlot R s) = ConnectedComponents.mk (Sum.inl q) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (E.capped.component (componentSlot R s)).toClosedOrientedManifold
            (Q.component (ConnectedComponents.mk q)).toClosedOrientedManifold)) ∨
        ∃ D : DiscardedSlotGeometry E (componentSlot R s),
          D.atCap.presentation.diffeomorph =
            D.comparison.trans D.geometric.presentation.diffeomorph ∧
          Nonempty (Fin D.atCap.presentation.factors.length) := by
  obtain ⟨R,hR,hslots⟩ := exists_classified_reconstruction E
  refine ⟨R,hR,fun s => ?_⟩
  rcases hslots s with hret | ⟨d,hd,⟨f⟩⟩
  · exact Or.inl hret
  · obtain ⟨G⟩ := spherical_event_discarded_geometry E h (ConnectedComponents.mk d)
    let D : DiscardedSlotGeometry E (componentSlot R s) := ⟨d,hd,f,G⟩
    exact Or.inr ⟨D,D.atCap_data.1,D.atCap_data.2.2⟩

theorem terminal_reconstruction_has_geometric_slot
    (E : SphericalCutCapTransition M Q) (h : E.poincareControlled) [IsEmpty Q.Carrier] :
    ∃ R : CutCapSumData E,
      Function.Bijective (presentationComponentEquiv E ∘ componentSlot R) ∧
      ∃ (s : Σ w : R.Group, Fin (R.factors w).length)
        (D : DiscardedSlotGeometry E (componentSlot R s)),
        D.atCap.presentation.diffeomorph =
          D.comparison.trans D.geometric.presentation.diffeomorph ∧
        Nonempty (Fin D.atCap.presentation.factors.length) := by
  obtain ⟨R,hR,hslots⟩ := marked_reconstruction_with_discarded_geometry E h
  let w := (R.reconstruct (Classical.choice E.source_nonempty)).1
  have hlen : 0 < (R.factors w).length := List.length_pos_iff.mpr (R.nonempty_factors w)
  let s : Σ w : R.Group, Fin (R.factors w).length := ⟨w,⟨0,hlen⟩⟩
  rcases hslots s with ⟨q,-⟩ | hd
  · exact isEmptyElim q
  · exact ⟨R,hR,s,hd⟩

end
end DifferentialGeometry.RicciFlow.Surgery
end

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Geometry
set_option autoImplicit false
noncomputable section
universe u

def HasMarkedDiscardedReconstruction
    {M Q : ClosedOrientedManifold.{u} 3}
    (E : DifferentialGeometry.Topology.SphericalCutCapTransition M Q) : Prop :=
    ∃ R : CutCapSumData E,
      Function.Bijective (presentationComponentEquiv E ∘ componentSlot R) ∧
      ∀ s : (Σ w : R.Group, Fin (R.factors w).length),
        (∃ q : Q.Carrier,
          presentationComponentEquiv E (componentSlot R s) = ConnectedComponents.mk (Sum.inl q) ∧
          Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
            (E.capped.component (componentSlot R s)).toClosedOrientedManifold
            (Q.component (ConnectedComponents.mk q)).toClosedOrientedManifold)) ∨
        ∃ D : DiscardedSlotGeometry E (componentSlot R s),
          D.atCap.presentation.diffeomorph =
            D.comparison.trans D.geometric.presentation.diffeomorph ∧
          Nonempty (Fin D.atCap.presentation.factors.length)

def MetricEventGeometry
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s) : Prop :=
  ∃ hc : ThreeManifold.Surgery.SmoothCutCapCompletion E.transition,
    let X := DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc
    HasMarkedDiscardedReconstruction X ∧
    (X.presentation : E.capped.Carrier → Q.Carrier ⊕ E.discarded.Carrier) = E.transition.presentation ∧
    (∀ x : E.transition.trace.tubes.core,
      X.capping.coreInclusion x = E.transition.trace.capping.coreInclusion x) ∧
    ∀ C : ConnectedComponents E.discarded.Carrier,
      Nonempty (StandardGeometricPresentation
        (E.discarded.toClosedOrientedManifold.component C).toClosedOrientedManifold)

theorem metric_event_geometry
    {P Q : ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    (E : EventData.MetricCutCapEvent P Q a s)
    (hbfr : E.transition.boundaryFrameReversing)
    (hctrl : E.poincareStandardDiscarded) : MetricEventGeometry E := by
  let hc := E.transition.toSmoothCutCapCompletion hbfr
  let X := DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition E.transition hc
  have hx : X.poincareControlled :=
    DifferentialGeometry.Topology.ThreeManifold.Surgery.ofSmoothCutCapTransition_poincareControlled E.transition hc hctrl
  refine ⟨hc,marked_reconstruction_with_discarded_geometry X hx,rfl,?_,?_⟩
  · exact hc.coreInclusion_eq
  · exact metric_event_discarded_geometry E hctrl

end
end DifferentialGeometry.RicciFlow.Surgery
