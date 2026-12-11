module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.Ancestry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPresentation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryRestriction
public import DifferentialGeometry.Topology.Connected.Ancestry

@[expose] public section

noncomputable section
open Set

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem ancestorRestriction (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) :
    Surgery.Topology.AncestorRestrictionData (H.restrict t) H where
  count_le := Nat.le_of_lt_succ (H.activeStage t).isLt
  stage_eq _ := rfl
  discarded_eq _ := rfl
  capped_eq _ := rfl
  transition_eq _ := HEq.rfl

theorem finite_ancestry_restrict (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon)
    (terminal : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) :
    ∀ j : Fin ((H.restrict t).eventCount + 1),
      (Surgery.Topology.finiteAncestorChain (H.restrict t)
        ((Surgery.Topology.finiteAncestorChain H terminal).component (H.activeStage t))).component j =
      (Surgery.Topology.finiteAncestorChain H terminal).component
        (Fin.castLE (Nat.add_le_add_right (Nat.le_of_lt_succ (H.activeStage t).isLt) 1) j) := by
  let hk := Nat.le_of_lt_succ (H.activeStage t).isLt
  let C : Fin ((H.restrict t).eventCount + 1) → Type u :=
    fun j => ConnectedComponents ((H.restrict t).stage j).Carrier
  let D : Fin ((H.restrict t).eventCount + 1) → Type u := C
  let p : ∀ i : Fin (H.restrict t).eventCount, C i.succ → C i.castSucc :=
    fun i c => ((H.restrict t).event i).transition.childParent c
  let p' : ∀ i : Fin (H.restrict t).eventCount, D i.succ → D i.castSucc :=
    fun i c => (H.event (Fin.castLE hk i)).transition.childParent c
  let e : ∀ i, C i → D i := fun i c => c
  have he : ∀ (i : Fin (H.restrict t).eventCount) (c : C i.succ),
      e i.castSucc (p i c) = p' i (e i.succ c) := fun i c => rfl
  let c : C (Fin.last (H.restrict t).eventCount) :=
    (Surgery.Topology.finiteAncestorChain H terminal).component (H.activeStage t)
  have hbridge : ∀ j : Fin ((H.restrict t).eventCount + 1),
      DifferentialGeometry.Topology.finiteAncestorChain p' c j =
        (Surgery.Topology.finiteAncestorChain H terminal).component
          (Fin.castLE (Nat.add_le_add_right hk 1) j) := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
        simp only [DifferentialGeometry.Topology.finiteAncestorChain_terminal]
        dsimp only [c]
        congr 1
    | cast i ih =>
        rw [DifferentialGeometry.Topology.finiteAncestorChain_parent_eq p' c i]
        rw [ih]
        change (H.event (Fin.castLE hk i)).transition.childParent
            ((Surgery.Topology.finiteAncestorChain H terminal).component (Fin.castLE hk i).succ) =
          (Surgery.Topology.finiteAncestorChain H terminal).component (Fin.castLE hk i).castSucc
        exact ((Surgery.Topology.finiteAncestorChain H terminal).parent_eq (Fin.castLE hk i)).symm
  intro j
  have hcore := DifferentialGeometry.Topology.finiteAncestorChain_natural p p' e he c j
  change DifferentialGeometry.Topology.finiteAncestorChain p c j =
    DifferentialGeometry.Topology.finiteAncestorChain p' c j at hcore
  rw [show (Surgery.Topology.finiteAncestorChain (H.restrict t)
      ((Surgery.Topology.finiteAncestorChain H terminal).component (H.activeStage t))).component j =
    DifferentialGeometry.Topology.finiteAncestorChain p c j from rfl]
  exact hcore.trans (hbridge j)

namespace SamePresentation
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
variable {H K : ObservedHistory.{u}} (R : H.SamePresentation K)

def componentToOther (j : Fin (H.eventCount + 1)) :
    ConnectedComponents (H.stage j).Carrier →
      ConnectedComponents (K.stage (Fin.cast (congrArg (· + 1) R.count_eq) j)).Carrier :=
  fun c => (R.stage_eq j) ▸ c

private theorem componentToOther_parent (j : Fin H.eventCount)
    (c : ConnectedComponents (H.stage j.succ).Carrier) :
    R.componentToOther j.castSucc ((H.event j).transition.childParent c) =
      (K.event (Fin.cast R.count_eq j)).transition.childParent
        (R.componentToOther j.succ c) :=
  DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.childParent_congr (H.event j).transition
    (K.event (Fin.cast R.count_eq j)).transition
    (R.stage_eq j.castSucc) (R.stage_eq j.succ)
    (R.event_eq j).discarded_eq (R.event_eq j).capped_eq (R.event_eq j).transition_heq c

theorem finite_ancestry
    (terminalH : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier)
    (terminalK : ConnectedComponents (K.stage (Fin.last K.eventCount)).Carrier)
    (hterminal : R.componentToOther (Fin.last H.eventCount) terminalH =
      (Surgery.Topology.finiteAncestorChain K terminalK).component
        (Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last H.eventCount))) :
    ∀ j : Fin (H.eventCount + 1), R.componentToOther j
      ((Surgery.Topology.finiteAncestorChain H terminalH).component j) =
      (Surgery.Topology.finiteAncestorChain K terminalK).component
        (Fin.cast (congrArg (· + 1) R.count_eq) j) := by
  let C : Fin (H.eventCount + 1) → Type u :=
    fun j => ConnectedComponents (H.stage j).Carrier
  let D : Fin (H.eventCount + 1) → Type u :=
    fun j => ConnectedComponents
      (K.stage (Fin.cast (congrArg (· + 1) R.count_eq) j)).Carrier
  let p : ∀ i : Fin H.eventCount, C i.succ → C i.castSucc :=
    fun i c => (H.event i).transition.childParent c
  let p' : ∀ i : Fin H.eventCount, D i.succ → D i.castSucc :=
    fun i c => (K.event (Fin.cast R.count_eq i)).transition.childParent c
  let e : ∀ i, C i → D i := fun i c => R.componentToOther i c
  have he : ∀ (i : Fin H.eventCount) (c : C i.succ),
      e i.castSucc (p i c) = p' i (e i.succ c) := by
    intro i c
    exact R.componentToOther_parent i c
  let c : D (Fin.last H.eventCount) :=
    (Surgery.Topology.finiteAncestorChain K terminalK).component
      (Fin.cast (congrArg (· + 1) R.count_eq) (Fin.last H.eventCount))
  have hbridge : ∀ j : Fin (H.eventCount + 1),
      DifferentialGeometry.Topology.finiteAncestorChain p' c j =
        (Surgery.Topology.finiteAncestorChain K terminalK).component
          (Fin.cast (congrArg (· + 1) R.count_eq) j) := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
        simp only [DifferentialGeometry.Topology.finiteAncestorChain_terminal]
        dsimp only [c]
    | cast i ih =>
        rw [DifferentialGeometry.Topology.finiteAncestorChain_parent_eq p' c i]
        rw [ih]
        change (K.event (Fin.cast R.count_eq i)).transition.childParent
            ((Surgery.Topology.finiteAncestorChain K terminalK).component (Fin.cast R.count_eq i).succ) =
          (Surgery.Topology.finiteAncestorChain K terminalK).component (Fin.cast R.count_eq i).castSucc
        exact ((Surgery.Topology.finiteAncestorChain K terminalK).parent_eq (Fin.cast R.count_eq i)).symm
  intro j
  have hcore := DifferentialGeometry.Topology.finiteAncestorChain_natural p p' e he terminalH j
  change R.componentToOther j
      (DifferentialGeometry.Topology.finiteAncestorChain p terminalH j) =
    DifferentialGeometry.Topology.finiteAncestorChain p'
      (R.componentToOther (Fin.last H.eventCount) terminalH) j at hcore
  rw [hterminal] at hcore
  rw [show (Surgery.Topology.finiteAncestorChain H terminalH).component j =
    DifferentialGeometry.Topology.finiteAncestorChain p terminalH j from rfl]
  exact hcore.trans (hbridge j)

end SamePresentation

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
