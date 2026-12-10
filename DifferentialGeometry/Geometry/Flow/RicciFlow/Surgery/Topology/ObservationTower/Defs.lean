module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryPresentation
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Set.Finite.Range
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Group.Quotient
import all Mathlib.Topology.Algebra.Ring.Real

@[expose] public section

noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

structure ObservationTower (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) where
  history : ℕ → EventData.ObservedHistory.{u}
  horizon_eq : ∀ n : ℕ, (history n).horizon = (n : ℝ)
  initial : ∀ n : ℕ, InitialIdentification P g (history n)
  successor : ∀ n : ℕ, EventData.ObservedHistory.SamePresentation
    ((history (n + 1)).restrict
      ⟨(n : ℝ), Nat.cast_nonneg n, by rw [horizon_eq]; exact_mod_cast Nat.le_succ n⟩)
      (history n)
  initial_successor : ∀ n : ℕ,
    HEq ((initial (n + 1)).restrict
      ⟨(n : ℝ), Nat.cast_nonneg n, by rw [horizon_eq]; exact_mod_cast Nat.le_succ n⟩).map
      (initial n).map

namespace ObservationTower
open EventData.ObservedHistory
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)

def atIndex (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hbn : b ≤ (n : ℝ)) : EventData.ObservedHistory.{u} :=
  (T.history n).restrict ⟨b, hb, by rw [T.horizon_eq]; exact hbn⟩

def initialAtIndex (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hbn : b ≤ (n : ℝ)) :
    InitialIdentification P g (T.atIndex n b hb hbn) :=
  (T.initial n).restrict ⟨b, hb, by rw [T.horizon_eq]; exact hbn⟩

def observe (b : ℝ) (hb : 0 ≤ b) : EventData.ObservedHistory.{u} :=
  T.atIndex (Nat.ceil b) b hb (Nat.le_ceil b)

def observeInitial (b : ℝ) (hb : 0 ≤ b) : InitialIdentification P g (T.observe b hb) :=
  T.initialAtIndex (Nat.ceil b) b hb (Nat.le_ceil b)

def eventTimes : Set ℝ := ⋃ n : ℕ, (T.history n).eventTimes

end ObservationTower

namespace InitialIdentification
variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H : EventData.ObservedHistory.{u}}

def sourceComponent (A : InitialIdentification P g H)
    (c : ConnectedComponents (H.stage 0).Carrier) : ConnectedComponents P.Carrier :=
  A.map.toHomeomorph.symm.continuous.connectedComponentsMap c

theorem initial_component_map_mem (A : InitialIdentification P g H)
    (c : ConnectedComponents (H.stage 0).Carrier)
    (x : (P.component (A.sourceComponent c)).Carrier) :
    ConnectedComponents.mk (A.map x.1) = c := by
  have hinv : ∀ d : ConnectedComponents (H.stage 0).Carrier,
      A.map.continuous.connectedComponentsMap
        (A.map.symm.continuous.connectedComponentsMap d) = d := by
    intro d
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
    simp only [Continuous.connectedComponentsMap_mk, Diffeomorph.apply_symm_apply]
  have hx := congrArg A.map.continuous.connectedComponentsMap x.property
  change ConnectedComponents.mk (A.map x.1) =
    A.map.continuous.connectedComponentsMap
      (A.map.symm.continuous.connectedComponentsMap c) at hx
  exact hx.trans (hinv c)

theorem initial_component_inv_mem (A : InitialIdentification P g H)
    (c : ConnectedComponents (H.stage 0).Carrier) (y : ((H.stage 0).component c).Carrier) :
    ConnectedComponents.mk (A.map.symm y.1) = A.sourceComponent c := by
  have hy := congrArg A.map.symm.continuous.connectedComponentsMap y.property
  exact hy

def actualComponentDiffeomorph (A : InitialIdentification P g H)
    (c : ConnectedComponents (H.stage 0).Carrier) :
    (P.component (A.sourceComponent c)).Carrier ≃ₘ⟮DifferentialGeometry.Topology.Manifold.Background.ThreeModel, DifferentialGeometry.Topology.Manifold.Background.ThreeModel⟯
      ((H.stage 0).component c).Carrier where
  toFun x := ⟨A.map x.1, initial_component_map_mem A c x⟩
  invFun y := ⟨A.map.symm y.1, initial_component_inv_mem A c y⟩
  left_inv x := Subtype.ext (A.map.symm_apply_apply x.1)
  right_inv y := Subtype.ext (A.map.apply_symm_apply y.1)
  contMDiff_toFun := by
    intro x
    exact codRestr_contMDiffAt (V := (H.stage 0).componentOpen c)
      (initial_component_map_mem A c)
      (A.map.contMDiff.comp contMDiff_subtype_val).contMDiffAt
  contMDiff_invFun := by
    intro y
    exact codRestr_contMDiffAt (V := P.componentOpen (A.sourceComponent c))
      (initial_component_inv_mem A c)
      (A.map.symm.contMDiff.comp contMDiff_subtype_val).contMDiffAt

end InitialIdentification
end DifferentialGeometry.RicciFlow.Surgery.Topology
