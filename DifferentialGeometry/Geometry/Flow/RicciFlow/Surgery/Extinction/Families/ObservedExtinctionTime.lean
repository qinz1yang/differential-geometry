module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinctionTimeBound
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Result

@[expose] public section

noncomputable section


open Set Filter
open scoped Topology Manifold

namespace DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology


universe u

namespace ObservationTower
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

def _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctionTime (T : Surgery.Topology.ObservationTower P g) : ℝ :=
  sInf {B : ℝ | T.ExtinctBy B}

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.bddBelow_extinctBySet (T : Surgery.Topology.ObservationTower P g) :
    BddBelow {B : ℝ | T.ExtinctBy B} := by
  refine ⟨0, fun B hB => ?_⟩
  obtain ⟨b, hb, hbB, _⟩ := hB
  exact (lt_of_lt_of_le hb hbB).le

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.nonneg_extinctionTime (T : Surgery.Topology.ObservationTower P g) : 0 ≤ T.extinctionTime := by
  rcases Set.eq_empty_or_nonempty {B : ℝ | T.ExtinctBy B} with hemp | hne
  · rw [Surgery.Topology.ObservationTower.extinctionTime, hemp, Real.sInf_empty]
  · refine le_csInf hne fun B hB => ?_
    obtain ⟨b, hb, hbB, _⟩ := hB
    exact (lt_of_lt_of_le hb hbB).le

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctBy_of_extinctionTime_lt (T : Surgery.Topology.ObservationTower P g) {B : ℝ}
    (hne : ∃ B' : ℝ, T.ExtinctBy B') (h : T.extinctionTime < B) : T.ExtinctBy B := by
  obtain ⟨B', hB', hB'B⟩ :=
    exists_lt_of_csInf_lt (show {B' : ℝ | T.ExtinctBy B'}.Nonempty from hne) h
  exact T.extinctBy_mono hB'B.le hB'

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_extinctionTime (T : Surgery.Topology.ObservationTower P g)
    (hne : ∃ B' : ℝ, T.ExtinctBy B') : T.ExtinctAbove T.extinctionTime := by
  intro b hb hlt
  obtain ⟨B', hB', hB'b⟩ :=
    exists_lt_of_csInf_lt (show {B' : ℝ | T.ExtinctBy B'}.Nonempty from hne) hlt
  obtain ⟨b₀, hb₀, hb₀B, hemp⟩ := hB'
  exact @Surgery.Topology.ObservationTower.empty_absorbing P g T b₀ b hb₀.le hb.le (hb₀B.trans hB'b.le) hemp

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctionTime_le_of_extinctAbove (T : Surgery.Topology.ObservationTower P g) {B : ℝ} (hB : 0 ≤ B)
    (h : T.ExtinctAbove B) : T.extinctionTime ≤ B := by
  have hB1pos : 0 < B + 1 := add_pos_of_nonneg_of_pos hB zero_lt_one
  have hne : {B' : ℝ | T.ExtinctBy B'}.Nonempty :=
    ⟨B + 1, B + 1, hB1pos, le_rfl, h (B + 1) hB1pos (lt_add_one B)⟩
  rw [Surgery.Topology.ObservationTower.extinctionTime, csInf_le_iff (Surgery.Topology.ObservationTower.bddBelow_extinctBySet T) hne]
  intro b hb
  by_contra hlt
  have hBb : B < b := not_le.mp hlt
  obtain ⟨x, hBx, hxb⟩ := exists_between hBb
  have hxpos : 0 < x := lt_of_le_of_lt hB hBx
  have hxS : T.ExtinctBy x := ⟨x, hxpos, le_rfl, h x hxpos hBx⟩
  exact absurd (hb hxS) (not_le.mpr hxb)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctionTime_eq_zero_of_forall_not (T : Surgery.Topology.ObservationTower P g)
    (h : ∀ B : ℝ, ¬ T.ExtinctBy B) : T.extinctionTime = 0 := by
  have hemp : {B : ℝ | T.ExtinctBy B} = ∅ := by
    ext B
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact h B
  rw [Surgery.Topology.ObservationTower.extinctionTime, hemp, Real.sInf_empty]

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctionTime_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier] (g : P.Metric) :
    (Surgery.Topology.RetainedCoreObservationTower.empty P g).toObservationTower.extinctionTime = 0 := by
  refine le_antisymm ?_ (Surgery.Topology.ObservationTower.nonneg_extinctionTime _)
  rw [Surgery.Topology.ObservationTower.extinctionTime, csInf_le_iff (Surgery.Topology.ObservationTower.bddBelow_extinctBySet _) ⟨1, Surgery.Topology.ObservationTower.extinctBy_empty P g one_pos⟩]
  intro b hb
  by_contra hlt
  have hbpos : 0 < b := lt_of_not_ge hlt
  exact absurd (hb (Surgery.Topology.ObservationTower.extinctBy_empty P g (half_pos hbpos))) (not_le.mpr (half_lt_self hbpos))

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.ObservationTower.extinctAbove_neg_one_empty (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) [hP : IsEmpty P.Carrier]
    (g : P.Metric) :
    (Surgery.Topology.RetainedCoreObservationTower.empty P g).toObservationTower.ExtinctAbove (-1) ∧
      ¬ (Surgery.Topology.RetainedCoreObservationTower.empty P g).toObservationTower.extinctionTime ≤ (-1) :=
  ⟨Surgery.Topology.ObservationTower.extinctAbove_empty P g (-1), by
    rw [Surgery.Topology.ObservationTower.extinctionTime_empty P g]
    norm_num⟩

end ObservationTower

theorem hasControlledExtinctionWithin_of_tower_extinctionTime
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (T : Surgery.Topology.RetainedCoreObservationTower
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g)
    (hbfr : T.hasBoundaryFrameReversing) (hctrl : T.hasPoincareStandardDiscarded)
    (hne : ∃ B : ℝ, T.toObservationTower.ExtinctBy B) :
    HasControlledExtinctionWithin M.toClosedOrientedManifold g
      (max 1 (T.toObservationTower.extinctionTime + 1)) :=
  letI : Nonempty (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold
      M.toClosedOrientedManifold).Carrier := M.connected.toNonempty
  hasControlledExtinctionWithin_of_tower_extinctBy T.toObservationTower
    (fun b hb i => (T.hasCutCapCompletion_toObservationTower hbfr b hb i).some)
    (fun b hb i => T.coreInclusionIsSmoothEmbedding_toObservationTower b hb i)
    (fun b hb i => T.poincareStandardDiscarded_toObservationTower hctrl b hb i)
    (Surgery.Topology.ObservationTower.extinctBy_of_extinctAbove T.toObservationTower
      (T.toObservationTower.extinctAbove_extinctionTime hne))

end DifferentialGeometry.RicciFlow.Surgery.Extinction.Families
