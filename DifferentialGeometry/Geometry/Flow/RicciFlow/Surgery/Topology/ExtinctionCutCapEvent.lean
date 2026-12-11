module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Extinction.Families.TowerExtinctionHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ClosedSlabExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ControlledExtinctionTimeBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ExtinctEventModelConstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SmoothCutCapFrameReversing
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalCurvatureBound
public import DifferentialGeometry.Topology.Compactness.LocallyUniformBound
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SphericalCappingCompletion

import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Order.Notation
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Neighborhoods
import all Mathlib.Topology.Order.DenselyOrdered
import all Mathlib.Topology.Order.OrderClosed

@[expose] public section
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.not_isEmpty_stage_of_ne_last (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) (hj : j ≠ Fin.last H.eventCount) :
    ¬ IsEmpty (H.stage j).Carrier := by
  intro h
  exact hj (letI := h; EventData.ObservedHistory.empty_stage_is_last H j)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.nonempty_stage_of_ne_last (H : EventData.ObservedHistory.{u})
    (j : Fin (H.eventCount + 1)) (hj : j ≠ Fin.last H.eventCount) :
    Nonempty (H.stage j).Carrier :=
  not_isEmpty_iff.mp (EventData.ObservedHistory.not_isEmpty_stage_of_ne_last H j hj)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.nonempty_discarded_of_isEmpty_output
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (hQ : IsEmpty Q.Carrier) : Nonempty E.discarded.Carrier :=
  E.transition.nonempty_output_piece.resolve_left fun h => hQ.false h.some

theorem RetainedCoreEvent.nonempty_discarded_of_isEmpty_output
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} (E : RetainedCoreEvent P Q a s)
    (hQ : IsEmpty Q.Carrier) : Nonempty E.discarded.Carrier :=
  E.transition.nonempty_output_piece.resolve_left fun h => hQ.false h.some

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.exists_extinctionEvent_of_isExtinctAtHorizon (H : EventData.ObservedHistory.{u})
    [Nonempty (H.stage 0).Carrier] (hempty : H.IsExtinctAtHorizon) :
    ∃ i : Fin H.eventCount, i.succ = Fin.last H.eventCount ∧
      Nonempty (H.stage i.castSucc).Carrier ∧ IsEmpty (H.stage i.succ).Carrier ∧
      Nonempty (H.event i).discarded.Carrier := by
  have hlast : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := hempty
  have hn : 0 < H.eventCount := @EventData.ObservedHistory.eventCount_pos_of_empty H _ hlast
  let i : Fin H.eventCount := ⟨H.eventCount - 1, by omega⟩
  have hsucc : i.succ = Fin.last H.eventCount := by
    apply Fin.ext
    change H.eventCount - 1 + 1 = H.eventCount
    omega
  refine ⟨i, hsucc, H.incoming_nonempty i, ?_, ?_⟩
  · rw [hsucc]
    exact hempty
  · exact (H.event i).nonempty_discarded_of_isEmpty_output (by rw [hsucc]; exact hempty)

namespace RetainedCoreEvent

def extinctionHistory {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s)
    (E : RetainedCoreEvent P Q 0 s) : RetainedCoreHistory.{u} where
  horizon := s
  horizon_nonneg := hs.le
  eventCount := 1
  time := Fin.cons 0 (fun _ : Fin 1 => s)
  time_strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  time_zero := rfl
  time_le_horizon := le_rfl
  stage := Fin.cons P (fun _ : Fin 1 => Q)
  initialMetric := Fin.cons (E.incoming.flow.metric 0) (fun _ : Fin 1 => E.outputMetric)
  coreEvent := Fin.cons E (fun i : Fin 0 => Fin.elim0 i)
  event_initial := by
    intro i
    fin_cases i
    rfl
  event_output := by
    intro i
    fin_cases i
    rfl
  finalSlab := fun h => absurd h (lt_irrefl s)
  horizon_slab_initial_metric := fun h => absurd h (lt_irrefl s)

theorem extinctionHistory_stage_last {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s)
    (E : RetainedCoreEvent P Q 0 s) :
    (extinctionHistory hs E).stage (Fin.last (extinctionHistory hs E).eventCount) = Q := rfl

end RetainedCoreEvent

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (a : ℝ) :
    ∃ s : ℝ, a < s ∧ ∃ G : P.IncomingSlab a s,
      Nonempty G.TerminalLimitMetric ∧ G.flow.metric a = g := by
  obtain ⟨b, hab, S, hS⟩ := exists_closedSlab_of_metric P g a
  exact ⟨b, hab, S.restrictIncoming le_rfl S.lt le_rfl,
    ⟨DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.endpointTerminalLimitMetric P S⟩, hS⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_retainedCoreEvent_of_isEmpty_output_of_attaching_eq_refl
    {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (h : ∀ b, X.attaching b = Diffeomorph.refl (𝓡 2) (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) ∞)
    (hout : (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalTubeSystem.ofSmoothCutCapTransition X)
      |>.outwardNormalFirstIsStandardSphereOrientation)
    (g : P.Metric) :
    ∃ (s : ℝ) (_ : 0 < s) (E : RetainedCoreEvent P Q 0 s),
      E.incoming.flow.metric 0 = g ∧ E.transition.boundaryFrameReversing ∧
        E.toMetricCutCapEvent.hasCutCapCompletion := by
  obtain ⟨s, hs, G, hL, hmet⟩ :=
    DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric P g 0
  let E : RetainedCoreEvent P Q 0 s :=
    RetainedCoreEvent.ofEmptyOutput X G hL.some (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.metricOfIsEmpty Q)
  exact ⟨s, hs, E, hmet, X.boundaryFrameReversing_of_attaching_eq_refl h hout,
    E.toMetricCutCapEvent_hasCutCapCompletion_of_attaching_eq_refl h hout⟩

theorem hasControlledExtinctionWithin_mono
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier} {B B' : ℝ} (hBB' : B ≤ B') :
    HasControlledExtinctionWithin M g B → HasControlledExtinctionWithin M g B' :=
  fun ⟨W, hW⟩ => ⟨W, hW.trans hBB'⟩

theorem exists_hasControlledExtinctionWithin_iff_nonempty
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier) :
    (∃ B : ℝ, HasControlledExtinctionWithin M g B) ↔
      Nonempty (PoincareControlledExtinction M g) :=
  ⟨fun ⟨_, h⟩ => nonempty_poincareControlledExtinction_of_hasControlledExtinctionWithin h,
    fun ⟨W⟩ => ⟨W.time, ⟨W, le_rfl⟩⟩⟩

theorem exists_pos_hasControlledExtinctionWithin_of_nonempty
    (M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    (h : Nonempty (PoincareControlledExtinction M g)) :
    ∃ B : ℝ, 0 < B ∧ HasControlledExtinctionWithin M g B :=
  h.elim fun W => ⟨W.time, W.time_pos, ⟨W, le_rfl⟩⟩

theorem hasControlledExtinctionWithin_pos
    {M : DifferentialGeometry.Topology.ClosedOrientedManifold.{u} 3}
    {g : SmoothRiemannianMetric (𝓡 3) M.Carrier} {B : ℝ}
    (h : HasControlledExtinctionWithin M g B) : 0 < B :=
  lt_of_not_ge fun hB => not_hasControlledExtinctionWithin_of_nonpos hB h

theorem hasControlledExtinctionWithin_of_retainedCoreHistory_time
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (H : RetainedCoreHistory.{u})
    [Nonempty P.Carrier]
    (A : InitialIdentification P g H.toHistory)
    (hbfr : ∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing)
    (hctrl : ∀ i : Fin H.eventCount,
      (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded)
    (hempty : IsEmpty (H.stage (Fin.last H.eventCount)).Carrier) :
    HasControlledExtinctionWithin P.toClosedOrientedManifold g
      (H.time (Fin.last H.eventCount)) :=
  hasControlledExtinctionWithin_of_observedHistory P g H.toHistory A
    (fun i => ((H.coreEvent i).toMetricCutCapEvent_hasCutCapCompletion (hbfr i)).some)
    (fun i => (H.coreEvent i).toMetricCutCapEvent_coreInclusionIsSmoothEmbedding)
    hctrl hempty le_rfl

namespace RetainedCoreEvent

theorem extinctionHistory_time_last {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s)
    (E : RetainedCoreEvent P Q 0 s) :
    (extinctionHistory hs E).time (Fin.last (extinctionHistory hs E).eventCount) = s := rfl

private def extinctionHistory_initial {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {s : ℝ} (hs : 0 < s) (E : RetainedCoreEvent P Q 0 s)
    (hm : E.incoming.flow.metric 0 = g) :
    InitialIdentification P g (extinctionHistory hs E).toHistory := by
  refine ⟨Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier ∞,
    Topology.ThreeManifold.preservesTangentOrientation_refl P.orientation, ?_⟩
  intro x v w
  change (E.incoming.flow.metric 0).inner x
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (id : P.Carrier → P.Carrier) x v)
    (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (id : P.Carrier → P.Carrier) x w) = g.inner x v w
  rw [mfderiv_id, hm]
  rfl

theorem hasControlledExtinctionWithin_of_extinctionEvent
    (M : DifferentialGeometry.Topology.ConnectedClosedOrientedManifold.{u} 3)
    (g : SmoothRiemannianMetric (𝓡 3) M.Carrier)
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ} (hs : 0 < s) (hQ : IsEmpty Q.Carrier)
    (E : RetainedCoreEvent
      (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) Q 0 s)
    (hm : E.incoming.flow.metric 0 = g)
    (hbfr : E.transition.boundaryFrameReversing)
    (hctrl : E.toMetricCutCapEvent.poincareStandardDiscarded)
    {B : ℝ} (hB : s ≤ B) :
    HasControlledExtinctionWithin M.toClosedOrientedManifold g B := by
  refine hasControlledExtinctionWithin_mono (B := s) (B' := B) hB ?_
  refine @hasControlledExtinctionWithin_of_retainedCoreHistory_time
    (DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ofClosedOrientedManifold M.toClosedOrientedManifold) g
    (extinctionHistory hs E) M.connected.toNonempty (extinctionHistory_initial hs E hm)
    (fun i => ?_) (fun i => ?_) ?_
  · fin_cases i
    exact hbfr
  · fin_cases i
    exact hctrl
  · rw [extinctionHistory_stage_last hs E]
    exact hQ

end RetainedCoreEvent

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.not_singularEndpoint {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {u v : ℝ} (G : P.ClosedSlab u v) :
    ¬ (G.restrictIncoming le_rfl G.lt le_rfl).SingularEndpoint :=
  fun h => DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_ne_univ_of_singularEndpoint _
    h (G.terminalRegularRegion_eq_univ P)

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end
section

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Topology

def boundaryFrameReversingData (P : ThreeManifold.EventData.OrientedThreeStage.{u})
    (T : SphericalTubeSystem P.toClosedOrientedManifold)
    (attaching : T.Boundary → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : Prop :=
  ∀ (b : T.Boundary) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace (𝓡 2) z),
    let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        P.toClosedOrientedManifold.Carrier :=
      T.boundarySphere b ∘ attaching b
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 3) (f z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    let d := mfderiv (𝓡 2) (𝓡 3) f z
    let e := mfderiv (𝓡 2) (𝓡 3)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) z
    (0 < ((P.toClosedOrientedManifold.orientation.orientation (f z)).someBasis (by
      change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)).det
      (Fin.cons (T.outwardVector b (attaching b z))
          (Fin.cons (d v) (Fin.cons (d w) ![])))) ↔
      (if b.2 then (1 : ℝ) else -1) *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (Fin.cons z.1 (Fin.cons (e v) (Fin.cons (e w) ![]))) < 0

namespace OrientedThreeStage

variable {P : ThreeManifold.EventData.OrientedThreeStage.{u}}

namespace IncomingSlab

variable {a s : ℝ} (G : P.IncomingSlab a s)

def _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.HasTerminalCurvatureBound : Prop :=
  ∃ a' ∈ Ico a s, ∃ K : ℝ, 0 ≤ K ∧
    ∀ x : P.Carrier, ∀ t ∈ Ico a' s, G.riemannNorm t x ≤ K

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound
    (h : G.HasTerminalCurvatureBound) : G.terminalRegularRegion = univ := by
  obtain ⟨a', ha', K, hK, hb⟩ := h
  apply eq_univ_of_forall
  intro x
  exact ⟨univ, isOpen_univ, mem_univ x, a', ha', K, hK, fun y _ t ht => hb y t ht⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.hasTerminalCurvatureBound_of_terminalRegularRegion_eq_univ
    (h : G.terminalRegularRegion = univ) : G.HasTerminalCurvatureBound := by
  have hloc : ∀ x : P.Carrier, ∃ U ∈ 𝓝 x, ∃ d ∈ Ico a s, ∃ K : ℝ,
      ∀ t ∈ Ioo d s, ∀ y ∈ U, G.riemannNorm t y ≤ K := by
    intro x
    have hx : x ∈ G.terminalRegularRegion := by
      rw [h]
      exact mem_univ x
    obtain ⟨U, hU, hxU, d, hd, K, _hK, hb⟩ := hx
    exact ⟨U, hU.mem_nhds hxU, d, hd, K, fun t ht y hy => hb y hy t ⟨ht.1.le, ht.2⟩⟩
  obtain ⟨d, hd, K, hK⟩ :=
    DifferentialGeometry.Topology.exists_forall_le_of_locally_eventually_le
      (X := P.Carrier) (f := fun t y => G.riemannNorm t y) (a := a) (s := s) G.lt hloc
  let e : ℝ := (d + s) / 2
  have hde : d < e := by dsimp [e]; linarith [hd.2]
  have hes : e < s := by dsimp [e]; linarith [hd.2]
  refine ⟨e, ⟨hd.1.trans hde.le, hes⟩, max K 0, le_max_right _ _, ?_⟩
  intro y t ht
  exact (hK t ⟨hde.trans_le ht.1, ht.2⟩ y).trans (le_max_left _ _)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_eq_univ_iff_hasTerminalCurvatureBound :
    G.terminalRegularRegion = univ ↔ G.HasTerminalCurvatureBound :=
  ⟨G.hasTerminalCurvatureBound_of_terminalRegularRegion_eq_univ,
    G.terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.not_hasTerminalCurvatureBound_of_singularEndpoint (h : G.SingularEndpoint) :
    ¬ G.HasTerminalCurvatureBound := by
  rintro ⟨a', ha', K, hK, hb⟩
  obtain ⟨t, ht, x, hx⟩ := h (K + 1) (by linarith) a' ha'
  exact absurd (hb x t ⟨ht.1.le, ht.2⟩) (not_le.mpr (by linarith))

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.hasTerminalCurvatureBound_of_forall_bound_Icc
    {a' : ℝ} (ha' : a' ∈ Ico a s) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x : P.Carrier, ∀ t ∈ Icc a' s, G.riemannNorm t x ≤ K) :
    G.HasTerminalCurvatureBound :=
  ⟨a', ha', K, hK, fun x t ht => h x t ⟨ht.1, ht.2.le⟩⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.le_riemannNorm_at_right_of_hasTerminalCurvatureBound
    (h : G.HasTerminalCurvatureBound) {x : P.Carrier}
    (hcont : Tendsto (fun t : ℝ => G.riemannNorm t x) (𝓝[<] s) (𝓝 (G.riemannNorm s x))) :
    ∃ K : ℝ, 0 ≤ K ∧ G.riemannNorm s x ≤ K := by
  obtain ⟨a', ha', K, hK, hb⟩ := h
  exact ⟨K, hK, le_of_tendsto hcont (by
    filter_upwards [Ioo_mem_nhdsLT ha'.2] with t ht
    exact hb x t ⟨ht.1.le, ht.2⟩)⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.subset_terminalRegularRegion_of_forall_bound_Icc
    {U : Set P.Carrier} (hU : IsOpen U) {a' : ℝ} (ha' : a' ∈ Ico a s) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y ∈ U, ∀ t ∈ Icc a' s, G.riemannNorm t y ≤ K) :
    U ⊆ G.terminalRegularRegion := by
  intro y hy
  exact ⟨U, hU, hy, a', ha', K, hK, fun z hz t ht => h z hz t ⟨ht.1, ht.2.le⟩⟩

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.mapsTo_terminalRegularRegion_of_hasTerminalCurvatureBound
    (h : G.HasTerminalCurvatureBound) {A : Type*} (f : A → P.Carrier) (u : Set A) :
    MapsTo f u G.terminalRegularRegion := by
  rw [G.terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound h]
  exact fun _ _ => Set.mem_univ _

end IncomingSlab

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.ClosedSlab.hasTerminalCurvatureBound {u v : ℝ} (G : P.ClosedSlab u v) :
    (G.restrictIncoming le_rfl G.lt le_rfl).HasTerminalCurvatureBound :=
  (ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.terminalRegularRegion_eq_univ_iff_hasTerminalCurvatureBound _).mp
    (G.terminalRegularRegion_eq_univ P)

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.hasTerminalCurvatureBound_of_eq_closedSlabRestriction {u v : ℝ}
    (H : P.ClosedSlab u v) {G' : P.IncomingSlab u v}
    (h : H.restrictIncoming le_rfl H.lt le_rfl = G') : G'.HasTerminalCurvatureBound :=
  h ▸ H.hasTerminalCurvatureBound

namespace SmoothCutCapTransition

variable {P Q D N : ThreeManifold.EventData.OrientedThreeStage.{u}}

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.SmoothCutCapTransition.retained_terminal_of_hasTerminalCurvatureBound (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    {a s : ℝ} (G : P.IncomingSlab a s) (h : G.HasTerminalCurvatureBound) :
    ∀ x : X.trace.tubes.core, x ∈ X.trace.retainedCore → x.1 ∈ G.terminalRegularRegion :=
  fun x _ => by
    rw [G.terminalRegularRegion_eq_univ_of_hasTerminalCurvatureBound h]
    exact Set.mem_univ x.1

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.SmoothCutCapTransition.boundaryFrameReversing_of_isEmpty_index (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N)
    [IsEmpty X.trace.tubes.Index] : X.boundaryFrameReversing :=
  haveI : IsEmpty (ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalTubeSystem.ofSmoothCutCapTransition X).Index := ‹_›
  fun b _ _ _ => isEmptyElim b.1

theorem _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.SmoothCutCapTransition.boundaryFrameReversing_iff_data (X : ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) :
    X.boundaryFrameReversing ↔
      boundaryFrameReversingData P (ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalTubeSystem.ofSmoothCutCapTransition X)
        X.attaching :=
  Iff.rfl

end SmoothCutCapTransition

end OrientedThreeStage

end DifferentialGeometry.RicciFlow.Surgery.Topology
end
end

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem nonempty_metricCutCapEvent_of_isEmpty_output
    {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (g : P.Metric) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ Nonempty (EventData.MetricCutCapEvent P Q a b) := by
  obtain ⟨b, hab, G, hL, -⟩ := _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric P g a
  exact ⟨b, hab,
    (EventData.MetricCutCapEvent.nonempty_iff_of_isEmpty_output (P := P) (Q := Q) (a := a) (s := b)).mpr
      ⟨D, N, X, G, hL, DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty X⟩⟩

theorem nonempty_retainedCoreEvent_of_isEmpty_output
    {P Q D N : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D N) [IsEmpty Q.Carrier]
    (g : P.Metric) (a : ℝ) :
    ∃ b : ℝ, a < b ∧ Nonempty (RetainedCoreEvent P Q a b) := by
  obtain ⟨b, hab, G, hL, -⟩ := _root_.DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.exists_incomingSlab_terminalLimitMetric_of_metric P g a
  exact ⟨b, hab,
    (RetainedCoreEvent.nonempty_iff_of_isEmpty_output (P := P) (Q := Q) (a := a) (s := b)).mpr
      ⟨D, N, X, G, hL, DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition.retainedCore_eq_empty_of_isEmpty X⟩⟩

namespace RetainedCoreEvent

theorem exists_extinctHistory {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {s : ℝ} (hs : 0 < s)
    (hQ : IsEmpty Q.Carrier) (E : RetainedCoreEvent P Q 0 s)
    (hm : E.incoming.flow.metric 0 = g)
    (hbfr : E.transition.boundaryFrameReversing)
    (hctrl : E.toMetricCutCapEvent.poincareStandardDiscarded) :
    ∃ (H : RetainedCoreHistory.{u}) (_ : InitialIdentification P g H.toHistory),
      H.eventCount = 1 ∧
      (∀ i : Fin H.eventCount, (H.coreEvent i).transition.boundaryFrameReversing) ∧
      (∀ i : Fin H.eventCount,
        (H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded) ∧
      IsEmpty (H.stage (Fin.last H.eventCount)).Carrier := by
  refine ⟨extinctionHistory hs E, ?_, rfl, ?_, ?_, ?_⟩
  · refine ⟨Diffeomorph.refl DifferentialGeometry.Topology.Manifold.Background.ThreeModel P.Carrier ∞,
      Topology.ThreeManifold.preservesTangentOrientation_refl P.orientation, ?_⟩
    intro x v w
    change (E.incoming.flow.metric 0).inner x
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (id : P.Carrier → P.Carrier) x v)
      (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (id : P.Carrier → P.Carrier) x w) = g.inner x v w
    rw [mfderiv_id, hm]
    rfl
  · intro i
    fin_cases i
    exact hbfr
  · intro i
    fin_cases i
    exact hctrl
  · rw [extinctionHistory_stage_last]
    exact hQ

end RetainedCoreEvent

namespace RetainedCoreHistory

theorem appendEventCompatible_of_finalSlab_eq_closedPrefix (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hhor : H.horizon < s)
    (hcap : ∀ hh : H.time (Fin.last H.eventCount) < H.horizon,
      H.finalSlab hh = E.incoming.closedPrefix H.horizon hh hhor) :
    H.appendEventCompatible E := by
  intro hh τ _
  rw [hcap hh]
  rfl

theorem nonempty_eventMasterFlow_of_finalSlab_eq_closedPrefix (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hne : H.time (Fin.last H.eventCount) < H.horizon) (hhor : H.horizon < s)
    (hcap : ∀ hh : H.time (Fin.last H.eventCount) < H.horizon,
      H.finalSlab hh = E.incoming.closedPrefix H.horizon hh hhor) :
    Nonempty (H.eventMasterFlow E) :=
  exists_eventMasterFlow_of_appendEventCompatible H E hne
    (H.appendEventCompatible_of_finalSlab_eq_closedPrefix E hhor hcap)

theorem appendEvent_isPrefixOf_of_finalSlab_eq_closedPrefix (H : RetainedCoreHistory.{u})
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) (hhor : H.horizon < s)
    (hcap : ∀ hh : H.time (Fin.last H.eventCount) < H.horizon,
      H.finalSlab hh = E.incoming.closedPrefix H.horizon hh hhor) :
    (H.toHistory).IsPrefixOf (H.appendEvent hs E hinit).toHistory :=
  appendEvent_isPrefixOf H hs E hinit hhor
    (H.appendEventCompatible_of_finalSlab_eq_closedPrefix E hhor hcap)

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
