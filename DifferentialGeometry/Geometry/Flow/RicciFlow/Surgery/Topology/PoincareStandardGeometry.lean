module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.CutCapCompletion
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.GeometricCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StaticCapChildGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardDiscarded

public section

section DiscardedCoreGeometrySource

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

include G

theorem scalar_gt_protected_of_not_mem_retainedCore
    (x : (H.event i).incoming.terminalRegularOpen)
    (hx : x.1 ∈ (H.event i).transition.trace.tubes.core)
    (hdiscard : (⟨x.1, hx⟩ : (H.event i).transition.trace.tubes.core) ∉
      (H.event i).transition.trace.retainedCore) :
    ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
      metricScalarAt (H.event i).terminal.metric x := by
  apply lt_of_not_ge
  intro hscalar
  obtain ⟨y, hy, heq⟩ := interior_subset (G.protected_interior x hscalar)
  have hyx : y = (⟨x.1, hx⟩ : (H.event i).transition.trace.tubes.core) :=
    Subtype.ext heq
  exact hdiscard (hyx ▸ hy)

theorem scalar_gt_protected_of_presentation_eq_inr
    (x : (H.event i).incoming.terminalRegularOpen)
    (hx : x.1 ∈ (H.event i).transition.trace.tubes.core)
    (d : (H.event i).discarded.Carrier)
    (hdiscard : (H.event i).transition.trace.presentation
      ((H.event i).transition.trace.capping.coreInclusion ⟨x.1, hx⟩) = Sum.inr d) :
    ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
      metricScalarAt (H.event i).terminal.metric x := by
  apply G.scalar_gt_protected_of_not_mem_retainedCore x hx
  rintro ⟨q, hq⟩
  exact Sum.inr_ne_inl (hdiscard.symm.trans hq)

theorem scalar_gt_protected_on_discarded_core_component
    (z : (H.event i).transition.trace.tubes.core)
    (hz : z ∉ (H.event i).transition.trace.retainedCore)
    (x : (H.event i).incoming.terminalRegularOpen)
    (hx : x.1 ∈ (H.event i).transition.trace.tubes.core)
    (hcomponent : ConnectedComponents.mk (⟨x.1, hx⟩ : (H.event i).transition.trace.tubes.core) =
      ConnectedComponents.mk z) :
    ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ <
      metricScalarAt (H.event i).terminal.metric x := by
  apply G.scalar_gt_protected_of_not_mem_retainedCore x hx
  exact (H.event i).transition.trace.connectedComponent_subset_compl_retainedCore z hz
    (ConnectedComponents.coe_eq_coe'.mp hcomponent)

section

theorem exists_late_retained_component_scalar_anchors
    {η : ℝ} (hη : 0 < η) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ z ∈ (H.event i).transition.trace.retainedCore,
        ∃ y : (H.event i).incoming.terminalRegularOpen,
          ∃ hy : y.val ∈ (H.event i).transition.trace.tubes.core,
            ConnectedComponents.mk (⟨y.val, hy⟩ : (H.event i).transition.trace.tubes.core) =
              ConnectedComponents.mk z ∧
            metricScalarAt (H.event i).terminal.metric y ≤
              ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ ∧
            ∀ t ∈ Ioo d (H.time i.succ),
              (H.event i).incoming.flow.scalar t y.val <
                ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ + η := by
  classical
  let _ := (H.event i).transition.core_compact
  let _ := (H.event i).transition.core_locallyConnected
  let C := {c : ConnectedComponents (H.event i).transition.trace.tubes.core //
    ∃ z : (H.event i).transition.trace.tubes.core,
      ConnectedComponents.mk z = c ∧ z ∈ (H.event i).transition.trace.retainedCore}
  have hanchors (c : C) := G.retained_meets_protected c.val c.property
  choose y hy hcomponent hscalar using hanchors
  have hlate (c : C) : ∀ᶠ t in 𝓝[<] H.time i.succ,
      (H.event i).incoming.flow.scalar t (y c).val <
        ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ + η := by
    have hbound : metricScalarAt (H.event i).terminal.metric (y c) <
        ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ + η :=
      (hscalar c).trans_lt (lt_add_of_pos_right _ hη)
    exact ((H.event i).terminal.tendsto_metricScalarAt (y c)).eventually_lt_const hbound
  have hall : ∀ᶠ t in 𝓝[<] H.time i.succ, ∀ c : C,
      (H.event i).incoming.flow.scalar t (y c).val <
        ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ + η :=
    eventually_all.mpr hlate
  obtain ⟨d, hd, hall⟩ :=
    (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset (H.event i).incoming.lt).mp hall
  refine ⟨d, hd, ?_⟩
  intro z hz
  let c : C := ⟨ConnectedComponents.mk z, z, rfl, hz⟩
  exact ⟨y c, hy c, hcomponent c, hscalar c, fun t ht => hall ht c⟩

theorem exists_late_retained_component_scalar_gap
    {η : ℝ} (hη : 0 < η) :
    ∃ d ∈ Ico (H.time i.castSucc) (H.time i.succ),
      ∀ t ∈ Ioo d (H.time i.succ), ∀ C : ℝ, 0 ≤ C →
        ∀ x : (H.stage i.castSucc).Carrier,
          C * (((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ + η) <
            (H.event i).incoming.flow.scalar t x →
          ∀ z ∈ (H.event i).transition.trace.retainedCore,
            ∃ y : (H.event i).transition.trace.tubes.core,
              ConnectedComponents.mk y = ConnectedComponents.mk z ∧
              C * (H.event i).incoming.flow.scalar t y.val <
                (H.event i).incoming.flow.scalar t x := by
  obtain ⟨d, hd, hanchors⟩ := G.exists_late_retained_component_scalar_anchors hη
  refine ⟨d, hd, ?_⟩
  intro t ht C hC x hx z hz
  obtain ⟨y, hy, hcomponent, _, hscalar⟩ := hanchors z hz
  refine ⟨⟨y.val, hy⟩, hcomponent, ?_⟩
  exact (mul_le_mul_of_nonneg_left (hscalar t ht).le hC).trans_lt hx

end

end GeometricCutoffRecord

end DifferentialGeometry.RicciFlow.Surgery.Topology

end

end DiscardedCoreGeometrySource

section PoincareStandardDiscardedSource

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace FiniteCutCapTrace

theorem poincareControlled_of_componentwiseConnectedSumStandardFactor (T : FiniteCutCapTrace.{u})
    (h : ∀ i : Fin T.eventCount,
      (T.transition i).discarded.componentwiseConnectedSumStandardFactor) :
    T.poincareControlled :=
  fun i => (T.transition i).poincareControlled_of_componentwiseConnectedSumStandardFactor (h i)

theorem poincareControlled_of_componentwiseStandardFactor (T : FiniteCutCapTrace.{u})
    (h : ∀ i : Fin T.eventCount, (T.transition i).discarded.componentwiseStandardFactor) :
    T.poincareControlled :=
  poincareControlled_of_componentwiseConnectedSumStandardFactor T
    (fun i => componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      (T.transition i).discarded (h i))

end FiniteCutCapTrace

end DifferentialGeometry.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.poincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor
    (E : EventData.MetricCutCapEvent P Q a s)
    (h : E.discarded.toClosedOrientedManifold.componentwiseConnectedSumStandardFactor) :
    E.poincareStandardDiscarded :=
  fun q => Topology.componentwise_isPoincareStandard_of_componentwiseConnectedSumStandardFactor
    E.discarded.toClosedOrientedManifold h q

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.poincareStandardDiscarded_of_componentwiseStandardFactor
    (E : EventData.MetricCutCapEvent P Q a s)
    (h : E.discarded.toClosedOrientedManifold.componentwiseStandardFactor) :
    E.poincareStandardDiscarded :=
  EventData.MetricCutCapEvent.poincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor E
    (Topology.componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      E.discarded.toClosedOrientedManifold h)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.poincareStandardDiscarded_of_isEmpty_discarded (E : EventData.MetricCutCapEvent P Q a s)
    [IsEmpty E.discarded.Carrier] : E.poincareStandardDiscarded := by
  have hC : IsEmpty (ConnectedComponents E.discarded.Carrier) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  exact fun q => (hC.false q).elim

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.poincareStandardDiscarded_iff_transition_poincareControlled
    (E : EventData.MetricCutCapEvent P Q a s) (hc : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion E.transition) :
    E.poincareStandardDiscarded ↔
      (DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion.Defs.SphericalCutCapTransition.ofSmoothCutCapTransition
        E.transition hc).poincareControlled :=
  Iff.rfl

end MetricCutCapEvent

namespace RetainedCoreObservationTower

variable {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem hasPoincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor
    (T : RetainedCoreObservationTower P g)
    (h : ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
      ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold
        |>.componentwiseConnectedSumStandardFactor) :
    T.hasPoincareStandardDiscarded :=
  fun n j => EventData.MetricCutCapEvent.poincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor
    ((T.history n).coreEvent j).toMetricCutCapEvent (h n j)

theorem hasPoincareStandardDiscarded_of_componentwiseStandardFactor
    (T : RetainedCoreObservationTower P g)
    (h : ∀ (n : ℕ) (j : Fin (T.history n).eventCount),
      ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold
        |>.componentwiseStandardFactor) :
    T.hasPoincareStandardDiscarded :=
  hasPoincareStandardDiscarded_of_componentwiseConnectedSumStandardFactor T
    (fun n j => Topology.componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      ((T.history n).coreEvent j).toMetricCutCapEvent.discarded.toClosedOrientedManifold (h n j))

end RetainedCoreObservationTower

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery

universe u

open DifferentialGeometry.RicciFlow.Surgery.Topology

namespace FiniteSurgeryHistory

theorem poincareControlled_of_componentwiseConnectedSumStandardFactor
    (H : FiniteSurgeryHistory.{u})
    (h : ∀ i : Fin H.eventCount,
      (H.event i).transition.discarded.componentwiseConnectedSumStandardFactor) :
    H.poincareControlled :=
  fun i C => DifferentialGeometry.Topology.componentwise_isPoincareStandard_of_componentwiseConnectedSumStandardFactor
    (H.event i).transition.discarded (h i) C

theorem poincareControlled_of_componentwiseStandardFactor (H : FiniteSurgeryHistory.{u})
    (h : ∀ i : Fin H.eventCount,
      (H.event i).transition.discarded.componentwiseStandardFactor) :
    H.poincareControlled :=
  poincareControlled_of_componentwiseConnectedSumStandardFactor H
    (fun i => DifferentialGeometry.Topology.componentwiseConnectedSumStandardFactor_of_componentwiseStandardFactor
      (H.event i).transition.discarded (h i))

end FiniteSurgeryHistory

end DifferentialGeometry.RicciFlow.Surgery

end

end PoincareStandardDiscardedSource

