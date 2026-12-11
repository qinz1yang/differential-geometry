module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckFields
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornMetricEvent
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.InitialTerminalRegionCompletion
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteProtectedCoreEvent
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransitionInstance
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalSphericalRegion
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegion
public import DifferentialGeometry.Topology.ThreeManifold.SphericalRegionOpen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalScalarSeparation
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.FiniteProtectedCoreEvent
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

open DifferentialGeometry.RicciFlow.Surgery.Topology (retained_image_eq_of_trace_heq retained_image_of_buffered_finite_caps)

noncomputable section

open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal Topology
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Contract

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

section

open DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab

theorem exists_initialTerminalRegion_with_empty_boundary_of_compact_low_components
    (D : OneStepIncoming.{u}) {ε Λ r : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hΛ : 1 ≤ Λ)
    (hr : 0 < r) (hradius : r = D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)
    (hcompact : ∀ c : ConnectedComponents D.slab.terminalRegularOpen,
      ∀ x : D.slab.terminalRegularOpen,
      ConnectedComponents.mk x = c → metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ →
        IsCompact (connectedComponent x)) :
    ∃ R : InitialTerminalRegion D ε Λ,
      ∀ c : {c // c ∈ R.component}, IsEmpty (R.core c).Boundary := by
  classical
  let component : Set (ConnectedComponents D.slab.terminalRegularOpen) :=
    {c | ∃ x : D.slab.terminalRegularOpen,
      ConnectedComponents.mk x = c ∧ metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹}
  have hcomponent_finite : component.Finite := by
    exact D.terminal.finite_components_meeting_scalar_sublevel ((r ^ 2)⁻¹)
  have hrep (c : {c // c ∈ component}) :
      ∃ x : D.slab.terminalRegularOpen,
        ConnectedComponents.mk x = c.1 ∧ metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ := c.2
  let rep : ∀ c : {c // c ∈ component}, D.slab.terminalRegularOpen :=
    fun c => Classical.choose (hrep c)
  have hrep_spec (c : {c // c ∈ component}) :
      ConnectedComponents.mk (rep c) = c.1 ∧
        metricScalarAt D.terminal.metric (rep c) ≤ (r ^ 2)⁻¹ :=
    Classical.choose_spec (hrep c)
  have hcore (c : {c // c ∈ component}) :
      ∃ S : DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion D.stage,
        S.region = Subtype.val '' connectedComponent (rep c) ∧ IsEmpty S.Boundary ∧
        S.interiorImage = Subtype.val '' connectedComponent (rep c) ∧
        ∀ x : D.slab.terminalRegularOpen,
          ConnectedComponents.mk x = ConnectedComponents.mk (rep c) →
            x.val ∈ interior S.region := by
    obtain ⟨S, hregion, hboundary, hinterior⟩ :=
      exists_smoothSphericalRegion_of_isCompact_connectedComponent (rep c)
        (hcompact c.1 (rep c) (hrep_spec c).1 (hrep_spec c).2)
    refine ⟨S, hregion, hboundary, hinterior, ?_⟩
    intro x hx
    apply DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion.interiorImage_subset_interior S
    rw [hinterior]
    exact ⟨x, ConnectedComponents.coe_eq_coe'.mp hx, rfl⟩
  let core : {c // c ∈ component} → DifferentialGeometry.Topology.ThreeManifold.SmoothSphericalRegion D.stage :=
    fun c => Classical.choose (hcore c)
  have hcore_spec (c : {c // c ∈ component}) :
      (core c).region = Subtype.val '' connectedComponent (rep c) ∧
      IsEmpty (core c).Boundary ∧
      (core c).interiorImage = Subtype.val '' connectedComponent (rep c) ∧
      ∀ x : D.slab.terminalRegularOpen,
        ConnectedComponents.mk x = ConnectedComponents.mk (rep c) →
          x.val ∈ interior (core c).region :=
    Classical.choose_spec (hcore c)
  have hcore_terminal : ∀ c, (core c).region ⊆ D.slab.terminalRegularRegion := by
    intro c x hx
    rw [hcore_spec c |>.1] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact y.property
  have hcore_component : ∀ c (x : (core c).region),
      ConnectedComponents.mk (⟨x.1, hcore_terminal c x.2⟩ : D.slab.terminalRegularOpen) = c.1 := by
    intro c x
    have hximage : x.1 ∈ Subtype.val '' connectedComponent (rep c) :=
      (hcore_spec c).1 ▸ x.2
    obtain ⟨y, hy, hxy⟩ := hximage
    have hyid : ConnectedComponents.mk y = ConnectedComponents.mk (rep c) :=
      ConnectedComponents.coe_eq_coe'.mpr hy
    have hxy' : (⟨x.1, hcore_terminal c x.2⟩ : D.slab.terminalRegularOpen) = y := by
      apply Subtype.ext
      exact hxy.symm
    rw [hxy']
    exact hyid.trans (hrep_spec c).1
  have hlow_mem_interior : ∀ c (x : D.slab.terminalRegularOpen),
      ConnectedComponents.mk x = c.1 → metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ →
        x.1 ∈ interior (core c).region := by
    intro c x hxid hlow
    exact (hcore_spec c).2.2.2 x (hxid.trans (hrep_spec c).1.symm)
  have hneck : ∀ c, TerminalNeckFrontier D (core c) ε := by
    intro c
    let _ : IsEmpty (core c).Boundary := (hcore_spec c).2.1
    refine {
      chart := fun b => isEmptyElim b
      level := fun b => isEmptyElim b
      level_mem := fun b => isEmptyElim b
      chart_domain := fun b y t ht => isEmptyElim b
      boundary_eq := fun b y hy => isEmptyElim b
      metric_close := ?_
      collar := fun b => isEmptyElim b
      collarSign := fun b => isEmptyElim b
      collar_sign_unit := fun b => isEmptyElim b
      collar_chart := fun b => isEmptyElim b
      collar_region := fun b => isEmptyElim b }
    exact ⟨ε / 2, by linarith, fun b => isEmptyElim b⟩
  refine ⟨{
    epsilon_pos := hε
    epsilon_lt_one := hε1
    Lambda_ge_one := hΛ
    coreRadius := r
    coreRadius_pos := hr
    coreRadius_eq := hradius
    component := component
    component_finite := hcomponent_finite
    component_iff_meets_low := by intro c; rfl
    core := core
    core_terminal := hcore_terminal
    core_component := hcore_component
    low_mem_interior := hlow_mem_interior
    neckFrontier := hneck
    boundary_scalar := ?_ }, ?_⟩
  · intro c b y
    let _ : IsEmpty (core c).Boundary := (hcore_spec c).2.1
    exact isEmptyElim b
  · intro c
    exact (hcore_spec c).2.1

theorem exists_initialTerminalRegion_of_compact_low_components
    (D : OneStepIncoming.{u}) {ε Λ r : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hΛ : 1 ≤ Λ)
    (hr : 0 < r) (hradius : r = D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)
    (hcompact : ∀ c : ConnectedComponents D.slab.terminalRegularOpen,
      ∀ x : D.slab.terminalRegularOpen,
      ConnectedComponents.mk x = c → metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ →
        IsCompact (connectedComponent x)) :
    Nonempty (InitialTerminalRegion D ε Λ) := by
  obtain ⟨R, _⟩ := exists_initialTerminalRegion_with_empty_boundary_of_compact_low_components
    D hε hε1 hΛ hr hradius hcompact
  exact ⟨R⟩

theorem exists_terminalCorePresentation_of_compact_low_components
    (D : OneStepIncoming.{u}) {ε Λ r : ℝ}
    (hε : 0 < ε) (hΛ : 1 ≤ Λ)
    (hr : 0 < r) (hradius : r = D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)
    (hcompact : ∀ c : ConnectedComponents D.slab.terminalRegularOpen,
      ∀ x : D.slab.terminalRegularOpen,
      ConnectedComponents.mk x = c → metricScalarAt D.terminal.metric x ≤ (r ^ 2)⁻¹ →
        IsCompact (connectedComponent x)) :
    ∃ P : TerminalCorePresentation D ε Λ, ∀ c, IsEmpty (P.hornIndex c) := by
  obtain ⟨R, hboundary⟩ := exists_initialTerminalRegion_with_empty_boundary_of_compact_low_components
    D (ε := min ε (1 / 2)) (lt_min hε (by norm_num))
      ((min_le_right ε (1 / 2)).trans_lt (by norm_num)) hΛ hr hradius hcompact
  obtain ⟨P, _, _, _, hhorns⟩ := R.exists_terminalCorePresentation_of_isEmpty_boundary hboundary
  exact ⟨P.monoEpsilon (min_le_left _ _), hhorns⟩

end

theorem exists_metricCutCapEvent_of_compact_low_components
    (D : OneStepIncoming.{u})
    (hcompact : ∀ x : D.slab.terminalRegularOpen,
      metricScalarAt D.terminal.metric x ≤
        ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime) ^ 2)⁻¹ →
      IsCompact (connectedComponent x)) :
    ∃ (Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (E : EventData.MetricCutCapEvent D.stage Q D.startTime D.endTime),
      E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
      IsEmpty E.transition.trace.tubes.Index ∧
      E.old = E.transition.trace.retainedCore ∧ E.transition.boundaryFrameReversing ∧
      (∀ a : ℝ, 0 < a →
        (∀ x : E.incoming.terminalRegularOpen, InFixedHamiltonIveyRegion E.terminal.metric a x) →
        ∀ x : Q.Carrier, InFixedHamiltonIveyRegion E.outputMetric a x) ∧
      (∀ L : ℝ, L ≤ 0 →
        (∀ x : E.incoming.terminalRegularOpen, L ≤ metricScalarAt E.terminal.metric x) →
        ∀ x : Q.Carrier, L ≤ metricScalarAt E.outputMetric x) ∧
      (∀ x : D.slab.terminalRegularOpen,
        metricScalarAt D.terminal.metric x ≤
          ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime) ^ 2)⁻¹ →
        x.val ∈ interior ((Subtype.val : E.transition.trace.tubes.core → D.stage.Carrier)
          '' E.old)) ∧
      (∀ c : ConnectedComponents E.transition.trace.tubes.core,
        (∃ y : E.transition.trace.tubes.core,
          ConnectedComponents.mk y = c ∧ y ∈ E.transition.trace.retainedCore) →
        ∃ x : D.slab.terminalRegularOpen, ∃ hx : x.val ∈ E.transition.trace.tubes.core,
          ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧
            metricScalarAt D.terminal.metric x ≤
              ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime) ^ 2)⁻¹) ∧
      ∃ K : Set D.slab.terminalRegularOpen, IsCompact K ∧
        riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Q.Carrier E.outputMetric univ ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric K := by
  classical
  obtain ⟨c, hc, C, hC, A, hA, hsmall, hfamily⟩ :=
    exists_uniform_horn_cut_metricCutCapEvent_volume_debit.{u}
  obtain ⟨δ, hδ, hquarter, ε, hε, hmake⟩ := hfamily 1 zero_lt_one 0 1 zero_lt_one
  have ht : 0 ≤ D.endTime := D.startTime_nonneg.trans D.startTime_lt_endTime.le
  have hr : 0 < D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime :=
    mul_pos (D.parameters.delta_pos _ ht) (D.parameters.neckRadius_pos _ ht)
  obtain ⟨P, hP⟩ := exists_terminalCorePresentation_of_compact_low_components D hε
    (le_refl 1) hr rfl (fun _ x _ hx => hcompact x hx)
  obtain ⟨S, hS, hmake⟩ := hmake P le_rfl
  choose F K hK hfix hF hcore e t a ν x₀ d hcenter ha hside
    hmap hf hd hlocal hRet hfaces oQ oRet oDisc B aCap hboundary
    E hdisc hcap htrace htubes hincoming hterminal hold hbfr hpinch
    hscalar hvol hrest using hmake (S + 1) (lt_add_one S) spherePoint
  let P' := P.reparametrizeHornsOfCompactSupport F hfix K hK hF
  have hemptyj : IsEmpty (Fin (Nat.card P'.HornCutIndex)) := by
    refine ⟨fun j => ?_⟩
    let k := e j
    exact (hP k.1.val).false k.2
  have hempty : IsEmpty E.transition.trace.tubes.Index := by
    rw [htubes]
    exact hemptyj
  let f := fun j => neckAmbientMap D.slab.terminalRegularOpen (d j)
  let R := scalarSublevelComponents D.slab.terminalRegularOpen D.terminal.metric f
      (P'.coreRadius ^ 2)⁻¹
  let hnontrivial := D.slab.nonempty_cut_or_discardedCore_of_singularEndpoint
      D.singular f R hRet
  have htraceImage := retained_image_eq_of_trace_heq hdisc hcap htrace
  have himage := htraceImage.trans (retained_image_of_buffered_finite_caps
      DifferentialGeometry.Geometry.Neck.transitionEnd_pos (fun j => (d j).precision_pos)
      (fun j => (d j).precision_lt_one) f hf hd R hnontrivial)
  refine ⟨_, E, hincoming, hterminal, hempty, hold, hbfr, hpinch, hscalar, ?_, ?_, ?_⟩
  · intro x hx
    rw [hold, himage]
    have hp := scalarSublevelComponents_protected D.slab.terminalRegularOpen D.terminal.metric
      x₀ (fun _ => 0 + 6) d (fun j => isEmptyElim j) (fun j => isEmptyElim j)
      hd (P'.coreRadius ^ 2)⁻¹ (fun j => isEmptyElim j)
    apply hp.1 x
    simpa only [P'.coreRadius_eq] using hx
  · have hcores : E.transition.trace.tubes.core = cutCore f := by
      rw [htubes]
      exact DifferentialGeometry.Topology.ThreeManifold.TubeSystem.ofBufferedCharts_core (fun j => (d j).precision_pos)
        (fun j => (d j).precision_lt_one) f hf hd
    have hmeets := retainedCore_component_meets_scalar_sublevel_of_image_subset
      D.slab.terminalRegularOpen D.terminal.metric f (P'.coreRadius ^ 2)⁻¹
      E.transition.trace.retainedCore hcores.symm.subset himage.subset
    simpa only [P'.coreRadius_eq] using hmeets
  · obtain ⟨Kvol, hKvol, hvol⟩ := hvol
    exact ⟨Kvol, hKvol, (le_add_of_nonneg_right zero_le).trans hvol⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract
