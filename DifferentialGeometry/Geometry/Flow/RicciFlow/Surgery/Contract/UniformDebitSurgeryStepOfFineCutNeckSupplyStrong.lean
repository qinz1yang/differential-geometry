module

public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornCutoffRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ProspectiveNeckSurvival
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Topology.ThreeManifold.CylindricalCoreCapping
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingSpatialNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.StoppedCapCuttingSide
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalComponentClassification
public import DifferentialGeometry.Topology.ThreeManifold.CoreComponentGeometry
public import DifferentialGeometry.Topology.ThreeManifold.CutCapIncidence
public import DifferentialGeometry.Topology.ThreeManifold.CapFrontier
public import DifferentialGeometry.Topology.ThreeManifold.CutCapUncutCappingRealization
public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CapRegionStructure
public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MiddleSphereSliceSmoothEmbedding
public import DifferentialGeometry.Topology.Connected.BoundaryCollarComponent
public import DifferentialGeometry.Topology.ThreeManifold.NestedBallRecapping
public import DifferentialGeometry.Topology.ThreeManifold.SphericalBoundaryBallHoles
public import DifferentialGeometry.Topology.ThreeManifold.SphericalBoundaryProjectiveHoles
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PuncturedCapClassification
public import DifferentialGeometry.Topology.ThreeManifold.SphericalCapping
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurgeryEventRealization
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCorePresentation
public import DifferentialGeometry.Topology.ThreeManifold.ClosedOrientedStage
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedModelGeometry
public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornFineCutoffRecord
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.TerminalCorePresentationOfSpatiallyCanonical
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.DiscardedSpatialClassification
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.UniformEstimates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornFineCutNecksLongSlab
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricExistence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.CanonicalNeighborhood.SpatialCanonicalWitnessMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.FineCutNeckSupplyStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CapWindowCapWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SpatialCrossingContinuation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery

@[expose] public section


set_option autoImplicit false

noncomputable section
open DifferentialGeometry.Geometry.Neck
open scoped Manifold ContDiff
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount}

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem _root_.DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.lowerOrder_oriented_rotatedDatum
    {eps δ : ℝ} {k m : ℕ} (N : StaticCap.NormalizedNeck (H.event i).terminal.metric eps k)
    (hδ : eps ≤ δ) (hδ1 : δ < 1) (hm : m ≤ k)
    (rotation : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (hmark : DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) rotation spherePoint = N.sphereMark)
    (side : Bool) :
    ((((N.monoDelta hδ hδ1).lowerOrder hm).rotatedDatum rotation hmark side).oriented.toNormalizedNeck) =
      (((N.monoDelta hδ hδ1).rotatedDatum rotation hmark side).oriented.toNormalizedNeck.lowerOrder hm) := by
  rfl

private theorem nonempty_incomingBackwardNeck_record_of_selected_restrictions
    {δ r : ℝ} {m n : ℕ} {eps : Fin n → ℝ} {order : Fin n → ℕ}
    (O : ∀ j, StaticCap.NormalizedNeck (H.event i).terminal.metric (eps j) (order j))
    (hδ : ∀ j, eps j ≤ δ) (hδ1 : δ < 1) (hm : ∀ j, m ≤ order j)
    (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
    (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j) spherePoint = (O j).sphereMark)
    (side : Fin n → Bool)
    (Nrecord : (H.event i).transition.trace.tubes.Index → StaticCap.NormalizedNeck (H.event i).terminal.metric δ m)
    (e : Fin n ≃ (H.event i).transition.trace.tubes.Index)
    (hN : ∀ j, Nrecord (e j) =
      (((O j).monoDelta (hδ j) hδ1).rotatedDatum (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (hm j))
    (hB : ∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck H i
      (((O j).monoDelta (hδ j) hδ1).lowerOrder (hm j)) r)) :
    ∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck H i (Nrecord j) r) := by
  intro j
  obtain ⟨B⟩ := hB (e.symm j)
  have he := hN (e.symm j)
  rw [e.apply_symm_apply] at he
  rw [he,← StaticCap.NormalizedNeck.lowerOrder_oriented_rotatedDatum]
  exact ⟨Surgery.Topology.IncomingBackwardNeck.oriented _
    (B.rotatedDatum (rotation (e.symm j)) (hmark (e.symm j)) (side (e.symm j)))⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem exists_selected_neck_of_event_heq
    {P Q P' Q' : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s a' s' : ℝ}
    (hP : P = P') (hQ : Q = Q') (ha : a = a') (hs : s = s')
    {E : EventData.MetricCutCapEvent P Q a s} {E' : EventData.MetricCutCapEvent P' Q' a' s'}
    (hE : HEq E E') {η δ : ℝ} {m k : ℕ}
    (O : StaticCap.NormalizedNeck E.terminal.metric η m) (hprec : η ≤ δ) (hδ : δ < 1) (horder : k ≤ m) :
    ∃ O' : StaticCap.NormalizedNeck E'.terminal.metric η m,
      HEq O' O ∧ O'.scale = O.scale ∧
      HEq ((O'.monoDelta hprec hδ).lowerOrder horder) ((O.monoDelta hprec hδ).lowerOrder horder) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  cases eq_of_heq hE
  exact ⟨O, HEq.rfl, rfl, HEq.rfl⟩

private def incomingBackwardNeck_retained_append_of_observed_append
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : Surgery.Topology.RetainedCoreHistory.{u}) {s : ℝ}
    (hs : H.time (Fin.last H.eventCount) < s)
    (E : Surgery.Topology.RetainedCoreEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hinit : E.toMetricCutCapEvent.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {i : Fin (H.eventCount + 1)} {δ r : ℝ} {k : ℕ}
    {N : StaticCap.NormalizedNeck ((H.toHistory.appendEvent hs E.toMetricCutCapEvent hinit).event i).terminal.metric δ k}
    {N' : StaticCap.NormalizedNeck ((H.appendEvent hs E hinit).toHistory.event i).terminal.metric δ k}
    (hneck : HEq N' N)
    (B : Surgery.Topology.IncomingBackwardNeck (H.toHistory.appendEvent hs E.toMetricCutCapEvent hinit) i N r) :
    Surgery.Topology.IncomingBackwardNeck (H.appendEvent hs E hinit).toHistory i N' r := by
  have hevent (j : Fin (H.eventCount + 1)) :
      HEq ((H.appendEvent hs E hinit).toHistory.event j)
        ((H.toHistory.appendEvent hs E.toMetricCutCapEvent hinit).event j) := by
    change HEq (H.extendCoreEventFamily E j).toMetricCutCapEvent (H.toHistory.extendEventFamily E.toMetricCutCapEvent j)
    exact heq_of_eq (H.extendCoreEventFamily_toMetricCutCapEvent E j)
  exact Surgery.Topology.IncomingBackwardNeck.ofInitialEmbedding (H := H.toHistory.appendEvent hs E.toMetricCutCapEvent hinit)
    (J := (H.appendEvent hs E hinit).toHistory) le_rfl
    (fun _ => rfl) (fun _ => rfl) hevent hneck B

private theorem nonempty_selected_restriction_retained_append
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : Surgery.Topology.RetainedCoreHistory.{u}) {s : ℝ}
    (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s) (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {η δ : ℝ} {m k : ℕ}
    (O : StaticCap.NormalizedNeck
      (((H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit).toHistory).event
        (Fin.last H.eventCount)).terminal.metric η m)
    (hprec : η ≤ δ) (hδ : δ < 1) (horder : k ≤ m)
    (hback : ∀ O0 : StaticCap.NormalizedNeck E.terminal.metric η m, HEq O0 O → O0.scale = O.scale →
      ∃ N0 : StaticCap.NormalizedNeck ((H.toHistory.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld).toMetricCutCapEvent hinit).event
        (Fin.last H.eventCount)).terminal.metric δ k,
        HEq N0 ((O0.monoDelta hprec hδ).lowerOrder horder) ∧
        Nonempty (Surgery.Topology.IncomingBackwardNeck (H.toHistory.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld).toMetricCutCapEvent hinit)
          (Fin.last H.eventCount) N0 (Real.sqrt O0.scale⁻¹))) :
    Nonempty (Surgery.Topology.IncomingBackwardNeck
      (H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit).toHistory
      (Fin.last H.eventCount) ((O.monoDelta hprec hδ).lowerOrder horder) (Real.sqrt O.scale⁻¹)) := by
  let Er := E.toRetainedCoreEvent hOld
  let K := H.appendEvent E.incoming.lt Er hinit
  let J := H.toHistory.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld).toMetricCutCapEvent hinit
  have heq (j : Fin (H.eventCount + 1)) : HEq (K.toHistory.event j) (J.event j) := by
    change HEq (H.extendCoreEventFamily Er j).toMetricCutCapEvent (H.toHistory.extendEventFamily Er.toMetricCutCapEvent j)
    exact heq_of_eq (H.extendCoreEventFamily_toMetricCutCapEvent Er j)
  have hE : HEq (K.toHistory.event (Fin.last H.eventCount)) Er.toMetricCutCapEvent :=
    (heq _).trans (H.toHistory.appendEvent_event_last_heq E.incoming.lt Er.toMetricCutCapEvent hinit)
  obtain ⟨O0, hO0, hscale, htarget⟩ := exists_selected_neck_of_event_heq
    (H.appendEvent_stage_castSucc E.incoming.lt Er hinit (Fin.last H.eventCount))
    (H.appendEvent_stage_last E.incoming.lt Er hinit)
    (H.appendEvent_time_castSucc E.incoming.lt Er hinit (Fin.last H.eventCount))
    (H.appendEvent_time_last E.incoming.lt Er hinit) hE O hprec hδ horder
  obtain ⟨N0, hN0, ⟨B⟩⟩ := hback O0 hO0 hscale
  have hneck : HEq ((O.monoDelta hprec hδ).lowerOrder horder) N0 := htarget.symm.trans hN0.symm
  have B' := incomingBackwardNeck_retained_append_of_observed_append H E.incoming.lt Er hinit hneck B
  rw [hscale] at B'
  exact ⟨B'⟩

private theorem exists_uniform_selected_neck_retained_append_backward
    (D r tol a₀ : ℝ) (Ctime : ℝ≥0) (ha₀ : 0 < a₀)
    (htol : 0 < tol) (htolsmall : tol ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r)
    (hfit : 64 * (r + tol⁻¹) < D) :
    ∃ ε₀ δ₀ : ℝ, 0 < ε₀ ∧ 0 < δ₀ ∧
    ∀ {δ : ℝ}, 0 < δ → ∀ hδ1 : δ < 1, ∀ k : ℕ,
    ∀ a : ℝ, 0 < a →
    ∀ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∃ (ηstar : ℝ) (mstar : ℕ) (Λq : ℝ)
      (hηδ : ηstar ≤ δ) (hkm : k ≤ mstar),
      0 < ηstar ∧ 0 < Λq ∧
    ∀ q₀ : ℝ, 0 < q₀ →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (s : ℝ) (Qstage : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
      (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qstage
        (H.time (Fin.last H.eventCount)) s)
      (hOld : E.old = E.transition.trace.retainedCore)
      (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
    a ≤ s →
    ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount,
      Surgery.Topology.GeometricCutoffRecord H.toHistory j parameters),
    (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ j b, (records j).delta b ≤ δ₀) → parameters.modelAccuracy ≤ ε₀ →
    D + 1 ≤ parameters.modelRadius → ⌈tol⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q₀ < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q₀ < E.incoming.flow.scalar t y →
      |derivWithin (fun v => E.incoming.flow.scalar v y) (Iic t) t| ≤ Ctime * E.incoming.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative (H.toHistory.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
    Perelman.PhiAlmostNonnegative E.incoming.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
    (∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records j).static b).neck.scale / 2 ≤ metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap z)) →
    ∀ (center : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex →
        (H.toHistory.event j).incoming.terminalRegularOpen)
      (precision : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex),
        normalizedDatum (H.toHistory.event j).terminal.metric (center j b) (precision j b) (order j b))
      (w : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d j b)
          parameters.fixed.collarLength parameters.fixed.collar_pos parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy)
      (Jbig : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex →
        StaticCap.standardCapWindow parameters.modelRadius → (H.stage j.succ).Carrier),
    (∀ j b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j b)) →
    (∀ j b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w j b).windowMetric.inner y v z =
      ((records j).static b).neck.scale * (H.initialMetric j.succ).inner (Jbig j b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y z)) →
    (∀ j b z, ∃ u : StaticCap.standardCapWindow parameters.modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig j b u = ((records j).static b).inclusion (((records j).static b).witness.cap z)) →
    ∀ (η : ℝ) (m : ℕ) (O : StaticCap.NormalizedNeck (((H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit).toHistory).event
      (Fin.last H.eventCount)).terminal.metric η m),
    ∀ (hη : η ≤ ηstar) (hm : mstar ≤ m), Λq * max q₀ 1 ≤ O.scale →
    let N := (O.monoDelta (hη.trans hηδ) hδ1).lowerOrder (hkm.trans hm)
    Nonempty (Surgery.Topology.IncomingBackwardNeck
      (H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit).toHistory
      (Fin.last H.eventCount) N (Real.sqrt N.scale⁻¹)) := by
  obtain ⟨ε₀, δ₀, hε₀, hδ₀, hthreshold⟩ :=
    Surgery.Topology.exists_threshold_uniform_selected_neck_append_backward D r tol a₀ Ctime ha₀ htol htolsmall
      hr hfit
  refine ⟨ε₀, δ₀, hε₀, hδ₀, ?_⟩
  intro δ hδ hδ1 k a ha phi hphi
  obtain ⟨ηstar, mstar, Λq, hηδ, hkm, hηstar, hΛq, hmain⟩ :=
    hthreshold hδ hδ1 k a ha phi hphi
  refine ⟨ηstar, mstar, Λq, hηδ, hkm, hηstar, hΛq, ?_⟩
  intro q0 hq0 H s Qstage E hOld hinit hsa parameters records hfixed hlower hdelta haccuracy
    hmargin horder
    hderiv hfinal hpinch hpinchFinal hcap center precision order d w Jbig hJbig hzero hmark
    η m O hη hm hscale
  apply nonempty_selected_restriction_retained_append H E hOld hinit O (hη.trans hηδ) hδ1 (hkm.trans hm)
  intro O0 hO0 hOscale
  have hlarge : Λq * max q0 1 ≤ O0.scale := by rw [hOscale]; exact hscale
  exact hmain q0 hq0 H.toHistory s Qstage (E.toRetainedCoreEvent hOld).toMetricCutCapEvent hinit hsa
    parameters records hfixed hlower hdelta haccuracy hmargin horder hderiv hfinal hpinch hpinchFinal
    hcap center precision order d w Jbig hJbig hzero hmark η m O0 hη hm hlarge

theorem exists_horn_cutoff_record_at_scale_of_prepared_history :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (Dtrace r tol a₀ : ℝ) (Ctime : ℝ≥0), 0 < a₀ → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ Dcap : ℝ, 0 < Dcap → DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap + 1 → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
    ∀ ηrecord : ℝ, 0 < ηrecord →
    ∀ a : ℝ, 0 < a →
    ∀ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∀ q0 : ℝ, 0 < q0 →
    ∀ {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
      (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters)
      (_ : G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount)),
    a ≤ s →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount,
      Surgery.Topology.GeometricCutoffRecord H.toHistory j parameters),
    (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ j b, (records j).delta b ≤ δold) → parameters.modelAccuracy ≤ εold →
    Dtrace + 1 ≤ parameters.modelRadius → ⌈tol⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative (H.toHistory.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
    Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
    (∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records j).static b).neck.scale / 2 ≤ metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap z)) →
    ∀ (center : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex →
        (H.toHistory.event j).incoming.terminalRegularOpen)
      (precision : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex),
        normalizedDatum (H.toHistory.event j).terminal.metric (center j b) (precision j b) (order j b))
      (w : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d j b)
          parameters.fixed.collarLength parameters.fixed.collar_pos parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy)
      (Jbig : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex →
        StaticCap.standardCapWindow parameters.modelRadius → (H.stage j.succ).Carrier),
    (∀ j b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j b)) →
    (∀ j b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w j b).windowMetric.inner y v z =
      ((records j).static b).neck.scale * (H.initialMetric j.succ).inner (Jbig j b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y v) (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y z)) →
    (∀ j b z, ∃ u : StaticCap.standardCapWindow parameters.modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig j b u = ((records j).static b).inclusion (((records j).static b).witness.cap z)) →
      ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ ε₀ →
      ∀ Q : ℝ, 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q →
      (((δ ^ 2 * D.parameters.neckRadius D.endTime) ^ 2)⁻¹) < Q → Λq * max q0 1 ≤ Q →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dcap ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_horn_cutoff_history_extension_with_original_neck_bounds_and_canonical_windows.{u}
  refine ⟨fixed, c, hc, ?_⟩
  intro Dtrace r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hthreshold⟩ :=
    exists_uniform_selected_neck_retained_append_backward Dtrace r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro Dcap hDcap hDfit m accuracy haccuracy ηrecord hηrecord a ha phi hphi
  obtain ⟨δ, εfactory, hδ, hδ1, hδη, hεfactory, hmake⟩ := hfactory Dcap hDcap hDfit m accuracy haccuracy ηrecord hηrecord
  let k := max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)
  obtain ⟨ηstar, mstar, Λq, hηδ, hkm, hηstar, hΛq, hback⟩ :=
    hthreshold hδ hδ1 k a ha phi hphi
  let ε₀ := min εfactory (min (ηstar / 2) (((mstar : ℝ) + 1)⁻¹))
  have hε₀ : 0 < ε₀ := lt_min hεfactory (lt_min (half_pos hηstar) (by positivity))
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, ?_⟩
  intro q0 hq0 P₀ g₀ H initial htime s G L hsing stepParameters hinit hsa D
    pold records hfixed hlower hdelta hacc hmargin hm hderiv hfinal hpinch hpinchFinal hcap
    center precision order d w Jbig hJbig hzero hmark ε Λ P hε Q hQscale hQnominal hQlarge
  have hεfactory' : ε ≤ εfactory := hε.trans (min_le_left _ _)
  have hεη : 2 * ε ≤ ηstar := by
    have hh := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
    exact (le_div_iff₀' zero_lt_two).mp hh
  have hεm : (mstar : ℝ) + 1 ≤ ε⁻¹ := by
    have hh : ε ≤ ((mstar : ℝ) + 1)⁻¹ := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [inv_inv] using inv_anti₀ P.epsilon_pos hh
  have hmFloor : mstar ≤ ⌊ε⁻¹⌋₊ + 1 := (Nat.le_floor ((le_add_of_nonneg_right (zero_le_one : (0 : ℝ) ≤ 1)).trans hεm)).trans (Nat.le_succ _)
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmarkN, side, horderN, hδ1', Nrecord, eOriginal,
    hQ, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC, hpM, hpD, hpAcc,
    hprotected, hretained, hscale, hsource, hNrecord, hTube, hrecord, hvol, hcapNew⟩ :=
    hmake H initial htime D rfl rfl (heq_of_eq hinit) P hεfactory' Q hQscale hQnominal
  have hB : ∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i
      (((NOriginal j).monoDelta (hδOriginal j) hδ1').lowerOrder (horderN j)) (Real.sqrt Q⁻¹)) := by
    obtain ⟨Eappend, hOldAppend, hInitial, hEappend, hK⟩ := happend
    have hEqE : Eappend = E := eq_of_heq hEappend
    subst Eappend
    subst K
    have hlasti : i = Fin.last H.eventCount := Fin.ext hi
    subst i
    intro j
    have hηj : δOriginal j ≤ ηstar := (hsource j).1.trans hεη
    have hmj : mstar ≤ kOriginal j := hmFloor.trans (hsource j).2
    have hQj : Λq * max q0 1 ≤ (NOriginal j).scale := hQlarge.trans_eq (hscale j).symm
    have hfinalE : ∀ y, ∀ t ∈ Set.Ioo (H.time (Fin.last H.eventCount)) s,
        q0 < E.incoming.flow.scalar t y →
        |derivWithin (fun v => E.incoming.flow.scalar v y) (Set.Iic t) t| ≤
          Ctime * E.incoming.flow.scalar t y ^ 2 := by
      have hGE : E.incoming = G := hG
      rw [hGE]
      exact hfinal
    have hpinchE : Perelman.PhiAlmostNonnegative E.incoming.flow
        (Set.Ico (H.time (Fin.last H.eventCount)) s) phi := by
      have hGE : E.incoming = G := hG
      rw [hGE]
      exact hpinchFinal
    have hb := hback q0 hq0 H s Qout E hOldAppend hInitial hsa pold records hfixed hlower hdelta
      hacc hmargin hm hderiv hfinalE hpinch hpinchE hcap center precision order d w Jbig hJbig hzero
      hmark
      (δOriginal j) (kOriginal j) (NOriginal j) hηj hmj hQj
    have hsc : (((NOriginal j).monoDelta (hδOriginal j) hδ1').lowerOrder (horderN j)).scale = Q := hscale j
    simpa only [hsc] using hb
  have hBrecord := nonempty_incomingBackwardNeck_record_of_selected_restrictions
    NOriginal hδOriginal hδ1' horderN rotation hmarkN side Nrecord eOriginal hNrecord hB
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ := hrecord hBrecord
  exact ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmarkN, side, horderN, hδ1', Nrecord, eOriginal,
    hQ, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC, hpM, hpD, hpAcc,
    hprotected, hretained, hscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩, hvol, hcapNew⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_horn_cutoff_record_at_scale_of_initialIdentification
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∀ q0 : ℝ, 0 < q0 →
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ ε₀ →
      ∀ Q : ℝ, 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q →
      (((δ ^ 2 * D.parameters.neckRadius D.endTime) ^ 2)⁻¹) < Q → Λq * max q0 1 ≤ Q →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  classical
  obtain ⟨a₀, ha₀, hinitial⟩ := Surgery.Topology.exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  obtain ⟨Phi, hPhi, hpinch⟩ := Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P₀ g₀
  obtain ⟨a, ha, htimeFloor⟩ := Surgery.Topology.exists_pos_le_singular_incoming_time_of_initialIdentification P₀ g₀
  obtain ⟨fixed, c, hc, hfactory⟩ := exists_horn_cutoff_record_at_scale_of_prepared_history.{u}
  refine ⟨fixed, c, hc, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εback, δold, hεback, hδold, hfactory⟩ :=
    hfactory Dtrace r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  have hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig := by
    linarith only [DifferentialGeometry.Geometry.Neck.transitionEnd_pos, inv_pos.mpr htol, hr, hfit, hmargin]
  obtain ⟨εscalar, hεscalar, hscalar⟩ := Surgery.Topology.exists_presented_cap_scalar_lower_bound_of_canonical_window Dbig hDbig
  refine ⟨min εback εscalar, δold, lt_min hεback hεscalar, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory Dbig (DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans hDbig)
      (hDbig.trans (lt_add_one _)) m accuracy haccuracy
      ηrecord hηrecord a ha Phi hPhi
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, ?_⟩
  intro q0 hq0 p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal ε Λ P hε Q hQscale hQnominal hQlarge
  obtain ⟨p, _, hmodel, horder, haccuracyOld, _, records, hcanonical, hδpast, _⟩ := hInv
  have hstart := hinitial H.toHistory initial
  have hs := htimeFloor H.toHistory initial (fun j => (records j).singular)
    (Fin.last H.eventCount) s G hinit hsing
  have hcap : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records j).static b).neck.scale / 2 ≤
        metricScalarAt ((records j).static b).witness.metric (((records j).static b).witness.cap z) := by
    intro j b z
    have hh := hscalar (H.toHistory.event j) (fixed := p.fixed) (m := p.modelOrder) (ε := p.modelAccuracy)
    rw [← hpD, ← hmodel] at hh
    exact hh (haccuracyOld.trans_le (hpε.trans (min_le_right _ _))) (by omega) ((records j).static b)
      (hcanonical j b) z
  choose center precision order datum w hdatum hmetric hmark using hcanonical
  have hzero (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (y : StaticCap.standardCapWindow p.modelRadius) (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      (w j b).windowMetric.inner y v z = ((records j).static b).neck.scale *
        (H.initialMetric j.succ).inner (((records j).static b).window y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window y z) := by
    have he : (H.toHistory.event j).outputMetric = H.initialMetric j.succ := H.event_output j
    have hh := hmetric j b y v z
    rw [he] at hh
    exact hh
  exact hmake q0 hq0 H initial htime s G L hsing stepParameters hinit hs
    p records hstart.1 hstart.2 (fun j b => ((records j).delta_le b).trans (hδpast j))
    (haccuracyOld.trans_le (hpε.trans (min_le_left _ _)))
    (by rw [hmodel, hpD]; exact hmargin) (by omega) hderiv hfinal
    (fun j => hpinch H.toHistory initial p records j.castSucc (H.time j.succ)
      (H.toHistory.event j).incoming (H.toHistory.event_initial j))
    (hpinch H.toHistory initial p records (Fin.last H.eventCount) s G hinit)
    hcap center precision order datum w (fun j b => ((records j).static b).window)
    (fun j b => ((records j).static b).window_smooth) hzero hmark P hε Q hQscale hQnominal hQlarge

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_horn_cutoff_with_uniform_volume_decrease_above_scale_of_core_radius_lower_bound
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∀ q0 : ℝ, 0 < q0 →
    ∀ Λmax coreFloor : ℝ, 1 ≤ Λmax → 0 < coreFloor → ∀ Qlower : ℝ,
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ Λq * max q0 1 ≤ Q ∧ Qlower < Q ∧
      v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ ε₀ →
      Λ ≤ Λmax → coreFloor ≤ P.coreRadius →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_horn_cutoff_record_at_scale_of_initialIdentification P₀ g₀
  refine ⟨fixed, c, hc, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy ηrecord hηrecord
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, ?_⟩
  intro q0 hq0 Λmax coreFloor hΛmax hcoreFloor Qlower
  let coreBound := 2 * Λmax * (coreFloor ^ 2)⁻¹
  let neckBound := ((δ ^ 2 * coreFloor) ^ 2)⁻¹
  let Q := max (max (Λq * max q0 1) Qlower) (max coreBound neckBound) + 1
  let v := Q ^ (-3 / 2 : ℝ)
  have hQlarge : Λq * max q0 1 < Q :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hQlower : Qlower < Q := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hQ : 0 < Q := (mul_pos hΛq (lt_max_of_lt_right one_pos)).trans hQlarge
  have hcoreBound : coreBound < Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hneckBound : neckBound < Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  refine ⟨Q, v, hQ, Real.rpow_pos_of_pos hQ _, hQlarge.le, hQlower, rfl, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal ε Λ P hε hΛ hcore
  have hs : 0 ≤ D.endTime := D.startTime_nonneg.trans D.startTime_lt_endTime.le
  have hneck : coreFloor ≤ D.parameters.neckRadius D.endTime := by
    have hdelta_lt := D.parameters.delta_lt_one D.endTime hs
    have hneckpos := D.parameters.neckRadius_pos D.endTime hs
    exact hcore.trans (P.coreRadius_eq.trans_le
      (mul_le_of_le_one_left hneckpos.le hdelta_lt.le))
  have hcoreInv : (P.coreRadius ^ 2)⁻¹ ≤ (coreFloor ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hcoreFloor)
      ((sq_le_sq₀ hcoreFloor.le P.coreRadius_pos.le).mpr hcore)
  have hbase : 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q := by
    apply lt_of_le_of_lt ?_ hcoreBound
    apply mul_le_mul (mul_le_mul_of_nonneg_left hΛ zero_le_two) hcoreInv
    · exact inv_nonneg.mpr (sq_nonneg _)
    · exact mul_nonneg zero_le_two (zero_le_one.trans hΛmax)
  have hproduct : 0 < δ ^ 2 * coreFloor := mul_pos (sq_pos_of_pos hδ) hcoreFloor
  have hproduct_le : δ ^ 2 * coreFloor ≤ δ ^ 2 * D.parameters.neckRadius D.endTime :=
    mul_le_mul_of_nonneg_left hneck (sq_nonneg δ)
  have hnominal : ((δ ^ 2 * D.parameters.neckRadius D.endTime) ^ 2)⁻¹ < Q := by
    apply lt_of_le_of_lt ?_ hneckBound
    exact inv_anti₀ (sq_pos_of_pos hproduct)
      ((sq_le_sq₀ hproduct.le (hproduct.le.trans hproduct_le)).mpr hproduct_le)
  exact hmake q0 hq0 p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit
    hderiv hfinal P hε Q hbase hnominal hQlarge.le

theorem exists_horn_cutoff_with_uniform_volume_decrease_of_core_radius_lower_bound
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∀ q0 : ℝ, 0 < q0 →
    ∀ Λmax coreFloor : ℝ, 1 ≤ Λmax → 0 < coreFloor →
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ Λq * max q0 1 ≤ Q ∧ v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ ε₀ →
      Λ ≤ Λmax → coreFloor ≤ P.coreRadius →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_horn_cutoff_with_uniform_volume_decrease_above_scale_of_core_radius_lower_bound
      P₀ g₀
  refine ⟨fixed, c, hc, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy ηrecord hηrecord
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, ?_⟩
  intro q0 hq0 Λmax coreFloor hΛmax hcoreFloor
  obtain ⟨Q, v, hQ, hv, hQmin, _, hvQ, hmake⟩ :=
    hmake q0 hq0 Λmax coreFloor hΛmax hcoreFloor 0
  exact ⟨Q, v, hQ, hv, hQmin, hvQ, hmake⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian

universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_horn_cutoff_with_uniform_volume_decrease_of_canonical_neighborhoods
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∃ εcan : ℝ, 0 < εcan ∧ εcan < 1 / 11 ∧
    ∀ C1 C2 : ℝ, 1 ≤ C2 →
    ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧
    ∀ q0 qcan originalCoreFloor protectedFloor : ℝ,
      0 < q0 → 0 < qcan → 0 < originalCoreFloor → 0 < protectedFloor →
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ Λq * max q0 1 ≤ Q ∧ v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    originalCoreFloor ≤ D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime →
    protectedFloor ≤ D.parameters.protectedRadius D.endTime →
    (∀ x t, t ∈ Ioo D.startTime D.endTime → qcan < D.slab.flow.scalar t x →
      ∃ W : CanonicalWitness D.slab.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ D.slab.lt) εcan C1 C2 x t, W.capTubeHasNeckChart εcan) →
    ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
      (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
      (Antitone D.parameters.neckRadius → Antitone ρ) ∧
      (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
      (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
        Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
      D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
      let D' := D.withNeckRadius ρ hρ
      ∃ P : TerminalCorePresentation D' ε₀ Λ,
        P.coreRadius = D.parameters.delta D.endTime * ρ D.endTime ∧
        qcan < C * (P.coreRadius ^ 2)⁻¹ ∧
        (P.coreRadius ^ 2)⁻¹ ≤
          max (max ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)^2)⁻¹
            ((D.parameters.protectedRadius D.endTime)^2)⁻¹) (4 * (max qcan 0 + 1) / C) ∧
        (∀ x : D.slab.terminalRegularOpen,
          metricScalarAt D.terminal.metric x ≤ ((D.parameters.protectedRadius D.endTime)^2)⁻¹ →
            ∃ c ∈ P.component, x ∈ interior (P.core c)) ∧
        (∀ c e, ∃ (p : D.slab.terminalRegularOpen)
          (N : SpatialNeck D.terminal.metric (1 / 156000) p) (level : ℝ),
          |level| ≤ 3 ∧ metricScalarAt D.terminal.metric p ≤ 2 * Λ * (P.coreRadius ^ 2)⁻¹ ∧
          ∀ y, P.horn c e (y, 0) = N.map (y, level)) ∧
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D'.stage Qout D'.startTime D'.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D'.slab ∧ HEq E.terminal D'.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D'.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D'.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D'.stage ∧ K.time i.castSucc = D'.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D'.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D'.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D'.parameters.neckRadius D'.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * ε₀ ∧ ⌊ε₀⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow) ∧
          (p₀.fixed = fixed → p₀.recenterConstant = recenterConstant →
            p₀.modelOrder = m → p₀.modelAccuracy = accuracy → ηrecord ≤ δold →
            D.parameters.neckRadius D.endTime ≤ ρold →
              K.hasCanonicalCutoffRecords p₀ δold ρold)) ∧
        (∃ Kvol : Set D'.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D'.slab.terminalRegularOpen D'.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_horn_cutoff_with_uniform_volume_decrease_of_core_radius_lower_bound
      P₀ g₀
  refine ⟨fixed, c, hc, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy ηrecord hηrecord
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, ?_⟩
  obtain ⟨εcan, hεcan, hεsmall, hgeometry⟩ :=
    OneStepIncoming.exists_neckRadius_terminalCorePresentation_with_radius_lower_bound_of_canonical_neighborhoods.{u} hε₀
  refine ⟨εcan, hεcan, hεsmall, ?_⟩
  intro C1 C2 hC2
  obtain ⟨C, Λ, hC, hΛ, hgeometry⟩ := hgeometry C1 C2 hC2
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro q0 qcan originalCoreFloor protectedFloor hq0 hqcan hcoreFloor hprotectedFloor
  obtain ⟨radiusFloor, hradiusFloor, hgeometry⟩ :=
    hgeometry qcan originalCoreFloor protectedFloor hqcan hcoreFloor hprotectedFloor
  obtain ⟨Q, v, hQ, hv, hQmin, hvQ, hmake⟩ := hmake q0 hq0 Λ radiusFloor hΛ hradiusFloor
  refine ⟨Q, v, hQ, hv, hQmin, hvQ, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal hcore hprotected hcanonical
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hfloor, _, hscale, hupper, hlow, hbase⟩ := hgeometry D hcore hprotected hcanonical
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hscale, hupper, hlow, hbase, ?_⟩
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    hrecord, hvol, hcap⟩ :=
    hmake p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing
      (stepParameters.withNeckRadius ρ hρ) hinit hderiv hfinal P le_rfl le_rfl hfloor
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ := hrecord
  refine ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows, ?_⟩,
    hvol, hcap⟩
  intro hfixed hrecenter hmodelOrder hmodelAccuracy hηold hρold
  obtain ⟨Eappend, hOldAppend, hInitial, _, hK⟩ := happend
  subst K
  have hi' : i = Fin.last H.eventCount := Fin.ext hi
  subst i
  apply H.hasCanonicalCutoffRecords_appendEvent Eappend.incoming.lt
    (Eappend.toRetainedCoreEvent hOldAppend) hInitial hInv Record
    (hpFixed.trans hfixed.symm) (hpDnew.trans hpD.symm)
    (hpM.trans hmodelOrder.symm) (hpAcc.trans hmodelAccuracy.symm)
    (hpC.trans hrecenter.symm) hRecordWindows
  · rw [hpδ]
    exact hδη.trans hηold
  · rw [hpρ]
    exact (hρle D.endTime (D.startTime_nonneg.trans D.startTime_lt_endTime.le)).trans hρold

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal NNReal
open scoped EuclideanSpace
namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
private theorem incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : Surgery.Topology.RetainedCoreHistory.{u}} {i : Fin H.eventCount}
    {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s)
    (hP : H.stage i.castSucc = P) (hQ : H.stage i.succ = Q)
    (ha : H.time i.castSucc = a) (hs : H.time i.succ = s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hE : HEq (H.coreEvent i) (E.toRetainedCoreEvent hOld)) :
    HEq (H.toHistory.event i).incoming E.incoming ∧
      HEq (H.toHistory.event i).terminal E.terminal ∧
      ((H.toHistory.event i).poincareStandardDiscarded ↔ E.poincareStandardDiscarded) ∧
      ((H.toHistory.event i).transition.boundaryFrameReversing ↔ E.transition.boundaryFrameReversing) := by
  cases hP
  cases hQ
  cases ha
  cases hs
  have heq := eq_of_heq hE
  change HEq (H.coreEvent i).incoming E.incoming ∧
    HEq (H.coreEvent i).terminal E.terminal ∧
    ((H.coreEvent i).toMetricCutCapEvent.poincareStandardDiscarded ↔ E.poincareStandardDiscarded) ∧
    ((H.coreEvent i).transition.boundaryFrameReversing ↔ E.transition.boundaryFrameReversing)
  rw [heq]
  exact ⟨HEq.rfl, HEq.rfl, Iff.rfl, Iff.rfl⟩

theorem exists_neckRadius_horn_cutoff_history_extension_with_poincareStandardDiscarded :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ),
      4 ≤ recenterConstant ∧
    ∀ Dcap : ℝ, 0 < Dcap → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
    ∃ δ ε₀ C Λ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < ε₀ ∧ 1 ≤ C ∧ 1 ≤ Λ ∧
    ∀ (D : OneStepIncoming.{u}),
    ∀ {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
      (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
      H.stage (Fin.last H.eventCount) = D.stage →
      H.time (Fin.last H.eventCount) = D.startTime →
      HEq (D.slab.flow.metric D.startTime) (H.initialMetric (Fin.last H.eventCount)) →
      ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
        (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
        (Antitone D.parameters.neckRadius → Antitone ρ) ∧
        (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
        (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
          Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
        D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
      ∃ (P : TerminalCorePresentation (D.withNeckRadius ρ hρ) ε₀ Λ) (Q : ℝ)
        (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        Q = max (max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹)
          (((δ ^ 2 * ρ D.endTime) ^ 2)⁻¹) + 1 ∧
        max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹ < Q ∧
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => ρ D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dcap ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        ((∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).lowerOrder (horder j)) (Real.sqrt Q⁻¹))) →
          ∃ G : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
            G.delta = (fun _ => δ) ∧
            G.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
            HEq G.neck Nrecord ∧ (∀ j, (G.neck j).scale = Q) ∧
              E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_uniform_horn_cutoff_history_extension_at_scale_with_record_neck_precision_bound.{u}
  obtain ⟨eta, heta, htopology⟩ :=
    Surgery.Topology.GeometricCutoffRecord.exists_poincareStandardDiscarded_cutting_scale_of_incoming.{u}
  obtain ⟨C, hC, hthreshold⟩ := htopology eta heta le_rfl
  refine ⟨fixed, c, hc, ?_⟩
  intro Dcap hDcap m accuracy haccuracy
  obtain ⟨δ, ε₀, hδ, hδ1, hδη, hε₀, hmake⟩ :=
    hfactory Dcap hDcap m accuracy haccuracy eta heta
  obtain ⟨Cp, Λ, hCp, hΛ, hpresentation⟩ :=
    OneStepIncoming.exists_neckRadius_terminalCorePresentation_with_scale_bound hε₀
  refine ⟨δ, ε₀, C, Λ, hδ, hδ1, hε₀, hC, hΛ, ?_⟩
  intro D P₀ g₀ H initial htime hstage hstart hinit
  obtain ⟨R, _, hclass⟩ := hthreshold D.stage D.startTime D.endTime D.slab D.terminal
  obtain ⟨q, _, hpresent⟩ := hpresentation D
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotectρ, P, _, hRP, _, _⟩ :=
    hpresent (max q (Cp * R)) (le_max_left _ _)
  have hprotected : R < (P.coreRadius ^ 2)⁻¹ := by
    have hh : Cp * R < Cp * (P.coreRadius ^ 2)⁻¹ := (le_max_right _ _).trans_lt hRP
    exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le hCp)).mp hh
  let Q := max (max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹)
    (((δ ^ 2 * ρ D.endTime) ^ 2)⁻¹) + 1
  have hQscale : max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹ < Q := by
    dsimp [Q]
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hQnominal : (((δ ^ 2 * ρ D.endTime) ^ 2)⁻¹) < Q := by
    dsimp [Q]
    exact (le_max_right _ _).trans_lt (lt_add_one _)
  have hA : 0 ≤ (P.coreRadius ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hQhorn : 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hA).trans_lt hQscale
  have hQtop : C ^ 2 * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hA).trans_lt hQscale
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQ, hS, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpD, hpAcc, hprotect, hmeets, hNscale, hNrecord, hTube, hrecord, hvol, hcap⟩ :=
    hmake H initial htime (D.withNeckRadius ρ hρ) hstage hstart hinit P le_rfl Q hQhorn hQnominal
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotectρ, P, Q,
    Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    rfl, hQscale, hQ, hS, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpD, hpAcc, hprotect, hmeets, hNscale, hNrecord, hTube, ?_, hvol, hcap⟩
  intro hback
  have hbackRecord : ∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i (Nrecord j) (Real.sqrt Q⁻¹)) := by
    intro j
    obtain ⟨B⟩ := hback (eOriginal.symm j)
    have he := hNrecord (eOriginal.symm j)
    rw [eOriginal.apply_symm_apply] at he
    rw [he]
    change Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i
      (((((NOriginal (eOriginal.symm j)).monoDelta (hδOriginal (eOriginal.symm j)) hδ1').lowerOrder
        (horder (eOriginal.symm j))).rotatedDatum (rotation (eOriginal.symm j))
        (hmark (eOriginal.symm j)) (side (eOriginal.symm j))).oriented.toNormalizedNeck) _)
    exact ⟨Surgery.Topology.IncomingBackwardNeck.oriented _ (B.rotatedDatum
      (rotation (eOriginal.symm j)) (hmark (eOriginal.symm j)) (side (eOriginal.symm j)))⟩
  obtain ⟨G, hGdelta, hGorder, hGneck, hGscale⟩ := hrecord hbackRecord
  obtain ⟨hKincoming, hKterminal, hKstd, hKboundary⟩ :=
    incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq E
      hsrc hout hsrcTime houtTime hOld hEvent
  have hcomplete := (K.toHistory.event i).transition.toSmoothCutCapCompletion
    (hKboundary.mpr hBoundary)
  have hstd := hclass K.toHistory i hsrc hsrcTime houtTime
    (hKincoming.trans (heq_of_eq hS)) (hKterminal.trans hL)
    parameters G
    (by intro j; rw [hGdelta]; exact hδη)
    (by rw [hpR]; exact hprotected)
    (by intro j; rw [hpR, hGscale]; exact hQtop) hcomplete
  exact ⟨G, hGdelta, hGorder, hGneck, hGscale, hKstd.mp hstd, hstd⟩

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.hasCanonicalCutoffRecords_of_appendEvent_eq
    {Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H K : Surgery.Topology.RetainedCoreHistory.{u}) {s : ℝ}
    (E : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Q
      (H.time (Fin.last H.eventCount)) s)
    (hOld : E.old = E.transition.trace.retainedCore)
    (hinit : E.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hK : K = H.appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld) hinit)
    (i : Fin K.eventCount) (hi : i.val = H.eventCount)
    {p₀ q : Surgery.Topology.CutoffParameters} {δ₀ ρ₀ : ℝ}
    (hH : H.hasCanonicalCutoffRecords p₀ δ₀ ρ₀)
    (new : Surgery.Topology.GeometricCutoffRecord K.toHistory i q)
    (hfixed : q.fixed = p₀.fixed) (hradius : q.modelRadius = p₀.modelRadius)
    (horder : q.modelOrder = p₀.modelOrder) (haccuracy : q.modelAccuracy = p₀.modelAccuracy)
    (hrecenter : q.recenterConstant = p₀.recenterConstant)
    (hnew : ∀ b, (new.static b).hasCanonicalWindow)
    (hδnew : q.delta s ≤ δ₀) (hρnew : q.neckRadius s ≤ ρ₀) :
    K.hasCanonicalCutoffRecords p₀ δ₀ ρ₀ := by
  subst K
  have hi' : i = Fin.last H.eventCount := Fin.ext hi
  subst i
  exact H.hasCanonicalCutoffRecords_appendEvent E.incoming.lt (E.toRetainedCoreEvent hOld)
    hinit hH new hfixed hradius horder haccuracy hrecenter hnew hδnew hρnew

theorem exists_neckRadius_horn_cutoff_history_extension_with_canonical_windows_and_poincareStandardDiscarded :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ),
      4 ≤ recenterConstant ∧
    ∀ Dcap : ℝ, 0 < Dcap → transitionEnd < Dcap + 1 → ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
    ∀ η ρ₀ : ℝ, 0 < η → 0 < ρ₀ →
    ∃ δ ε₀ C Λ : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ η ∧ 0 < ε₀ ∧ 1 ≤ C ∧ 1 ≤ Λ ∧
    ∀ (D : OneStepIncoming.{u}), D.parameters.neckRadius D.endTime ≤ ρ₀ →
    ∀ {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
      (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
      H.stage (Fin.last H.eventCount) = D.stage →
      H.time (Fin.last H.eventCount) = D.startTime →
      HEq (D.slab.flow.metric D.startTime) (H.initialMetric (Fin.last H.eventCount)) →
      ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
        (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
        (Antitone D.parameters.neckRadius → Antitone ρ) ∧
        (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
        (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
          Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
        D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
      ∃ (P : TerminalCorePresentation (D.withNeckRadius ρ hρ) ε₀ Λ) (Q : ℝ)
        (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        Q = max (max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹)
          (((δ ^ 2 * ρ D.endTime) ^ 2)⁻¹) + 1 ∧
        max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹ < Q ∧
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => ρ D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dcap ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        ((∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).lowerOrder (horder j)) (Real.sqrt Q⁻¹))) →
          ∃ G : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
            G.delta = (fun _ => δ) ∧
            G.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
            HEq G.neck Nrecord ∧ (∀ j, (G.neck j).scale = Q) ∧
              E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded ∧
              (∀ b, (G.static b).hasCanonicalWindow) ∧
              ∀ p₀ : Surgery.Topology.CutoffParameters,
                p₀.fixed = fixed → p₀.recenterConstant = recenterConstant →
                p₀.modelOrder = m → p₀.modelRadius = Dcap → p₀.modelAccuracy = accuracy →
                H.hasCanonicalCutoffRecords p₀ η ρ₀ → K.hasCanonicalCutoffRecords p₀ η ρ₀) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_uniform_horn_cutoff_history_extension_at_scale_with_record_windows_precision_bound.{u}
  obtain ⟨eta, heta, htopology⟩ :=
    Surgery.Topology.GeometricCutoffRecord.exists_poincareStandardDiscarded_cutting_scale_of_incoming.{u}
  obtain ⟨C, hC, hthreshold⟩ := htopology eta heta le_rfl
  refine ⟨fixed, c, hc, ?_⟩
  intro Dcap hDcap hDfit m accuracy haccuracy η ρ₀ hη hρ₀
  obtain ⟨δ, ε₀, hδ, hδ1, hδη, hε₀, hmake⟩ :=
    hfactory Dcap hDcap hDfit m accuracy haccuracy (min eta η) (lt_min heta hη)
  obtain ⟨Cp, Λ, hCp, hΛ, hpresentation⟩ :=
    OneStepIncoming.exists_neckRadius_terminalCorePresentation_with_scale_bound hε₀
  refine ⟨δ, ε₀, C, Λ, hδ, hδ1, hδη.trans (min_le_right _ _), hε₀, hC, hΛ, ?_⟩
  intro D hρseed P₀ g₀ H initial htime hstage hstart hinit
  obtain ⟨R, _, hclass⟩ := hthreshold D.stage D.startTime D.endTime D.slab D.terminal
  obtain ⟨q, _, hpresent⟩ := hpresentation D
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotectρ, P, _, hRP, _, _⟩ :=
    hpresent (max q (Cp * R)) (le_max_left _ _)
  have hprotected : R < (P.coreRadius ^ 2)⁻¹ := by
    have hh : Cp * R < Cp * (P.coreRadius ^ 2)⁻¹ := (le_max_right _ _).trans_lt hRP
    exact (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le hCp)).mp hh
  let Q := max (max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹)
    (((δ ^ 2 * ρ D.endTime) ^ 2)⁻¹) + 1
  have hQscale : max (2 * Λ) (C ^ 2) * (P.coreRadius ^ 2)⁻¹ < Q := by
    dsimp [Q]
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hQnominal : (((δ ^ 2 * ρ D.endTime) ^ 2)⁻¹) < Q := by
    dsimp [Q]
    exact (le_max_right _ _).trans_lt (lt_add_one _)
  have hA : 0 ≤ (P.coreRadius ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  have hQhorn : 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hA).trans_lt hQscale
  have hQtop : C ^ 2 * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hA).trans_lt hQscale
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQ, hS, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpD, hpAcc, hprotect, hmeets, hNscale, hNrecord, hTube, hrecord, hvol, hcap⟩ :=
    hmake H initial htime (D.withNeckRadius ρ hρ) hstage hstart hinit P le_rfl Q hQhorn hQnominal
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotectρ, P, Q,
    Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    rfl, hQscale, hQ, hS, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpD, hpAcc, hprotect, hmeets, hNscale, hNrecord, hTube, ?_, hvol, hcap⟩
  intro hback
  have hbackRecord : ∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i (Nrecord j) (Real.sqrt Q⁻¹)) := by
    intro j
    obtain ⟨B⟩ := hback (eOriginal.symm j)
    have he := hNrecord (eOriginal.symm j)
    rw [eOriginal.apply_symm_apply] at he
    rw [he]
    change Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i
      (((((NOriginal (eOriginal.symm j)).monoDelta (hδOriginal (eOriginal.symm j)) hδ1').lowerOrder
        (horder (eOriginal.symm j))).rotatedDatum (rotation (eOriginal.symm j))
        (hmark (eOriginal.symm j)) (side (eOriginal.symm j))).oriented.toNormalizedNeck) _)
    exact ⟨Surgery.Topology.IncomingBackwardNeck.oriented _ (B.rotatedDatum
      (rotation (eOriginal.symm j)) (hmark (eOriginal.symm j)) (side (eOriginal.symm j)))⟩
  obtain ⟨G, hGdelta, hGorder, hGneck, hGscale, hcanonical⟩ := hrecord hbackRecord
  obtain ⟨hKincoming, hKterminal, hKstd, hKboundary⟩ :=
    incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq E
      hsrc hout hsrcTime houtTime hOld hEvent
  have hcomplete := (K.toHistory.event i).transition.toSmoothCutCapCompletion
    (hKboundary.mpr hBoundary)
  have hstd := hclass K.toHistory i hsrc hsrcTime houtTime
    (hKincoming.trans (heq_of_eq hS)) (hKterminal.trans hL)
    parameters G
    (by intro j; rw [hGdelta]; exact hδη.trans (min_le_left _ _))
    (by rw [hpR]; exact hprotected)
    (by intro j; rw [hpR, hGscale]; exact hQtop) hcomplete
  refine ⟨G, hGdelta, hGorder, hGneck, hGscale, hKstd.mp hstd, hstd, hcanonical, ?_⟩
  intro p₀ hpf hpc hpm hpD₀ hpε hInv
  obtain ⟨Eappend, hOldAppend, hInitial, _, hK⟩ := happend
  apply H.hasCanonicalCutoffRecords_of_appendEvent_eq K Eappend hOldAppend hInitial hK i hi
    hInv G (hpFixed.trans hpf.symm) (hpD.trans hpD₀.symm)
      (hpM.trans hpm.symm) (hpAcc.trans hpε.symm) (hpC.trans hpc.symm) hcanonical
  · rw [hpδ]
    exact hδη.trans (min_le_right _ _)
  · rw [hpρ]
    exact (hρle D.endTime (D.startTime_nonneg.trans D.startTime_lt_endTime.le)).trans hρseed

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

private theorem cap_neck_chart_mono_tolerances
    {M : Type u} [TopologicalSpace M] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace M] [IsManifold DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel ∞ M]
    [T2Space M] [SigmaCompactSpace M] {D : Analysis.TimeInterval.RealTimeInterval}
    {S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.ThreeManifold.CapCore.ThreeSpaceModel) (M := M)} {eps eps' C1 C2 : ℝ} {x : M} {t : ℝ}
    {W : CanonicalWitness S D eps C1 C2 x t} (hW : W.capTubeHasNeckChart eps)
    (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    (W.monoEps heps hsmall).capTubeHasNeckChart eps' := by
  intro cap depth htag
  obtain ⟨v, nk, hmap⟩ := hW.mono_eps heps hsmall cap depth htag
  exact ⟨v, nk.mono heps hsmall, hmap⟩

private theorem canonical_neighborhoods_of_incoming_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b s t : ℝ}
    {G : P.IncomingSlab a s} {F : Q.IncomingSlab b t}
    (hP : P = Q) (ha : a = b) (hs : s = t) (hG : HEq G F)
    {eps C1 C2 q : ℝ}
    (hcanonical : ∀ x : Q.Carrier, ∀ v ∈ Ioo b t, q < F.flow.scalar v x →
      ∃ W : CanonicalWitness F.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ F.lt) eps C1 C2 x v, W.capTubeHasNeckChart eps) :
    ∀ x : P.Carrier, ∀ v ∈ Ioo a s, q < G.flow.scalar v x →
      ∃ W : CanonicalWitness G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps C1 C2 x v, W.capTubeHasNeckChart eps := by
  cases hP
  cases ha
  cases hs
  cases eq_of_heq hG
  exact hcanonical

private theorem derivative_bound_of_incoming_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b s t : ℝ}
    {G : P.IncomingSlab a s} {F : Q.IncomingSlab b t}
    (hP : P = Q) (ha : a = b) (hs : s = t) (hG : HEq G F) {Ctime : ℝ≥0} {q : ℝ}
    (hbound : ∀ x : Q.Carrier, ∀ v ∈ Ioo b t, q < F.flow.scalar v x →
      |derivWithin (fun w => F.flow.scalar w x) (Iic v) v| ≤ Ctime * F.flow.scalar v x ^ 2) :
    ∀ x : P.Carrier, ∀ v ∈ Ioo a s, q < G.flow.scalar v x →
      |derivWithin (fun w => G.flow.scalar w x) (Iic v) v| ≤ Ctime * G.flow.scalar v x ^ 2 := by
  cases hP
  cases ha
  cases hs
  cases eq_of_heq hG
  exact hbound

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.exists_poincareStandardDiscarded_tolerance_of_spatial_neighborhoods :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : Surgery.Topology.RetainedCoreHistory.{u}} {i : Fin H.eventCount}
        {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s),
        H.stage i.castSucc = P → H.stage i.succ = Q → H.time i.castSucc = a → H.time i.succ = s →
      ∀ hOld : E.old = E.transition.trace.retainedCore,
        HEq (H.coreEvent i) (E.toRetainedCoreEvent hOld) → E.transition.boundaryFrameReversing →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (Record : Surgery.Topology.GeometricCutoffRecord H.toHistory i parameters)
        (C q0 q : ℝ) (Ctime : ℝ≥0), 0 ≤ C → 0 < q0 →
        q < ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
        (∀ j, C * ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ < (Record.neck j).scale) →
        (∀ j, Record.delta j ≤ eps) →
        (∀ x : P.Carrier, ∀ t ∈ Ioo a s, q0 < E.incoming.flow.scalar t x →
          |derivWithin (fun v => E.incoming.flow.scalar v x) (Iic t) t| ≤
            Ctime * E.incoming.flow.scalar t x ^ 2) →
        (∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < E.incoming.flow.scalar t x →
          ¬ Nonempty (SpatialNeck (E.incoming.flow.metric t) eps x) →
          ∃ U : Set P.Carrier,
            (∀ y ∈ U, ∀ z ∈ U, E.incoming.flow.scalar t y ≤ C * E.incoming.flow.scalar t z) ∧
            (U = connectedComponent x ∨
              ∃ V : Set P.Carrier, Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore V) ∧ V ⊆ U ∧
                riemannianBallOf (E.incoming.flow.metric t) x
                  (1000 / Real.sqrt (metricScalarAt (E.incoming.flow.metric t) x)) ⊆ interior V)) →
        (∀ (c : ConnectedComponents P.Carrier) (t : ℝ), t ∈ Ioo a s →
          ∀ x : (P.toClosedOrientedManifold.component c).Carrier, q < E.incoming.flow.scalar t x.val →
          ¬ Nonempty (SpatialNeck ((E.incoming.flow.metric t).restrictOpen (P.componentOpen c)) eps x) →
          Nonempty (PositiveComponent (M := (P.toClosedOrientedManifold.component c).Carrier) univ) ∨
          admitsConstantPositiveSectionalCurvature (I := Background.ThreeModel)
            (M := (P.toClosedOrientedManifold.component c).Carrier) ∨
          ∃ (K : CompactDomain (P.toClosedOrientedManifold.component c).Carrier)
            (v : (P.toClosedOrientedManifold.component c).Carrier)
            (nk : SpatialNeck ((E.incoming.flow.metric t).restrictOpen (P.componentOpen c)) eps v)
            (level : ℝ),
            0 < metricScalarAt ((E.incoming.flow.metric t).restrictOpen (P.componentOpen c)) x ∧
            Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ |level| ≤ 4 ∧
            frontier K.carrier = range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (z, level)) ∧
            riemannianBallOf ((E.incoming.flow.metric t).restrictOpen (P.componentOpen c)) x
              (1000 / Real.sqrt (metricScalarAt
                ((E.incoming.flow.metric t).restrictOpen (P.componentOpen c)) x)) ⊆ interior K.carrier) →
        E.poincareStandardDiscarded ∧ (H.toHistory.event i).poincareStandardDiscarded := by
  obtain ⟨eta, heta, hclass⟩ :=
    Surgery.Topology.GeometricCutoffRecord.exists_poincareStandardDiscarded_tolerance_of_spatial_neighborhoods.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps P Q H i a s E hsrc hout hstart hend hOld hEvent hBoundary
    parameters Record C q0 q Ctime hC hq0 hprotected hscale hdelta hbound hspatial hcomponents
  cases hsrc
  cases hout
  cases hstart
  cases hend
  obtain ⟨hKincoming, _, hKstd, hKboundary⟩ :=
    incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq E
      rfl rfl rfl rfl hOld hEvent
  have hG : (H.coreEvent i).toMetricCutCapEvent.incoming = E.incoming := eq_of_heq hKincoming
  have hstd := hclass eps heps H.toHistory i parameters Record hdelta C q0 q Ctime hC hq0
    hprotected hscale
    (by rw [← hG] at hbound; exact hbound)
    (by rw [← hG] at hspatial; exact hspatial)
    (by rw [← hG] at hcomponents; exact hcomponents)
    ((H.toHistory.event i).transition.toSmoothCutCapCompletion (hKboundary.mpr hBoundary))
  exact ⟨hKstd.mp hstd, hstd⟩

private theorem exists_poincareStandardDiscarded_of_retainedEvent_heq_tolerance :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : Surgery.Topology.RetainedCoreHistory.{u}} {i : Fin H.eventCount}
        {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s),
        H.stage i.castSucc = P → H.stage i.succ = Q → H.time i.castSucc = a → H.time i.succ = s →
      ∀ hOld : E.old = E.transition.trace.retainedCore,
        HEq (H.coreEvent i) (E.toRetainedCoreEvent hOld) → E.transition.boundaryFrameReversing →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (Record : Surgery.Topology.GeometricCutoffRecord H.toHistory i parameters)
        (C1 C2 q A Qscale : ℝ), 1 ≤ C2 → 0 < q → q < A → C2 ^ 2 * A < Qscale →
        ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ = A →
        (∀ j, Record.delta j ≤ eps) → (∀ j, (Record.neck j).scale = Qscale) →
        (∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < E.incoming.flow.scalar t x →
          ∃ W : CanonicalWitness E.incoming.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ E.incoming.lt) eps C1 C2 x t, W.capTubeHasNeckChart eps) →
        ∀ Ctime : ℝ≥0, (∀ x : P.Carrier, ∀ t ∈ Ioo a s, q < E.incoming.flow.scalar t x →
          |derivWithin (fun v => E.incoming.flow.scalar v x) (Iic t) t| ≤
            Ctime * E.incoming.flow.scalar t x ^ 2) →
        E.poincareStandardDiscarded ∧ (H.toHistory.event i).poincareStandardDiscarded := by
  obtain ⟨eta, heta, hclass⟩ :=
    Surgery.Topology.GeometricCutoffRecord.exists_poincareStandardDiscarded_tolerance_of_canonical_neighborhoods.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps P Q H i a s E hsrc hout hstart hend hOld hEvent hBoundary
    parameters Record C1 C2 q A Qscale hC2 hq hqA hscale hA hdelta hneck hcanonical Ctime hderiv
  obtain ⟨hKincoming, _, hKstd, hKboundary⟩ :=
    incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq E
      hsrc hout hstart hend hOld hEvent
  have hcanonicalK := canonical_neighborhoods_of_incoming_heq hsrc hstart hend hKincoming hcanonical
  have hderivK := derivative_bound_of_incoming_heq hsrc hstart hend hKincoming hderiv
  have hstd := hclass eps heps H.toHistory i parameters Record hdelta C1 C2 q hC2 hq
    (hA.symm ▸ hqA) (fun j => by rw [hA, hneck]; exact hscale) hcanonicalK Ctime hderivK
    ((H.toHistory.event i).transition.toSmoothCutCapCompletion (hKboundary.mpr hBoundary))
  exact ⟨hKstd.mp hstd, hstd⟩

theorem exists_horn_cutoff_with_volume_decrease_and_standard_discard_of_canonical_neighborhoods
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∃ εcan : ℝ, 0 < εcan ∧ εcan < 1 / 11 ∧
    ∀ C1 C2 : ℝ, 1 ≤ C2 →
    ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧
    ∀ q0 qcan originalCoreFloor protectedFloor : ℝ,
      0 < q0 → 0 < qcan → 0 < originalCoreFloor → 0 < protectedFloor →
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ Λq * max q0 1 ≤ Q ∧ v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    originalCoreFloor ≤ D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime →
    protectedFloor ≤ D.parameters.protectedRadius D.endTime →
    (∀ y, ∀ t ∈ Ioo D.startTime D.endTime, qcan < D.slab.flow.scalar t y →
      |derivWithin (fun v => D.slab.flow.scalar v y) (Iic t) t| ≤
        Ctime * D.slab.flow.scalar t y ^ 2) →
    (∀ x t, t ∈ Ioo D.startTime D.endTime → qcan < D.slab.flow.scalar t x →
      ∃ W : CanonicalWitness D.slab.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ D.slab.lt) εcan C1 C2 x t, W.capTubeHasNeckChart εcan) →
    ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
      (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
      (Antitone D.parameters.neckRadius → Antitone ρ) ∧
      (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
      (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
        Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
      D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
      let D' := D.withNeckRadius ρ hρ
      ∃ P : TerminalCorePresentation D' ε₀ Λ,
        P.coreRadius = D.parameters.delta D.endTime * ρ D.endTime ∧
        qcan < (P.coreRadius ^ 2)⁻¹ ∧
        (P.coreRadius ^ 2)⁻¹ ≤
          max (max ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)^2)⁻¹
            ((D.parameters.protectedRadius D.endTime)^2)⁻¹) (4 * (max (C * qcan) 0 + 1) / C) ∧
        (∀ x : D.slab.terminalRegularOpen,
          metricScalarAt D.terminal.metric x ≤ ((D.parameters.protectedRadius D.endTime)^2)⁻¹ →
            ∃ c ∈ P.component, x ∈ interior (P.core c)) ∧
        (∀ c e, ∃ (p : D.slab.terminalRegularOpen)
          (N : SpatialNeck D.terminal.metric (1 / 156000) p) (level : ℝ),
          |level| ≤ 3 ∧ metricScalarAt D.terminal.metric p ≤ 2 * Λ * (P.coreRadius ^ 2)⁻¹ ∧
          ∀ y, P.horn c e (y, 0) = N.map (y, level)) ∧
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D'.stage Qout D'.startTime D'.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D'.slab ∧ HEq E.terminal D'.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D'.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D'.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D'.stage ∧ K.time i.castSucc = D'.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D'.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D'.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D'.parameters.neckRadius D'.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * ε₀ ∧ ⌊ε₀⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow) ∧
          E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded ∧
          (p₀.fixed = fixed → p₀.recenterConstant = recenterConstant →
            p₀.modelOrder = m → p₀.modelAccuracy = accuracy → ηrecord ≤ δold →
            D.parameters.neckRadius D.endTime ≤ ρold →
              K.hasCanonicalCutoffRecords p₀ δold ρold)) ∧
        (∃ Kvol : Set D'.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure Background.ThreeModel D'.slab.terminalRegularOpen D'.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_horn_cutoff_with_uniform_volume_decrease_above_scale_of_core_radius_lower_bound
      P₀ g₀
  obtain ⟨eta, heta, htopology⟩ :=
    exists_poincareStandardDiscarded_of_retainedEvent_heq_tolerance.{u}
  let epsTop := min eta (1 / 22)
  have hTop : 0 < epsTop := lt_min heta (by norm_num)
  have hTopSmall : epsTop < 1 / 11 := (min_le_right _ _).trans_lt (by norm_num)
  refine ⟨fixed, c, hc, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy (min ηrecord epsTop) (lt_min hηrecord hTop)
  have hδrecord : δ ≤ ηrecord := hδη.trans (min_le_left _ _)
  have hδTop : δ ≤ epsTop := hδη.trans (min_le_right _ _)
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδrecord, hε₀, hΛq, ?_⟩
  obtain ⟨epsGeometry, hGeom, hGeomSmall, hgeometry⟩ :=
    OneStepIncoming.exists_neckRadius_terminalCorePresentation_with_radius_lower_bound_of_canonical_neighborhoods.{u} hε₀
  let epsCan := min epsGeometry epsTop
  refine ⟨epsCan, lt_min hGeom hTop, (min_le_left _ _).trans_lt hGeomSmall, ?_⟩
  intro C1 C2 hC2
  obtain ⟨C, Λ, hC, hΛ, hgeometry⟩ := hgeometry C1 C2 hC2
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro q0 qcan originalCoreFloor protectedFloor hq0 hqcan hcoreFloor hprotectedFloor
  obtain ⟨radiusFloor, hradiusFloor, hgeometry⟩ :=
    hgeometry (C * qcan) originalCoreFloor protectedFloor
      (mul_pos (zero_lt_one.trans_le hC) hqcan) hcoreFloor hprotectedFloor
  obtain ⟨Q, v, hQ, hv, hQmin, hQtopFloor, hvQ, hmake⟩ :=
    hmake q0 hq0 Λ radiusFloor hΛ hradiusFloor (C2 ^ 2 * (radiusFloor ^ 2)⁻¹)
  refine ⟨Q, v, hQ, hv, hQmin, hvQ, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal hcore hprotected hderivCan hcanonical
  have hgeo : ∀ x t, t ∈ Ioo D.startTime D.endTime → C * qcan < D.slab.flow.scalar t x →
      ∃ W : CanonicalWitness D.slab.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ D.slab.lt) epsGeometry C1 C2 x t, W.capTubeHasNeckChart epsGeometry := by
    intro x t ht hx
    have hqle : qcan ≤ C * qcan := le_mul_of_one_le_left hqcan.le hC
    obtain ⟨W, hW⟩ := hcanonical x t ht (hqle.trans_lt hx)
    exact ⟨W.monoEps (min_le_left _ _) hGeomSmall,
      cap_neck_chart_mono_tolerances hW (min_le_left _ _) hGeomSmall⟩
  have htop : ∀ x t, t ∈ Ioo D.startTime D.endTime → qcan < D.slab.flow.scalar t x →
      ∃ W : CanonicalWitness D.slab.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ D.slab.lt) epsTop C1 C2 x t, W.capTubeHasNeckChart epsTop := by
    intro x t ht hx
    obtain ⟨W, hW⟩ := hcanonical x t ht hx
    exact ⟨W.monoEps (min_le_right _ _) hTopSmall,
      cap_neck_chart_mono_tolerances hW (min_le_right _ _) hTopSmall⟩
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hfloor, _, hscale, hupper, hlow, hbase⟩ := hgeometry D hcore hprotected hgeo
  have hqcore : qcan < (P.coreRadius ^ 2)⁻¹ :=
    (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le hC)).mp hscale
  have hQtop : C2 ^ 2 * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_left
      (inv_anti₀ (sq_pos_of_pos hradiusFloor) ((sq_le_sq₀ hradiusFloor.le P.coreRadius_pos.le).mpr hfloor))
      (sq_nonneg C2)).trans_lt hQtopFloor
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hqcore, hupper, hlow, hbase, ?_⟩
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    hrecord, hvol, hcap⟩ :=
    hmake p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing
      (stepParameters.withNeckRadius ρ hρ) hinit hderiv hfinal P le_rfl le_rfl hfloor
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ := hrecord
  have htopE : ∀ x t, t ∈ Ioo D.startTime D.endTime → qcan < E.incoming.flow.scalar t x →
      ∃ W : CanonicalWitness E.incoming.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ E.incoming.lt) epsTop C1 C2 x t, W.capTubeHasNeckChart epsTop :=
    canonical_neighborhoods_of_incoming_heq rfl rfl rfl (heq_of_eq hG) htop
  have hderivE : ∀ x, ∀ t ∈ Ioo D.startTime D.endTime, qcan < E.incoming.flow.scalar t x →
      |derivWithin (fun v => E.incoming.flow.scalar v x) (Iic t) t| ≤
        Ctime * E.incoming.flow.scalar t x ^ 2 :=
    derivative_bound_of_incoming_heq rfl rfl rfl (heq_of_eq hG) hderivCan
  obtain ⟨hstdE, hstdK⟩ := htopology epsTop (min_le_left _ _) E
    hsrc hout hsrcTime houtTime hOld hEvent hBoundary parameters Record C1 C2 qcan
    (P.coreRadius ^ 2)⁻¹ Q hC2 hqcan hqcore hQtop
    (by rw [hpR]) (by intro j; rw [hRecordDelta]; exact hδTop) hRecordScale htopE Ctime hderivE
  have hcarry : p₀.fixed = fixed → p₀.recenterConstant = c →
      p₀.modelOrder = m → p₀.modelAccuracy = accuracy → ηrecord ≤ δold →
      D.parameters.neckRadius D.endTime ≤ ρold →
      K.hasCanonicalCutoffRecords p₀ δold ρold := by
    intro hfixed hrecenter hmodelOrder hmodelAccuracy hηold hρold
    obtain ⟨Eappend, hOldAppend, hInitial, _, hK⟩ := happend
    apply H.hasCanonicalCutoffRecords_of_appendEvent_eq K Eappend hOldAppend hInitial hK i hi
      hInv Record (hpFixed.trans hfixed.symm) (hpDnew.trans hpD.symm)
      (hpM.trans hmodelOrder.symm) (hpAcc.trans hmodelAccuracy.symm)
      (hpC.trans hrecenter.symm) hRecordWindows
    · rw [hpδ]
      exact hδrecord.trans hηold
    · rw [hpρ]
      exact (hρle D.endTime (D.startTime_nonneg.trans D.startTime_lt_endTime.le)).trans hρold
  exact ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows,
      hstdE, hstdK, hcarry⟩, hvol, hcap⟩

theorem exists_horn_cutoff_with_volume_decrease_and_standard_discard_of_spatial_neighborhoods
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0)
    (hmargin : Dtrace + 1 ≤ Dbig) (htol : 0 < tol) (htolsmall : tol ≤ 1 / 1000)
    (hr : DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r)
    (hfit : 64 * (r + tol⁻¹) < Dtrace) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∃ εold δold epsSpatial : ℝ, 0 < εold ∧ 0 < δold ∧ 0 < epsSpatial ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∀ q0 : ℝ, 0 < q0 →
    ∃ δ ε₀ Qmin : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Qmin ∧
    ∀ Λmax coreFloor Cscalar : ℝ, 1 ≤ Λmax → 0 < coreFloor → 0 ≤ Cscalar → ∀ Qlower : ℝ,
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ Qmin ≤ Q ∧ Qlower < Q ∧ v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ) (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) = H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ ε₀ →
      Λ ≤ Λmax → coreFloor ≤ P.coreRadius →
      ∀ qcan : ℝ, qcan < (P.coreRadius ^ 2)⁻¹ →
        (∀ x : (H.stage (Fin.last H.eventCount)).Carrier, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, qcan < G.flow.scalar t x →
          ¬ Nonempty (SpatialNeck (G.flow.metric t) epsSpatial x) →
          ∃ U : Set (H.stage (Fin.last H.eventCount)).Carrier,
            (∀ y ∈ U, ∀ z ∈ U, G.flow.scalar t y ≤ Cscalar * G.flow.scalar t z) ∧
            (U = connectedComponent x ∨
              ∃ V : Set (H.stage (Fin.last H.eventCount)).Carrier, Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore V) ∧ V ⊆ U ∧
                riemannianBallOf (G.flow.metric t) x
                  (1000 / Real.sqrt (metricScalarAt (G.flow.metric t) x)) ⊆ interior V)) →
        (∀ (c : ConnectedComponents (H.stage (Fin.last H.eventCount)).Carrier) (t : ℝ), t ∈ Ioo (H.time (Fin.last H.eventCount)) s →
          ∀ x : ((H.stage (Fin.last H.eventCount)).toClosedOrientedManifold.component c).Carrier, qcan < G.flow.scalar t x.val →
          ¬ Nonempty (SpatialNeck ((G.flow.metric t).restrictOpen ((H.stage (Fin.last H.eventCount)).componentOpen c)) epsSpatial x) →
          Nonempty (PositiveComponent (M := ((H.stage (Fin.last H.eventCount)).toClosedOrientedManifold.component c).Carrier) univ) ∨
          admitsConstantPositiveSectionalCurvature (I := Background.ThreeModel)
            (M := ((H.stage (Fin.last H.eventCount)).toClosedOrientedManifold.component c).Carrier) ∨
          ∃ (K : CompactDomain ((H.stage (Fin.last H.eventCount)).toClosedOrientedManifold.component c).Carrier)
            (v : ((H.stage (Fin.last H.eventCount)).toClosedOrientedManifold.component c).Carrier)
            (nk : SpatialNeck ((G.flow.metric t).restrictOpen ((H.stage (Fin.last H.eventCount)).componentOpen c)) epsSpatial v)
            (level : ℝ),
            0 < metricScalarAt ((G.flow.metric t).restrictOpen ((H.stage (Fin.last H.eventCount)).componentOpen c)) x ∧
            Nonempty (DifferentialGeometry.Topology.ThreeManifold.CapCore K.carrier) ∧ |level| ≤ 4 ∧
            frontier K.carrier = range (fun z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 => nk.map (z, level)) ∧
            riemannianBallOf ((G.flow.metric t).restrictOpen ((H.stage (Fin.last H.eventCount)).componentOpen c)) x
              (1000 / Real.sqrt (metricScalarAt
                ((G.flow.metric t).restrictOpen ((H.stage (Fin.last H.eventCount)).componentOpen c)) x)) ⊆ interior K.carrier) →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧ parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * ε ∧ ⌊ε⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow)) ∧
        E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, hfactory⟩ :=
    exists_horn_cutoff_with_uniform_volume_decrease_above_scale_of_core_radius_lower_bound
      P₀ g₀
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨epsSpatial, hSpatial, htopology⟩ :=
    EventData.MetricCutCapEvent.exists_poincareStandardDiscarded_tolerance_of_spatial_neighborhoods.{u}
  refine ⟨fixed, c, hc, εold, δold, epsSpatial, hεold, hδold, hSpatial, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord q0 hq0
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy (min ηrecord epsSpatial) (lt_min hηrecord hSpatial)
  have hQmin : 0 < Λq * max q0 1 :=
    mul_pos hΛq (zero_lt_one.trans_le (le_max_right _ _))
  have hmake := hmake q0 hq0
  refine ⟨δ, ε₀, Λq * max q0 1, hδ, hδ1, hδη.trans (min_le_left _ _), hε₀, hQmin, ?_⟩
  intro Λmax coreFloor Cscalar hΛmax hcoreFloor hCscalar Qlower
  obtain ⟨Q, v, hQ, hv, hQmin, hQlower, hvQ, hproduce⟩ :=
    hmake Λmax coreFloor hΛmax hcoreFloor (max Qlower (Cscalar * (coreFloor ^ 2)⁻¹))
  refine ⟨Q, v, hQ, hv, hQmin, (le_max_left _ _).trans_lt hQlower, hvQ, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal ε Λ P hε hΛ hcore qcan hqcan hspatial hcomponents
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotected, hretained, hNscale, hsource, hNrecord, hTube,
    hrecord, hvol, hcap⟩ :=
    hproduce p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit
      hderiv hfinal P hε hΛ hcore
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ := hrecord
  have hcoreInv : (P.coreRadius ^ 2)⁻¹ ≤ (coreFloor ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hcoreFloor) ((sq_le_sq₀ hcoreFloor.le P.coreRadius_pos.le).mpr hcore)
  have htopscale : Cscalar * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_left hcoreInv hCscalar).trans_lt
      ((le_max_right _ _).trans_lt hQlower)
  have hprotectedRecord : qcan < ((parameters.protectedRadius (K.time i.succ)) ^ 2)⁻¹ := by
    rw [hpR]
    exact hqcan
  have hscaleRecord (j : (K.toHistory.event i).transition.trace.tubes.Index) :
      Cscalar * ((parameters.protectedRadius (K.time i.succ)) ^ 2)⁻¹ < (Record.neck j).scale := by
    rw [hpR, hRecordScale]
    exact htopscale
  obtain ⟨hstdE, hstdK⟩ := htopology epsSpatial le_rfl E
    hsrc hout hsrcTime houtTime hOld hEvent hBoundary parameters Record Cscalar q0 qcan Ctime
    hCscalar hq0 hprotectedRecord hscaleRecord
    (by intro j; rw [hRecordDelta]; exact hδη.trans (min_le_right _ _))
    (by rw [hG]; exact hfinal)
    (by rw [hG]; exact hspatial)
    (by rw [hG]; exact hcomponents)
  exact ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotected, hretained, hNscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩,
    hstdE, hstdK, hvol, hcap⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract
end


open DifferentialGeometry.RicciFlow.Surgery.Contract (exists_uniform_selected_neck_retained_append_backward nonempty_incomingBackwardNeck_record_of_selected_restrictions)

open DifferentialGeometry.RicciFlow.Surgery.Contract (incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq)
open DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory (hasCanonicalCutoffRecords_of_appendEvent_eq)

set_option autoImplicit false

noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal
open scoped EuclideanSpace

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem exists_horn_cutoff_record_at_scale_of_prepared_history_of_fineCutNecks :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∃ εcoarse : ℝ, 0 < εcoarse ∧
    ∀ (Dtrace r tol a₀ : ℝ) (Ctime : ℝ≥0), 0 < a₀ → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ Dcap : ℝ, 0 < Dcap → DifferentialGeometry.Geometry.Neck.transitionEnd < Dcap + 1 →
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy →
    ∀ ηrecord : ℝ, 0 < ηrecord →
    ∀ a : ℝ, 0 < a →
    ∀ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∀ q0 : ℝ, 0 < q0 →
    ∀ {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
      (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ (s : ℝ)
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters)
      (_ : G.flow.metric (H.time (Fin.last H.eventCount)) =
        H.initialMetric (Fin.last H.eventCount)),
    a ≤ s →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    ∀ (parameters : Surgery.Topology.CutoffParameters) (records : ∀ j : Fin H.eventCount,
      Surgery.Topology.GeometricCutoffRecord H.toHistory j parameters),
    (∀ y, Surgery.Topology.InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ y) →
    (∀ y, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) y) →
    (∀ j b, (records j).delta b ≤ δold) → parameters.modelAccuracy ≤ εold →
    Dtrace + 1 ≤ parameters.modelRadius → ⌈tol⁻¹⌉₊ + 2 ≤ parameters.modelOrder →
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    (∀ j : Fin H.eventCount, Perelman.PhiAlmostNonnegative (H.toHistory.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) phi) →
    Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi →
    (∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex) (z : Topology.Manifold.ThreeBall),
      ((records j).static b).neck.scale / 2 ≤ metricScalarAt ((records j).static b).witness.metric
        (((records j).static b).witness.cap z)) →
    ∀ (center : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex →
        (H.toHistory.event j).incoming.terminalRegularOpen)
      (precision : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex → ℝ)
      (order : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex → ℕ)
      (d : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex),
        normalizedDatum (H.toHistory.event j).terminal.metric (center j b) (precision j b)
          (order j b))
      (w : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex),
        StandardCap.CanonicalStaticInsertionWitness (d j b)
          parameters.fixed.collarLength parameters.fixed.collar_pos parameters.modelRadius
          parameters.modelOrder parameters.modelAccuracy)
      (Jbig : ∀ j : Fin H.eventCount, (H.toHistory.event j).RetainedBoundaryIndex →
        StaticCap.standardCapWindow parameters.modelRadius → (H.stage j.succ).Carrier),
    (∀ j b, IsSmoothEmbedding DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Jbig j b)) →
    (∀ j b y (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y), (w j b).windowMetric.inner y v z =
      ((records j).static b).neck.scale * (H.initialMetric j.succ).inner (Jbig j b y)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y v)
        (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Jbig j b) y z)) →
    (∀ j b z, ∃ u : StaticCap.standardCapWindow parameters.modelRadius,
      ‖u.val‖ ≤ DifferentialGeometry.Geometry.Neck.transitionEnd ∧
      Jbig j b u = ((records j).static b).inclusion (((records j).static b).witness.cap z)) →
      ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ εcoarse →
      ∀ {εc Qc : ℝ}, 0 < εc → εc ≤ ε → εc ≤ ε₀ → P.FineCutNecks εc Qc →
      ∀ Q : ℝ, 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q →
      (((δ ^ 2 * D.parameters.neckRadius D.endTime) ^ 2)⁻¹) < Q → Λq * max q0 1 ≤ Q → Qc ≤ Q →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dcap ∧
        parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * εc ∧ ⌊εc⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, εcoarse, hεcoarse, hfactory⟩ :=
    exists_horn_cutoff_history_extension_with_canonical_windows_of_fineCutNecks.{u}
  refine ⟨fixed, c, hc, εcoarse, hεcoarse, ?_⟩
  intro Dtrace r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hthreshold⟩ :=
    exists_uniform_selected_neck_retained_append_backward Dtrace r tol a₀ Ctime ha₀ htol htolsmall
      hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro Dcap hDcap hDfit m accuracy haccuracy ηrecord hηrecord a ha phi hphi
  obtain ⟨δ, εfactory, hδ, hδ1, hδη, hεfactory, hmake⟩ :=
    hfactory Dcap hDcap hDfit m accuracy haccuracy ηrecord hηrecord
  let k := max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)
  obtain ⟨ηstar, mstar, Λq, hηδ, hkm, hηstar, hΛq, hback⟩ :=
    hthreshold hδ hδ1 k a ha phi hphi
  let ε₀ := min εfactory (min (ηstar / 2) (((mstar : ℝ) + 1)⁻¹))
  have hε₀ : 0 < ε₀ := lt_min hεfactory (lt_min (half_pos hηstar) (by positivity))
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, ?_⟩
  intro q0 hq0 P₀ g₀ H initial htime s G L hsing stepParameters hinit hsa D
    pold records hfixed hlower hdelta hacc hmargin hm hderiv hfinal hpinch hpinchFinal hcap
    center precision order d w Jbig hJbig hzero hmark ε Λ P hε εc Qc hεc hεcε hεc₀ hfine
    Q hQscale hQnominal hQlarge hQc
  have hεfactory' : εc ≤ εfactory := hεc₀.trans (min_le_left _ _)
  have hεη : 2 * εc ≤ ηstar := by
    have hh := hεc₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith only [hh]
  have hεm : (mstar : ℝ) + 1 ≤ εc⁻¹ := by
    have hh : εc ≤ ((mstar : ℝ) + 1)⁻¹ :=
      hεc₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [inv_inv] using inv_anti₀ hεc hh
  have hmFloor : mstar ≤ ⌊εc⁻¹⌋₊ + 1 :=
    (Nat.le_floor (by linarith only [hεm] : (mstar : ℝ) ≤ εc⁻¹)).trans (Nat.le_succ _)
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmarkN, side, horderN, hδ1', Nrecord, eOriginal, hcutoff⟩ :=
    hmake H initial htime D rfl rfl (heq_of_eq hinit) P hε hεc hεcε hεfactory' hfine Q hQscale
      hQnominal hQc
  have hQ := hcutoff.1
  have hG := hcutoff.2.1
  have hL := hcutoff.2.2.1
  have hBoundary := hcutoff.2.2.2.1
  have hprefix := hcutoff.2.2.2.2.1
  have hhor := hcutoff.2.2.2.2.2.1
  have hcount := hcutoff.2.2.2.2.2.2.1
  have hlasttime := hcutoff.2.2.2.2.2.2.2.1
  have hlaststage := hcutoff.2.2.2.2.2.2.2.2.1
  have hlastmetric := hcutoff.2.2.2.2.2.2.2.2.2.1
  have hi := hcutoff.2.2.2.2.2.2.2.2.2.2.1
  have hsrc := hcutoff.2.2.2.2.2.2.2.2.2.2.2.1
  have hsrcTime := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hout := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have houtTime := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEvent := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have happend := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpδ := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpR := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpρ := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpFixed := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpC := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpM := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpD := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpAcc := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hprotected := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hretained := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscale := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsource := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNrecord := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTube := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrecord := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvol := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcapNew := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hcutoff
  have hB : ∀ j, Nonempty (Surgery.Topology.IncomingBackwardNeck K.toHistory i
      (((NOriginal j).monoDelta (hδOriginal j) hδ1').lowerOrder (horderN j)) (Real.sqrt Q⁻¹)) := by
    clear hrecord hvol hcapNew hTube hNrecord eOriginal Nrecord
      hmarkN rotation side hEvent hlastmetric hlaststage hlasttime hcount hhor
      hprefix initialK hsrc hsrcTime hout houtTime hL hBoundary hprotected hretained
      hpδ hpR hpρ hpFixed hpC hpM hpD hpAcc parameters hOld hQ
    obtain ⟨Eappend, hOldAppend, hInitial, hEappend, hK⟩ := happend
    have hEqE : Eappend = E := eq_of_heq hEappend
    subst Eappend
    subst K
    have hlasti : i = Fin.last H.eventCount := Fin.ext hi
    subst i
    intro j
    have hηj : δOriginal j ≤ ηstar := (hsource j).1.trans hεη
    have hmj : mstar ≤ kOriginal j := hmFloor.trans (hsource j).2
    have hQj : Λq * max q0 1 ≤ (NOriginal j).scale := hQlarge.trans_eq (hscale j).symm
    have hfinalE : ∀ y, ∀ t ∈ Set.Ioo (H.time (Fin.last H.eventCount)) s,
        q0 < E.incoming.flow.scalar t y →
        |derivWithin (fun v => E.incoming.flow.scalar v y) (Set.Iic t) t| ≤
          Ctime * E.incoming.flow.scalar t y ^ 2 := by
      have hGE : E.incoming = G := hG
      rw [hGE]
      exact hfinal
    have hpinchE : Perelman.PhiAlmostNonnegative E.incoming.flow
        (Set.Ico (H.time (Fin.last H.eventCount)) s) phi := by
      have hGE : E.incoming = G := hG
      rw [hGE]
      exact hpinchFinal
    have hb := hback q0 hq0 H s Qout E hOldAppend hInitial hsa pold records hfixed hlower hdelta
      hacc hmargin hm hderiv hfinalE hpinch hpinchE hcap center precision order d w Jbig hJbig hzero
      hmark
      (δOriginal j) (kOriginal j) (NOriginal j) hηj hmj hQj
    have hsc : (((NOriginal j).monoDelta (hδOriginal j) hδ1').lowerOrder (horderN j)).scale = Q :=
      hscale j
    simpa only [hsc] using hb
  have hBrecord := nonempty_incomingBackwardNeck_record_of_selected_restrictions
    NOriginal hδOriginal hδ1' horderN rotation hmarkN side Nrecord eOriginal hNrecord hB
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ :=
    hrecord hBrecord
  exact ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmarkN, side, horderN, hδ1', Nrecord, eOriginal,
    hQ, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC, hpM, hpD,
    hpAcc,
    hprotected, hretained, hscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩, hvol, hcapNew⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

noncomputable section
open Set Function Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Neck
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
universe u

private theorem exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∃ εcoarse : ℝ, 0 < εcoarse ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ ε₀ Λq : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < ε₀ ∧ 0 < Λq ∧
    ∀ q0 : ℝ, 0 < q0 →
    ∀ Λmax coreFloor : ℝ, 1 ≤ Λmax → 0 < coreFloor → ∀ Qlower : ℝ,
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ Λq * max q0 1 ≤ Q ∧ Qlower < Q ∧
      v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ)
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q0 < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, q0 < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    ∀ {ε Λ : ℝ} (P : TerminalCorePresentation D ε Λ), ε ≤ εcoarse →
      ∀ {εc : ℝ}, 0 < εc → εc ≤ ε → εc ≤ ε₀ → P.FineCutNecks εc Q →
      Λ ≤ Λmax → coreFloor ≤ P.coreRadius →
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (E : EventData.MetricCutCapEvent D.stage Qout D.startTime D.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D.slab ∧ HEq E.terminal D.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D.stage ∧ K.time i.castSucc = D.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D.parameters.neckRadius D.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧
        parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * εc ∧ ⌊εc⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  classical
  obtain ⟨a₀, ha₀, hinitial⟩ := Surgery.Topology.exists_pos_fixedHamiltonIveyRegion_for_identified_histories P₀ g₀
  obtain ⟨Phi, hPhi, hpinch⟩ :=
    Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P₀ g₀
  obtain ⟨a, ha, htimeFloor⟩ :=
    Surgery.Topology.exists_pos_le_singular_incoming_time_of_initialIdentification P₀ g₀
  obtain ⟨fixed, c, hc, εcoarse, hεcoarse, hfactory⟩ :=
    exists_horn_cutoff_record_at_scale_of_prepared_history_of_fineCutNecks.{u}
  refine ⟨fixed, c, hc, εcoarse, hεcoarse, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εback, δold, hεback, hδold, hfactory⟩ :=
    hfactory Dtrace r tol a₀ Ctime ha₀ htol htolsmall hr hfit
  have hDbig : DifferentialGeometry.Geometry.Neck.transitionEnd < Dbig := by
    have := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    have := inv_pos.mpr htol
    linarith
  obtain ⟨εscalar, hεscalar, hscalar⟩ :=
    Surgery.Topology.exists_presented_cap_scalar_lower_bound_of_canonical_window Dbig hDbig
  refine ⟨min εback εscalar, δold, lt_min hεback hεscalar, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory Dbig (DifferentialGeometry.Geometry.Neck.transitionEnd_pos.trans hDbig) (by linarith) m accuracy haccuracy
      ηrecord hηrecord a ha Phi hPhi
  refine ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, ?_⟩
  intro q0 hq0 Λmax coreFloor hΛmax hcoreFloor Qlower
  let coreBound := 2 * Λmax * (coreFloor ^ 2)⁻¹
  let neckBound := ((δ ^ 2 * coreFloor) ^ 2)⁻¹
  let Q := max (max (Λq * max q0 1) Qlower) (max coreBound neckBound) + 1
  let v := Q ^ (-3 / 2 : ℝ)
  have hQlarge : Λq * max q0 1 < Q :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hQlower : Qlower < Q :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans_lt (lt_add_one _)
  have hQ : 0 < Q := (mul_pos hΛq (lt_max_of_lt_right one_pos)).trans hQlarge
  have hcoreBound : coreBound < Q :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  have hneckBound : neckBound < Q :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (lt_add_one _)
  refine ⟨Q, v, hQ, Real.rpow_pos_of_pos hQ _, hQlarge.le, hQlower, rfl, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal ε Λ P hε εc hεc hεcε hεc₀ hfine hΛ hcore
  have hs0 : 0 ≤ D.endTime := D.startTime_nonneg.trans D.startTime_lt_endTime.le
  have hneck : coreFloor ≤ D.parameters.neckRadius D.endTime := by
    have hdelta_lt := D.parameters.delta_lt_one D.endTime hs0
    have hneckpos := D.parameters.neckRadius_pos D.endTime hs0
    refine hcore.trans ?_
    rw [P.coreRadius_eq]
    exact mul_le_of_le_one_left hneckpos.le hdelta_lt.le
  have hcoreInv : (P.coreRadius ^ 2)⁻¹ ≤ (coreFloor ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hcoreFloor) (pow_le_pow_left₀ hcoreFloor.le hcore 2)
  have hbase : 2 * Λ * (P.coreRadius ^ 2)⁻¹ < Q := by
    apply lt_of_le_of_lt ?_ hcoreBound
    apply mul_le_mul (by linarith : 2 * Λ ≤ 2 * Λmax) hcoreInv
    · exact inv_nonneg.mpr (sq_nonneg _)
    · linarith
  have hproduct : 0 < δ ^ 2 * coreFloor := mul_pos (sq_pos_of_pos hδ) hcoreFloor
  have hproduct_le : δ ^ 2 * coreFloor ≤ δ ^ 2 * D.parameters.neckRadius D.endTime :=
    mul_le_mul_of_nonneg_left hneck (sq_nonneg δ)
  have hnominal : ((δ ^ 2 * D.parameters.neckRadius D.endTime) ^ 2)⁻¹ < Q := by
    apply lt_of_le_of_lt ?_ hneckBound
    exact inv_anti₀ (sq_pos_of_pos hproduct) (pow_le_pow_left₀ hproduct.le hproduct_le 2)
  obtain ⟨p, _, hmodel, horder, haccuracyOld, _, records, hcanonical, hδpast, _⟩ := hInv
  have hstart := hinitial H.toHistory initial
  have hs := htimeFloor H.toHistory initial (fun j => (records j).singular)
    (Fin.last H.eventCount) s G hinit hsing
  have hcap : ∀ (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (z : Topology.Manifold.ThreeBall), ((records j).static b).neck.scale / 2 ≤
        metricScalarAt ((records j).static b).witness.metric
          (((records j).static b).witness.cap z) := by
    intro j b z
    have hh := hscalar (H.toHistory.event j) (fixed := p.fixed) (m := p.modelOrder)
      (ε := p.modelAccuracy)
    rw [← hpD, ← hmodel] at hh
    exact hh (haccuracyOld.trans_le (hpε.trans (min_le_right _ _))) (by omega)
      ((records j).static b) (hcanonical j b) z
  choose center precision order datum w hdatum hmetric hmark using hcanonical
  have hzero (j : Fin H.eventCount) (b : (H.toHistory.event j).RetainedBoundaryIndex)
      (y : StaticCap.standardCapWindow p.modelRadius) (v z : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
      (w j b).windowMetric.inner y v z = ((records j).static b).neck.scale *
        (H.initialMetric j.succ).inner (((records j).static b).window y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window y v)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((records j).static b).window y z) := by
    have he : (H.toHistory.event j).outputMetric = H.initialMetric j.succ := H.event_output j
    have hh := hmetric j b y v z
    rw [he] at hh
    exact hh
  exact hmake q0 hq0 H initial htime s G L hsing stepParameters hinit hs
    p records hstart.1 hstart.2 (fun j b => ((records j).delta_le b).trans (hδpast j))
    (haccuracyOld.trans_le (hpε.trans (min_le_left _ _)))
    (by rw [hmodel, hpD]; exact hmargin) (by omega) hderiv hfinal
    (fun j => hpinch H.toHistory initial p records j.castSucc (H.time j.succ)
      (H.toHistory.event j).incoming (H.toHistory.event_initial j))
    (hpinch H.toHistory initial p records (Fin.last H.eventCount) s G hinit)
    hcap center precision order datum w (fun j b => ((records j).static b).window)
    (fun j b => ((records j).static b).window_smooth) hzero hmark P hε hεc hεcε hεc₀ hfine
    Q hbase hnominal hQlarge.le le_rfl

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

noncomputable section
open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
universe u
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

private theorem spatiallyCanonicalBefore_of_incoming_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b s t : ℝ}
    {G : P.IncomingSlab a s} {F : Q.IncomingSlab b t}
    (hP : P = Q) (ha : a = b) (hs : s = t) (hG : HEq G F) {eps C1 C2 q : ℝ}
    (hcanonical : F.SpatiallyCanonicalBefore eps C1 C2 q t) :
    G.SpatiallyCanonicalBefore eps C1 C2 q s := by
  cases hP
  cases ha
  cases hs
  cases eq_of_heq hG
  exact hcanonical

private theorem derivativeBoundBefore_of_incoming_heq
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a b s t : ℝ}
    {G : P.IncomingSlab a s} {F : Q.IncomingSlab b t}
    (hP : P = Q) (ha : a = b) (hs : s = t) (hG : HEq G F) {Ctime : ℝ≥0} {q : ℝ}
    (hbound : F.DerivativeBoundBefore Ctime q t) :
    G.DerivativeBoundBefore Ctime q s := by
  cases hP
  cases ha
  cases hs
  cases eq_of_heq hG
  exact hbound

private theorem exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical :
    ∃ eta : ℝ, 0 < eta ∧ ∀ eps : ℝ, eps ≤ eta →
      ∀ {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {H : Surgery.Topology.RetainedCoreHistory.{u}} {i : Fin H.eventCount}
        {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s),
        H.stage i.castSucc = P → H.stage i.succ = Q → H.time i.castSucc = a →
        H.time i.succ = s →
      ∀ hOld : E.old = E.transition.trace.retainedCore,
        HEq (H.coreEvent i) (E.toRetainedCoreEvent hOld) → E.transition.boundaryFrameReversing →
      ∀ (parameters : Surgery.Topology.CutoffParameters) (Record : Surgery.Topology.GeometricCutoffRecord H.toHistory i parameters)
        (C1 C2 q A Qscale : ℝ), 1 ≤ C2 → 0 < q → q < A → C2 ^ 2 * A < Qscale →
        ((parameters.protectedRadius (H.time i.succ)) ^ 2)⁻¹ = A →
        (∀ j, Record.delta j ≤ eps) → (∀ j, (Record.neck j).scale = Qscale) →
        E.incoming.SpatiallyCanonicalBefore eps C1 C2 q s →
        ∀ Ctime : ℝ≥0, E.incoming.DerivativeBoundBefore Ctime q s →
        E.poincareStandardDiscarded ∧ (H.toHistory.event i).poincareStandardDiscarded := by
  obtain ⟨eta, heta, hclass⟩ :=
    Surgery.Topology.GeometricCutoffRecord.exists_poincareStandardDiscarded_tolerance_of_spatiallyCanonical.{u}
  refine ⟨eta, heta, ?_⟩
  intro eps heps P Q H i a s E hsrc hout hstart hend hOld hEvent hBoundary
    parameters Record C1 C2 q A Qscale hC2 hq hqA hscale hA hdelta hneck hcanonical Ctime hderiv
  obtain ⟨hKincoming, _, hKstd, hKboundary⟩ :=
    incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq E
      hsrc hout hstart hend hOld hEvent
  have hcanonicalK :=
    spatiallyCanonicalBefore_of_incoming_heq hsrc hstart hend hKincoming hcanonical
  have hderivK := derivativeBoundBefore_of_incoming_heq hsrc hstart hend hKincoming hderiv
  have hstd := hclass eps heps H.toHistory i parameters Record hdelta C1 C2 q hC2 hq
    (hA.symm ▸ hqA) (fun j => by rw [hA, hneck]; exact hscale) hcanonicalK Ctime hderivK
    ((H.toHistory.event i).transition.toSmoothCutCapCompletion (hKboundary.mpr hBoundary))
  exact ⟨hKstd.mp hstd, hstd⟩

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open OneStepIncoming in
theorem exists_horn_cutoff_record_with_uniform_volume_debit_of_spatiallyCanonical_of_fineCutNecks
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∃ εP εbar : ℝ, 0 < εP ∧ 0 < εbar ∧ εbar < 1 / 11 ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ εcut : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < εcut ∧ εcut ≤ εP ∧
    ∀ C1 C2 : ℝ, 1 ≤ C2 →
    ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧
    ∀ qcan originalCoreFloor protectedFloor Kfine : ℝ,
      0 < qcan → 0 < originalCoreFloor → 0 < protectedFloor → 0 ≤ Kfine →
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ)
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        qcan < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, qcan < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    originalCoreFloor ≤ D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime →
    protectedFloor ≤ D.parameters.protectedRadius D.endTime →
    G.SpatiallyCanonicalBefore εbar C1 C2 qcan s →
    (∀ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t)
      (P : TerminalCorePresentation (D.withNeckRadius ρ hρ) εP Λ),
      Kfine * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q → P.FineCutNecks εcut Q) →
    ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
      (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
      (Antitone D.parameters.neckRadius → Antitone ρ) ∧
      (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
      (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
        Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
      D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
      let D' := D.withNeckRadius ρ hρ
      ∃ P : TerminalCorePresentation D' εP Λ,
        P.coreRadius = D.parameters.delta D.endTime * ρ D.endTime ∧
        qcan < (P.coreRadius ^ 2)⁻¹ ∧
        (P.coreRadius ^ 2)⁻¹ ≤
          max (max ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)^2)⁻¹
            ((D.parameters.protectedRadius D.endTime)^2)⁻¹) (4 * (max (C * qcan) 0 + 1) / C) ∧
        (∀ x : D.slab.terminalRegularOpen,
          metricScalarAt D.terminal.metric x ≤ ((D.parameters.protectedRadius D.endTime)^2)⁻¹ →
            ∃ c ∈ P.component, x ∈ interior (P.core c)) ∧
        (∀ c e, ∃ (p : D.slab.terminalRegularOpen)
          (N : SpatialNeck D.terminal.metric (1 / 156000) p) (level : ℝ),
          |level| ≤ 3 ∧ metricScalarAt D.terminal.metric p ≤ 2 * Λ * (P.coreRadius ^ 2)⁻¹ ∧
          ∀ y, P.horn c e (y, 0) = N.map (y, level)) ∧
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
        (E : EventData.MetricCutCapEvent D'.stage Qout D'.startTime D'.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D'.slab ∧ HEq E.terminal D'.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D'.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D'.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D'.stage ∧ K.time i.castSucc = D'.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D'.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D'.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D'.parameters.neckRadius D'.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧
        parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * εcut ∧ ⌊εcut⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow) ∧
          E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded ∧
          (p₀.fixed = fixed → p₀.recenterConstant = recenterConstant →
            p₀.modelOrder = m → p₀.modelAccuracy = accuracy → ηrecord ≤ δold →
            D.parameters.neckRadius D.endTime ≤ ρold →
              K.hasCanonicalCutoffRecords p₀ δold ρold)) ∧
        (∃ Kvol : Set D'.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure Background.ThreeModel D'.slab.terminalRegularOpen D'.terminal.metric
            Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, εcoarse, hεcoarse, hfactory⟩ :=
    exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks P₀ g₀
  obtain ⟨eta, heta, htopology⟩ :=
    exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical.{u}
  have hεP : 0 < min εcoarse eta := lt_min hεcoarse heta
  obtain ⟨εbar, hεbar, hεbarSmall, hεbarP, hgeometry⟩ :=
    exists_neckRadius_terminalCorePresentation_with_radius_lower_bound_of_spatiallyCanonical.{u}
      hεP
  have hεbarTop : εbar ≤ eta := by
    have hbarP : εbar ≤ min εcoarse eta :=
      (le_mul_of_one_le_left hεbar.le (by norm_num : (1 : ℝ) ≤ 104000)).trans hεbarP
    exact hbarP.trans (min_le_right _ _)
  refine ⟨fixed, c, hc, min εcoarse eta, εbar, hεP, hεbar, hεbarSmall, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy (min ηrecord εbar) (lt_min hηrecord hεbar)
  have hδrecord : δ ≤ ηrecord := hδη.trans (min_le_left _ _)
  have hδbar : δ ≤ εbar := hδη.trans (min_le_right _ _)
  have hεcut : 0 < min (min εcoarse eta) ε₀ := lt_min hεP hε₀
  refine ⟨δ, min (min εcoarse eta) ε₀, hδ, hδ1, hδrecord, hεcut, min_le_left _ _, ?_⟩
  intro C1 C2 hC2
  obtain ⟨C, Λ, hC, hΛ, hgeometry⟩ := hgeometry C1 C2 hC2
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro qcan originalCoreFloor protectedFloor Kfine hqcan hcoreFloor hprotectedFloor hKfine
  obtain ⟨radiusFloor, hradiusFloor, hgeometry⟩ :=
    hgeometry (C * qcan) originalCoreFloor protectedFloor
      (mul_pos (zero_lt_one.trans_le hC) hqcan) hcoreFloor hprotectedFloor
  obtain ⟨Q, v, hQ, hv, -, hQlower, hvQ, hmake⟩ :=
    hmake qcan hqcan Λ radiusFloor hΛ hradiusFloor
      (max (C2 ^ 2 * (radiusFloor ^ 2)⁻¹) (Kfine * max (Λ * (radiusFloor ^ 2)⁻¹) (max qcan 1)))
  refine ⟨Q, v, hQ, hv, hvQ, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal hcore hprotected hcanonical hfine
  have hgeo : D.slab.SpatiallyCanonicalBefore εbar C1 C2 (C * qcan) D.endTime := by
    intro y t ht hy
    exact hcanonical y t ht ((le_mul_of_one_le_left hqcan.le hC).trans_lt hy)
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hfloor, _, hscale, hupper, hlow, hbase⟩ := hgeometry D hcore hprotected hgeo
  have hqcore : qcan < (P.coreRadius ^ 2)⁻¹ :=
    (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le hC)).mp hscale
  have hinvle : (P.coreRadius ^ 2)⁻¹ ≤ (radiusFloor ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hradiusFloor)
      ((sq_le_sq₀ hradiusFloor.le P.coreRadius_pos.le).mpr hfloor)
  have hQtop : C2 ^ 2 * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_left hinvle (sq_nonneg C2)).trans_lt
      ((le_max_left _ _).trans_lt hQlower)
  have hfineP : Kfine * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q := by
    have hmax : max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤
        max (Λ * (radiusFloor ^ 2)⁻¹) (max qcan 1) :=
      max_le_max (mul_le_mul_of_nonneg_left hinvle (zero_le_one.trans hΛ)) le_rfl
    exact (mul_le_mul_of_nonneg_left hmax hKfine).trans
      ((le_max_right _ _).trans_lt hQlower).le
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hqcore, hupper, hlow, hbase, ?_⟩
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal, hcutoff⟩ :=
    hmake p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing
      (stepParameters.withNeckRadius ρ hρ) hinit hderiv hfinal P (min_le_left _ _) hεcut
      (min_le_left _ _) (min_le_right _ _) (hfine ρ hρ P hfineP) le_rfl hfloor
  have hQpos := hcutoff.1
  have hG := hcutoff.2.1
  have hL := hcutoff.2.2.1
  have hBoundary := hcutoff.2.2.2.1
  have hprefix := hcutoff.2.2.2.2.1
  have hhor := hcutoff.2.2.2.2.2.1
  have hcount := hcutoff.2.2.2.2.2.2.1
  have hlasttime := hcutoff.2.2.2.2.2.2.2.1
  have hlaststage := hcutoff.2.2.2.2.2.2.2.2.1
  have hlastmetric := hcutoff.2.2.2.2.2.2.2.2.2.1
  have hi := hcutoff.2.2.2.2.2.2.2.2.2.2.1
  have hsrc := hcutoff.2.2.2.2.2.2.2.2.2.2.2.1
  have hsrcTime := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hout := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have houtTime := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEvent := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have happend := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpδ := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpR := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpρ := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpFixed := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpC := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpM := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpDnew := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpAcc := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hprotectedNew := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hretained := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNscale := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsource := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNrecord := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hTube := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrecord := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hvol := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcap := hcutoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  clear hcutoff
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ :=
    hrecord
  have hcanE : E.incoming.SpatiallyCanonicalBefore εbar C1 C2 qcan D.endTime := by
    rw [hG]
    exact hcanonical
  have hderivE : E.incoming.DerivativeBoundBefore Ctime qcan D.endTime := by
    rw [hG]
    exact hfinal
  obtain ⟨hstdE, hstdK⟩ := htopology εbar hεbarTop (H := K) (i := i) E
    hsrc hout hsrcTime houtTime hOld hEvent hBoundary parameters Record C1 C2 qcan
    (P.coreRadius ^ 2)⁻¹ Q hC2 hqcan hqcore hQtop
    (by rw [hpR]) (by intro j; rw [hRecordDelta]; exact hδbar) hRecordScale hcanE Ctime hderivE
  refine ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows,
      hstdE, hstdK, ?_⟩, hvol, hcap⟩
  intro hfixed hrecenter hmodelOrder hmodelAccuracy hηold hρold
  obtain ⟨Eappend, hOldAppend, hInitial, _, hK⟩ := happend
  apply Surgery.Topology.RetainedCoreHistory.hasCanonicalCutoffRecords_of_appendEvent_eq H K Eappend hOldAppend
    hInitial hK i hi hInv Record (hpFixed.trans hfixed.symm) (hpDnew.trans hpD.symm)
    (hpM.trans hmodelOrder.symm) (hpAcc.trans hmodelAccuracy.symm)
    (hpC.trans hrecenter.symm) hRecordWindows
  · rw [hpδ]
    exact hδrecord.trans hηold
  · rw [hpρ]
    exact (hρle D.endTime (D.startTime_nonneg.trans D.startTime_lt_endTime.le)).trans hρold

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

open DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory (hasCanonicalCutoffRecords_of_appendEvent_eq)

open DifferentialGeometry.RicciFlow.Surgery.Contract (exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical)

set_option autoImplicit false

noncomputable section

open Set Function TopologicalSpace Manifold
open DifferentialGeometry.Geometry.Neck DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.ThreeManifold.Surgery
open DifferentialGeometry.Topology.Manifold DifferentialGeometry.Manifold
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open OneStepIncoming in
private theorem exists_horn_cutoff_record_of_fineCutNecks_of_le
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (η : ℝ) (hη : 0 < η) :
    ∃ (fixed : StaticCap.StaticCapScaffold) (recenterConstant : ℝ), 4 ≤ recenterConstant ∧
    ∃ εP εbar : ℝ, 0 < εP ∧ εP ≤ η ∧ 0 < εbar ∧ εbar < 1 / 11 ∧
    ∀ (Dtrace Dbig r tol : ℝ) (Ctime : ℝ≥0), Dtrace + 1 ≤ Dbig → 0 < tol → tol ≤ 1 / 1000 →
      DifferentialGeometry.Geometry.Neck.transitionEnd + tol⁻¹ + 1 < r → 64 * (r + tol⁻¹) < Dtrace →
    ∃ εold δold : ℝ, 0 < εold ∧ 0 < δold ∧
    ∀ m : ℕ, ∀ accuracy : ℝ, 0 < accuracy → ∀ ηrecord : ℝ, 0 < ηrecord →
    ∃ δ εcut : ℝ, 0 < δ ∧ δ < 1 ∧ δ ≤ ηrecord ∧ 0 < εcut ∧ εcut ≤ εP ∧
    ∀ C1 C2 : ℝ, 1 ≤ C2 →
    ∃ C Λ : ℝ, 1 ≤ C ∧ 1 ≤ Λ ∧
    ∀ qcan originalCoreFloor protectedFloor Kfine : ℝ,
      0 < qcan → 0 < originalCoreFloor → 0 < protectedFloor → 0 ≤ Kfine →
    ∃ Q v : ℝ, 0 < Q ∧ 0 < v ∧ v = Q ^ (-3 / 2 : ℝ) ∧
    ∀ (p₀ : Surgery.Topology.CutoffParameters), p₀.modelRadius = Dbig →
      ⌈tol⁻¹⌉₊ + 2 ≤ p₀.modelOrder → p₀.modelAccuracy ≤ εold →
    ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}) (initial : Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory),
      H.time (Fin.last H.eventCount) = H.horizon →
    ∀ ρold : ℝ, H.hasCanonicalCutoffRecords p₀ δold ρold →
    ∀ (s : ℝ)
      (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
      (L : G.TerminalLimitMetric) (hsing : G.SingularEndpoint)
      (stepParameters : Surgery.Topology.CutoffParameters),
    G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount) →
    let D : OneStepIncoming := {
      stage := H.stage (Fin.last H.eventCount)
      startTime := H.time (Fin.last H.eventCount)
      endTime := s
      startTime_nonneg := H.toHistory.time_nonneg (Fin.last H.eventCount)
      startTime_lt_endTime := G.lt
      slab := G
      terminal := L
      singular := hsing
      parameters := stepParameters }
    (∀ j : Fin H.eventCount, ∀ y : (H.stage j.castSucc).Carrier,
      ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        qcan < (H.toHistory.event j).incoming.flow.scalar t y →
        |derivWithin (fun v => (H.toHistory.event j).incoming.flow.scalar v y) (Iic t) t| ≤
          Ctime * (H.toHistory.event j).incoming.flow.scalar t y ^ 2) →
    (∀ y, ∀ t ∈ Ioo (H.time (Fin.last H.eventCount)) s, qcan < G.flow.scalar t y →
      |derivWithin (fun v => G.flow.scalar v y) (Iic t) t| ≤ Ctime * G.flow.scalar t y ^ 2) →
    originalCoreFloor ≤ D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime →
    protectedFloor ≤ D.parameters.protectedRadius D.endTime →
    G.SpatiallyCanonicalBefore εbar C1 C2 qcan s →
    (∀ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t)
      (P : TerminalCorePresentation (D.withNeckRadius ρ hρ) εP Λ),
      Kfine * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q → P.FineCutNecks εcut Q) →
    ∃ (ρ : ℝ → ℝ) (hρ : ∀ t, 0 ≤ t → 0 < ρ t),
      (∀ t, 0 ≤ t → ρ t ≤ D.parameters.neckRadius t) ∧
      (Antitone D.parameters.neckRadius → Antitone ρ) ∧
      (AntitoneOn D.parameters.neckRadius (Ici 0) → AntitoneOn ρ (Ici 0)) ∧
      (Surgery.Topology.HasRecenterConstants.{u} D.parameters →
        Surgery.Topology.HasRecenterConstants.{u} (D.withNeckRadius ρ hρ).parameters) ∧
      D.parameters.delta D.endTime * ρ D.endTime ≤ D.parameters.protectedRadius D.endTime ∧
      let D' := D.withNeckRadius ρ hρ
      ∃ P : TerminalCorePresentation D' εP Λ,
        P.coreRadius = D.parameters.delta D.endTime * ρ D.endTime ∧
        qcan < (P.coreRadius ^ 2)⁻¹ ∧
        (P.coreRadius ^ 2)⁻¹ ≤
          max (max ((D.parameters.delta D.endTime * D.parameters.neckRadius D.endTime)^2)⁻¹
            ((D.parameters.protectedRadius D.endTime)^2)⁻¹) (4 * (max (C * qcan) 0 + 1) / C) ∧
        (∀ x : D.slab.terminalRegularOpen,
          metricScalarAt D.terminal.metric x ≤ ((D.parameters.protectedRadius D.endTime)^2)⁻¹ →
            ∃ c ∈ P.component, x ∈ interior (P.core c)) ∧
        (∀ c e, ∃ (p : D.slab.terminalRegularOpen)
          (N : SpatialNeck D.terminal.metric (1 / 156000) p) (level : ℝ),
          |level| ≤ 3 ∧ metricScalarAt D.terminal.metric p ≤ 2 * Λ * (P.coreRadius ^ 2)⁻¹ ∧
          ∀ y, P.horn c e (y, 0) = N.map (y, level)) ∧
      ∃ (Qout : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u})
        (E : EventData.MetricCutCapEvent D'.stage Qout D'.startTime D'.endTime)
        (hOld : E.old = E.transition.trace.retainedCore)
        (K : Surgery.Topology.RetainedCoreHistory.{u}) (initialK : Surgery.Topology.InitialIdentification P₀ g₀ K.toHistory)
        (i : Fin K.eventCount) (parameters : Surgery.Topology.CutoffParameters)
        (n : ℕ) (δOriginal : Fin n → ℝ) (kOriginal : Fin n → ℕ)
        (NOriginal : ∀ j, StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric
          (δOriginal j) (kOriginal j))
        (hδOriginal : ∀ j, δOriginal j ≤ δ)
        (rotation : Fin n → DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ≃ₗᵢ[ℝ] DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)
        (hmark : ∀ j, DifferentialGeometry.Topology.Manifold.SphereOrthogonalAction.sphereDiffeo (n := 2) (rotation j)
          spherePoint = (NOriginal j).sphereMark)
        (side : Fin n → Bool)
        (horder : ∀ j, max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4) ≤ kOriginal j)
        (hδ1 : δ < 1)
        (Nrecord : (K.toHistory.event i).transition.trace.tubes.Index →
          StaticCap.NormalizedNeck (K.toHistory.event i).terminal.metric δ
            (max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)))
        (eOriginal : Fin n ≃ (K.toHistory.event i).transition.trace.tubes.Index),
        0 < Q ∧ E.incoming = D'.slab ∧ HEq E.terminal D'.terminal ∧
        E.transition.boundaryFrameReversing ∧
        initial.IsPrefixOf initialK ∧ K.horizon = D'.endTime ∧ K.eventCount = H.eventCount + 1 ∧
        K.time (Fin.last K.eventCount) = D'.endTime ∧ K.stage (Fin.last K.eventCount) = Qout ∧
        HEq (K.initialMetric (Fin.last K.eventCount)) E.outputMetric ∧
        i.val = H.eventCount ∧ K.stage i.castSucc = D'.stage ∧ K.time i.castSucc = D'.startTime ∧
        K.stage i.succ = Qout ∧ K.time i.succ = D'.endTime ∧
        HEq (K.coreEvent i) (E.toRetainedCoreEvent hOld) ∧
        (∃ (Eappend : EventData.MetricCutCapEvent (H.stage (Fin.last H.eventCount)) Qout
            (H.time (Fin.last H.eventCount)) D'.endTime)
          (hOldAppend : Eappend.old = Eappend.transition.trace.retainedCore)
          (hInitial : Eappend.incoming.flow.metric (H.time (Fin.last H.eventCount)) =
            H.initialMetric (Fin.last H.eventCount)),
          HEq Eappend E ∧ K = H.appendEvent Eappend.incoming.lt
            (Eappend.toRetainedCoreEvent hOldAppend) hInitial) ∧
        parameters.delta = (fun _ => δ) ∧ parameters.protectedRadius = (fun _ => P.coreRadius) ∧
        parameters.neckRadius = (fun _ => D'.parameters.neckRadius D'.endTime) ∧
        parameters.fixed = fixed ∧ parameters.recenterConstant = recenterConstant ∧
        parameters.modelOrder = m ∧ parameters.modelRadius = Dbig ∧
        parameters.modelAccuracy = accuracy ∧
        (∀ x : E.incoming.terminalRegularOpen,
          metricScalarAt E.terminal.metric x ≤ ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹ →
          x.val ∈ interior (Subtype.val '' E.old)) ∧
        (∀ c : ConnectedComponents E.transition.trace.tubes.core,
          (∃ x : E.transition.trace.tubes.core,
            ConnectedComponents.mk x = c ∧ x ∈ E.transition.trace.retainedCore) →
          ∃ x : E.incoming.terminalRegularOpen,
            ∃ hx : x.val ∈ E.transition.trace.tubes.core,
              ConnectedComponents.mk ⟨x.val, hx⟩ = c ∧ metricScalarAt E.terminal.metric x ≤
                ((parameters.protectedRadius D'.endTime) ^ 2)⁻¹) ∧
        (∀ j, (NOriginal j).scale = Q) ∧
        (∀ j, δOriginal j ≤ 2 * εcut ∧ ⌊εcut⁻¹⌋₊ + 1 ≤ kOriginal j) ∧
        (∀ j, Nrecord (eOriginal j) =
          (((NOriginal j).monoDelta (hδOriginal j) hδ1).rotatedDatum
            (rotation j) (hmark j) (side j)).oriented.toNormalizedNeck.lowerOrder (horder j)) ∧
        (∀ j (z : DifferentialGeometry.Topology.ThreeManifold.TubeDomain) (hz : (z.1, z.2.val) ∈ StaticCap.neckBuffer δ),
          (K.toHistory.event i).transition.trace.tubes.tube j z =
            ((Nrecord j).chart ⟨(z.1, z.2.val), hz⟩).val) ∧
        (∃ Record : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
          Record.delta = (fun _ => δ) ∧
          Record.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
          HEq Record.neck Nrecord ∧ (∀ j, (Record.neck j).scale = Q) ∧
          (∀ b, (Record.static b).hasCanonicalWindow) ∧
          E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded ∧
          (p₀.fixed = fixed → p₀.recenterConstant = recenterConstant →
            p₀.modelOrder = m → p₀.modelAccuracy = accuracy → ηrecord ≤ δold →
            D.parameters.neckRadius D.endTime ≤ ρold →
              K.hasCanonicalCutoffRecords p₀ δold ρold)) ∧
        (∃ Kvol : Set D'.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure Background.ThreeModel D'.slab.terminalRegularOpen D'.terminal.metric
            Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, εcoarse, hεcoarse, hfactory⟩ :=
    exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks P₀ g₀
  obtain ⟨eta, heta, htopology⟩ :=
    exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical.{u}
  have hεP : 0 < min (min εcoarse eta) η := lt_min (lt_min hεcoarse heta) hη
  obtain ⟨εbar, hεbar, hεbarSmall, hεbarP, hgeometry⟩ :=
    exists_neckRadius_terminalCorePresentation_with_radius_lower_bound_of_spatiallyCanonical.{u}
      hεP
  have hεbarTop : εbar ≤ eta := by
    have hPeta : min (min εcoarse eta) η ≤ eta :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith only [hεbarP, hPeta, hεbar]
  refine ⟨fixed, c, hc, min (min εcoarse eta) η, εbar, hεP, min_le_right _ _, hεbar,
    hεbarSmall, ?_⟩
  intro Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  obtain ⟨εold, δold, hεold, hδold, hfactory⟩ :=
    hfactory Dtrace Dbig r tol Ctime hmargin htol htolsmall hr hfit
  refine ⟨εold, δold, hεold, hδold, ?_⟩
  intro m accuracy haccuracy ηrecord hηrecord
  obtain ⟨δ, ε₀, Λq, hδ, hδ1, hδη, hε₀, hΛq, hmake⟩ :=
    hfactory m accuracy haccuracy (min ηrecord εbar) (lt_min hηrecord hεbar)
  have hδrecord : δ ≤ ηrecord := hδη.trans (min_le_left _ _)
  have hδbar : δ ≤ εbar := hδη.trans (min_le_right _ _)
  have hεcut : 0 < min (min (min εcoarse eta) η) ε₀ := lt_min hεP hε₀
  refine ⟨δ, min (min (min εcoarse eta) η) ε₀, hδ, hδ1, hδrecord, hεcut, min_le_left _ _, ?_⟩
  intro C1 C2 hC2
  obtain ⟨C, Λ, hC, hΛ, hgeometry⟩ := hgeometry C1 C2 hC2
  refine ⟨C, Λ, hC, hΛ, ?_⟩
  intro qcan originalCoreFloor protectedFloor Kfine hqcan hcoreFloor hprotectedFloor hKfine
  obtain ⟨radiusFloor, hradiusFloor, hgeometry⟩ :=
    hgeometry (C * qcan) originalCoreFloor protectedFloor
      (mul_pos (zero_lt_one.trans_le hC) hqcan) hcoreFloor hprotectedFloor
  obtain ⟨Q, v, hQ, hv, -, hQlower, hvQ, hmake⟩ :=
    hmake qcan hqcan Λ radiusFloor hΛ hradiusFloor
      (max (C2 ^ 2 * (radiusFloor ^ 2)⁻¹) (Kfine * max (Λ * (radiusFloor ^ 2)⁻¹) (max qcan 1)))
  refine ⟨Q, v, hQ, hv, hvQ, ?_⟩
  intro p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing stepParameters hinit D
    hderiv hfinal hcore hprotected hcanonical hfine
  have hgeo : D.slab.SpatiallyCanonicalBefore εbar C1 C2 (C * qcan) D.endTime := by
    intro y t ht hy
    exact hcanonical y t ht ((le_mul_of_one_le_left hqcan.le hC).trans_lt hy)
  obtain ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hfloor, _, hscale, hupper, hlow, hbase⟩ := hgeometry D hcore hprotected hgeo
  have hqcore : qcan < (P.coreRadius ^ 2)⁻¹ :=
    (mul_lt_mul_iff_right₀ (zero_lt_one.trans_le hC)).mp hscale
  have hinvle : (P.coreRadius ^ 2)⁻¹ ≤ (radiusFloor ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hradiusFloor)
      ((sq_le_sq₀ hradiusFloor.le P.coreRadius_pos.le).mpr hfloor)
  have hQtop : C2 ^ 2 * (P.coreRadius ^ 2)⁻¹ < Q :=
    (mul_le_mul_of_nonneg_left hinvle (sq_nonneg C2)).trans_lt
      ((le_max_left _ _).trans_lt hQlower)
  have hfineP : Kfine * max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q := by
    have hmax : max (Λ * (P.coreRadius ^ 2)⁻¹) (max qcan 1) ≤
        max (Λ * (radiusFloor ^ 2)⁻¹) (max qcan 1) :=
      max_le_max (mul_le_mul_of_nonneg_left hinvle (zero_le_one.trans hΛ)) le_rfl
    exact (mul_le_mul_of_nonneg_left hmax hKfine).trans
      ((le_max_right _ _).trans_lt hQlower).le
  refine ⟨ρ, hρ, hρle, hmono, hmonoOn, hrecenter, hprotect, P, hradius,
    hqcore, hupper, hlow, hbase, ?_⟩
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    hrecord, hvol, hcap⟩ :=
    hmake p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing
      (stepParameters.withNeckRadius ρ hρ) hinit hderiv hfinal P
      ((min_le_left _ _).trans (min_le_left _ _)) hεcut
      (min_le_left _ _) (min_le_right _ _) (hfine ρ hρ P hfineP) le_rfl hfloor
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows⟩ :=
    hrecord
  have hcanE : E.incoming.SpatiallyCanonicalBefore εbar C1 C2 qcan D.endTime := by
    rw [hG]
    exact hcanonical
  have hderivE : E.incoming.DerivativeBoundBefore Ctime qcan D.endTime := by
    rw [hG]
    exact hfinal
  obtain ⟨hstdE, hstdK⟩ := htopology εbar hεbarTop E
    hsrc hout hsrcTime houtTime hOld hEvent hBoundary parameters Record C1 C2 qcan
    (P.coreRadius ^ 2)⁻¹ Q hC2 hqcan hqcore hQtop
    (by rw [hpR]) (by intro j; rw [hRecordDelta]; exact hδbar) hRecordScale hcanE Ctime hderivE
  refine ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    hQpos, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC,
    hpM, hpDnew, hpAcc, hprotectedNew, hretained, hNscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows,
      hstdE, hstdK, ?_⟩, hvol, hcap⟩
  intro hfixed hrecenter hmodelOrder hmodelAccuracy hηold hρold
  obtain ⟨Eappend, hOldAppend, hInitial, _, hK⟩ := happend
  apply Surgery.Topology.RetainedCoreHistory.hasCanonicalCutoffRecords_of_appendEvent_eq H K Eappend hOldAppend
    hInitial hK i hi hInv Record (hpFixed.trans hfixed.symm) (hpDnew.trans hpD.symm)
    (hpM.trans hmodelOrder.symm) (hpAcc.trans hmodelAccuracy.symm)
    (hpC.trans hrecenter.symm) hRecordWindows
  · rw [hpδ]
    exact hδrecord.trans hηold
  · rw [hpρ]
    exact (hρle D.endTime (D.startTime_nonneg.trans D.startTime_lt_endTime.le)).trans hρold

private theorem fineCutNecks_of_le {D : OneStepIncoming.{u}} {ε Λ : ℝ}
    {P : TerminalCorePresentation D ε Λ} {εc εc' Qc : ℝ} (hεc : 0 < εc) (hle : εc ≤ εc')
    (hP : P.FineCutNecks εc Qc) : P.FineCutNecks εc' Qc := by
  intro c e x hx hQ
  obtain ⟨δ, k, N, hN, hδ, hk⟩ := hP c e x hx hQ
  exact ⟨δ, k, N, hN, hδ.trans hle,
    (Nat.add_le_add_right (Nat.floor_le_floor (inv_anti₀ hεc hle)) 1).trans hk⟩

private theorem hasCanonicalCutoffRecords_of_le
    {H : Surgery.Topology.RetainedCoreHistory.{u}} {p₀ : Surgery.Topology.CutoffParameters} {δ δ' ρ ρ' : ℝ} (hδ : δ ≤ δ')
    (hρ : ρ ≤ ρ') (hH : H.hasCanonicalCutoffRecords p₀ δ ρ) :
    H.hasCanonicalCutoffRecords p₀ δ' ρ' := by
  obtain ⟨p, h1, h2, h3, h4, h5, records, hw, hd, hn⟩ := hH
  exact ⟨p, h1, h2, h3, h4, h5, records, hw, fun i => (hd i).trans hδ, fun i => (hn i).trans hρ⟩

private theorem exists_compact_volume_debit_of_incoming_eq {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {a s : ℝ} (E : EventData.MetricCutCapEvent P Q a s) (G : P.IncomingSlab a s)
    (L : G.TerminalLimitMetric) (hG : E.incoming = G) (hL : HEq E.terminal L) (X : ℝ≥0∞)
    (h : ∃ F : Set G.terminalRegularOpen, IsCompact F ∧
      X ≤ riemannianVolumeMeasure Background.ThreeModel G.terminalRegularOpen L.metric F) :
    ∃ F : Set E.incoming.terminalRegularOpen, IsCompact F ∧
      X ≤ riemannianVolumeMeasure Background.ThreeModel E.incoming.terminalRegularOpen
        E.terminal.metric F := by
  subst hG
  cases eq_of_heq hL
  exact h

theorem uniformDebitSurgeryStepStrong_of_long_slabs
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric)
    (hlong : ∀ B θ : ℝ, 0 < B → 0 < θ → ∃ Qθ : ℝ,
      ∀ H : Surgery.Topology.RetainedCoreHistory.{u}, Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory → H.horizon < B →
      ∀ (s : ℝ)
        (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s),
        s ≤ B → G.flow.metric (H.time (Fin.last H.eventCount)) =
          H.initialMetric (Fin.last H.eventCount) → G.SingularEndpoint →
        ∀ Qc : ℝ, Qθ ≤ Qc → 2 * θ ≤ Qc * (s - H.time (Fin.last H.eventCount))) :
    CanonicalNeighborhood.UniformDebitSurgeryStepStrong P₀ g₀ := by
  obtain ⟨eta, εcone, heta, hεcone, hB12⟩ :=
    TerminalCorePresentation.exists_fineCutNecks_of_long_terminal_slab.{u}
  obtain ⟨fixed, c, hc, εP, εF, hεP, hεPη, hεF, hεF11, hF⟩ :=
    exists_horn_cutoff_record_of_fineCutNecks_of_le P₀ g₀ eta heta
  obtain ⟨Φ, hΦ, hpinch⟩ :=
    Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs P₀ g₀
  intro B εbar hB hεbar
  refine ⟨c, by linarith only [hc], ?_⟩
  intro Ctime
  have hε : 0 < min εbar (min εF εcone) := lt_min hεbar (lt_min hεF hεcone)
  have hεεF : min εbar (min εF εcone) ≤ εF := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨min εbar (min εF εcone), hε, hεεF.trans_lt hεF11, min_le_left _ _, ?_⟩
  intro C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap Cgrad κ a₀ _ _ _ hC2s hqcan _
    hδmax hρmax hεcap hDcap hκ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd + (1 / 1000 : ℝ)⁻¹ + 1 < r :=
    ⟨_, lt_add_one _⟩
  obtain ⟨Dtrace, hDtrace⟩ : ∃ Dtrace : ℝ, 64 * (r + (1 / 1000 : ℝ)⁻¹) < Dtrace :=
    ⟨_, lt_add_one _⟩
  obtain ⟨εold, δold, hεold, hδold, hF⟩ := hF Dtrace (max Dcap (Dtrace + 1)) r (1 / 1000)
    Ctime (le_max_right _ _) (by norm_num) le_rfl hr hDtrace
  obtain ⟨δ, εcut, _hδpos, _hδlt1, hδη, hεcut, _hεle, hF⟩ :=
    hF (max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)) (min εold εcap) (lt_min hεold hεcap)
      (min δold δmax) (lt_min hδold hδmax)
  have hεc : 0 < min εcut (1 / 4) := lt_min hεcut (by norm_num)
  obtain ⟨K, θ, hK, hθ, hfineK⟩ := hB12 hκ hε C1s C2s Ctime Cgrad hΦ (min εbar (min εF εcone))
    ((min_le_right _ _).trans (min_le_right _ _)) hεc
    ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨Qθ, hQθ⟩ := hlong B θ hB hθ
  obtain ⟨C, Λ, _hC1, _hΛ1, hF⟩ := hF C1s C2s hC2s
  have hρb : 0 < min ρmax 1 := lt_min hρmax one_pos
  have hKfine : 0 ≤ max K Qθ := le_max_of_le_left (zero_le_one.trans hK)
  obtain ⟨Q, v, _hQpos, hv, _hvQ, hF⟩ := hF qcan (1 / 2 * min ρmax 1) 1 (max K Qθ) hqcan
    (by positivity) one_pos hKfine
  obtain ⟨p₀, hpf, hpD, hpm, hpa, hpc, hpδ, hpρ, hpp⟩ : ∃ p₀ : Surgery.Topology.CutoffParameters,
      p₀.fixed = fixed ∧ p₀.modelRadius = max Dcap (Dtrace + 1) ∧
      p₀.modelOrder = max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2) ∧
      p₀.modelAccuracy = min εold εcap ∧ p₀.recenterConstant = c ∧
      p₀.delta = (fun _ => 1 / 2) ∧ p₀.neckRadius = (fun _ => min ρmax 1) ∧
      p₀.protectedRadius = (fun _ => 1) :=
    ⟨{ delta := fun _ => 1 / 2
       neckRadius := fun _ => min ρmax 1
       protectedRadius := fun _ => 1
       delta_pos := fun _ _ => by norm_num
       delta_lt_one := fun _ _ => by norm_num
       neckRadius_pos := fun _ _ => hρb
       protectedRadius_pos := fun _ _ => one_pos
       fixed := fixed
       modelRadius := max Dcap (Dtrace + 1)
       modelRadius_pos := lt_max_of_lt_left hDcap
       modelOrder := max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)
       modelAccuracy := min εold εcap
       modelAccuracy_pos := lt_min hεold hεcap
       recenterConstant := c
       recenterConstant_ge_four := hc }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨p₀, min δold δmax, min ρmax 1, v, hpa ▸ min_le_right _ _, hpD ▸ le_max_left _ _,
    hpm ▸ le_max_left _ _, lt_min hδold hδmax, min_le_right _ _, hρb, min_le_left _ _,
    hpc.le, hv, ?_⟩
  intro H initial hend hhor hclass hderH _ _ _ _ _ s G hs hG hsing hderG hgradG _ hspatG hncG
  obtain ⟨L⟩ := G.nonempty_terminalLimitMetric
  have hclassF : H.hasCanonicalCutoffRecords p₀ δold (min ρmax 1) :=
    hasCanonicalCutoffRecords_of_le (min_le_left _ _) le_rfl hclass
  have hspatF : G.SpatiallyCanonicalBefore εF C1s C2s qcan s :=
    G.spatiallyCanonicalBefore_mono_eps hεεF hεF11 hspatG
  have hpin : Perelman.PhiAlmostNonnegative G.flow
      (Ico (H.time (Fin.last H.eventCount)) s) Φ ∧ H.EventSlabsPinched Φ := by
    obtain ⟨p', -, -, -, -, -, records, -⟩ := hclass
    exact ⟨hpinch H.toHistory initial p' records (Fin.last H.eventCount) s G hG,
      fun j => hpinch H.toHistory initial p' records j.castSucc (H.time j.succ) _
        (H.event_initial j)⟩
  have hderEv : H.EventSlabsDerivative Ctime qcan (Fin.last H.eventCount) :=
    fun j _ y t ht hy => hderH j y t ht hy
  have hs0 : 0 ≤ s := (H.toHistory.time_nonneg _).trans G.lt.le
  obtain ⟨ρ, hρ, hρle, -, -, -, -, P, -, -, -, -, -, hPdata⟩ :=
    hF p₀ hpD (by rw [hpm]; exact le_max_right _ _) (by rw [hpa]; exact min_le_left _ _) H
      initial hend (min ρmax 1) hclassF s G L hsing p₀ hG hderH hderG
      (by change _ ≤ p₀.delta s * p₀.neckRadius s; rw [hpδ, hpρ])
      (by change _ ≤ p₀.protectedRadius s; rw [hpp]) hspatF
      (fun ρ' hρ' P' hKQ => by
        have hM : 1 ≤ max (Λ * (P'.coreRadius ^ 2)⁻¹) (max qcan 1) :=
          (le_max_right _ _).trans (le_max_right _ _)
        have hKQ' : K * max (Λ * (P'.coreRadius ^ 2)⁻¹) (max qcan 1) ≤ Q :=
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hM)).trans hKQ
        have hQθQ : Qθ ≤ Q :=
          (le_max_right K Qθ).trans ((le_mul_of_one_le_right hKfine hM).trans hKQ)
        exact fineCutNecks_of_le hεc (min_le_left _ _)
          (hfineK H hend G L hsing (p₀.withNeckRadius ρ' hρ') hG qcan hderEv
            (fun y t ht hy => hderG y t ht hy) hgradG hpin.2 hpin.1 hspatG hncG P' hεPη Q hKQ'
            (hQθ H initial hhor s G hs hG hsing Q hQθQ)))
  cases hPdata
  rename_i Qout h1
  cases h1
  rename_i E h2
  cases h2
  rename_i hOld h3
  cases h3
  rename_i K' h4
  cases h4
  rename_i initialK h5
  cases h5
  rename_i i h6
  cases h6
  rename_i parameters h7
  cases h7
  rename_i n h8
  cases h8
  rename_i δO h9
  cases h9
  rename_i kO h10
  cases h10
  rename_i NO h11
  cases h11
  rename_i hδO h12
  cases h12
  rename_i rot h13
  cases h13
  rename_i hmark h14
  cases h14
  rename_i side h15
  cases h15
  rename_i hord h16
  cases h16
  rename_i hδ1 h17
  cases h17
  rename_i Nrec h18
  cases h18
  rename_i eO h19
  cases h19
  rename_i _h33 h20
  cases h20
  rename_i hEG h21
  cases h21
  rename_i hEL h22
  cases h22
  rename_i hbfr h23
  cases h23
  rename_i _h37 h24
  cases h24
  rename_i _h38 h25
  cases h25
  rename_i _h39 h26
  cases h26
  rename_i _h40 h27
  cases h27
  rename_i _h41 h28
  cases h28
  rename_i _h42 h29
  cases h29
  rename_i hi h30
  cases h30
  rename_i _h44 h31
  cases h31
  rename_i _h45 h32
  cases h32
  rename_i _h46 h33
  cases h33
  rename_i _h47 h34
  cases h34
  rename_i _h48 h35
  cases h35
  rename_i happend h36
  cases h36
  rename_i hpδ' h37
  cases h37
  rename_i _h51 h38
  cases h38
  rename_i hpρ' h39
  cases h39
  rename_i hpf' h40
  cases h40
  rename_i hpc' h41
  cases h41
  rename_i hpm' h42
  cases h42
  rename_i hpD' h43
  cases h43
  rename_i hpa' h44
  cases h44
  rename_i _h58 h45
  cases h45
  rename_i _h59 h46
  cases h46
  rename_i _h60 h47
  cases h47
  rename_i _h61 h48
  cases h48
  rename_i _h62 h49
  cases h49
  rename_i _h63 h50
  cases h50
  rename_i hrecord h51
  cases h51
  rename_i hvol _h66
  clear _h33 _h37 _h38 _h39 _h40 _h41 _h42 _h44 _h45 _h46 _h47 _h48 _h51 _h58 _h59 _h60 _h61 _h62 _h63 _h66
  have hRec0 := hrecord
  cases hRec0
  rename_i Record h1
  cases h1
  rename_i _hdA h2
  cases h2
  rename_i _hdB h3
  cases h3
  rename_i _hdC h4
  cases h4
  rename_i _hdD h5
  cases h5
  rename_i hwin h6
  cases h6
  rename_i hstdE h7
  cases h7
  rename_i _hdG _hdH
  clear _hdA _hdB _hdC _hdD _hdG _hdH
  cases happend
  rename_i Eappend h1
  cases h1
  rename_i hOldAppend h2
  cases h2
  rename_i hInitial h3
  cases h3
  rename_i hHEq hK
  clear hrecord
  clear _hδpos _hδlt1 _hεle _hC1 _hΛ1 _hQpos _hvQ hδO hmark hord hδ1 eO Nrec NO rot side δO kO n initialK hOld P
  have hEE := eq_of_heq hHEq
  subst hEE
  subst hK
  have hi' : i = Fin.last H.eventCount := Fin.ext hi
  subst hi'
  refine ⟨Qout, Eappend.toRetainedCoreEvent hOldAppend, hInitial, parameters, hEG, ?_,
    hpf'.trans hpf.symm, hpD'.trans hpD.symm, hpm'.trans hpm.symm, hpa'.trans hpa.symm,
    hpc'.trans hpc.symm, ⟨Record⟩, hbfr, hstdE, ?_⟩
  · exact H.hasCanonicalCutoffRecords_appendEvent _ (Eappend.toRetainedCoreEvent hOldAppend)
      hInitial hclass Record (hpf'.trans hpf.symm) (hpD'.trans hpD.symm) (hpm'.trans hpm.symm)
      (hpa'.trans hpa.symm) (hpc'.trans hpc.symm) hwin ((congrFun hpδ' s).le.trans hδη)
      ((congrFun hpρ' s).le.trans ((hρle s hs0).trans (congrFun hpρ s).le))
  · exact exists_compact_volume_debit_of_incoming_eq Eappend G L hEG hEL _ hvol

end DifferentialGeometry.RicciFlow.Surgery.Contract

end

open DifferentialGeometry.RicciFlow.Surgery.Contract (exists_horn_cutoff_record_of_fineCutNecks_of_le fineCutNecks_of_le hasCanonicalCutoffRecords_of_le exists_compact_volume_debit_of_incoming_eq)

set_option autoImplicit false

noncomputable section

open Set
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Contract
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem uniformDebitSurgeryStepStrong_of_strongNecks_of_fineCutNeckSupplyStrong
    (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) (hpinch : Surgery.Topology.PinchingThroughSurgery P₀ g₀)
    (hstrong : Pinching.StrongNecksOfCutoffClass P₀ g₀) (hfine : FineCutNeckSupplyStrong P₀ g₀) :
    CanonicalNeighborhood.UniformDebitSurgeryStepStrong P₀ g₀ := by
  obtain ⟨ε₁, hε₁, hε₁', eta, εcone, heta, hεcone, hsupply⟩ := hfine
  obtain ⟨εs, hεs, -, hstrong⟩ := hstrong ε₁ hε₁ hε₁'
  obtain ⟨fixed, c, hc, εP, εF, hεP, hεPη, hεF, hεF11, hF⟩ :=
    exists_horn_cutoff_record_of_fineCutNecks_of_le P₀ g₀ eta heta
  intro B εbar hB hεbar
  obtain ⟨phi, δA, ρA, εA, hphi, hδA, hρA, hεA, hpinch⟩ := hpinch B hB
  refine ⟨c, by linarith only [hc], ?_⟩
  intro Ctime
  obtain ⟨ε, hε, hεbarε, hεεF, hεcone', hεs'⟩ :
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ εbar ∧ ε ≤ εF ∧ ε ≤ εcone ∧ ε ≤ εs :=
    ⟨min εbar (min εF (min εcone εs)), lt_min hεbar (lt_min hεF (lt_min hεcone hεs)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨ε, hε, hεεF.trans_lt hεF11, hεbarε, ?_⟩
  intro C1 C2 C1s C2s qcan τmin δmax ρmax εcap Dcap mcap Cgrad κ a₀ hC1 hC2 hC1s hC2s hqcan hτ
    hδmax hρmax hεcap hDcap hκ ha₀
  obtain ⟨C1h, C2h, qh, δh, ρh, εh, Dh, mh, hC1h, hC2h, hqh, hδh, hρh, hεh, -, hstrong⟩ :=
    hstrong B ε hB hε hεs' C1 C2 C1s C2s qcan τmin Ctime Cgrad κ phi hC1 hC2 hC1s hC2s hqcan hτ
      hκ hphi
  have hqh0 : 0 < qh := hqcan.trans_le hqh
  have hsupply := hsupply κ C1h C2h qh a₀ Ctime Cgrad ε hκ hC1h hC2h hqh0 ha₀ hε hεcone'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, DifferentialGeometry.Geometry.Neck.transitionEnd + (1 / 1000 : ℝ)⁻¹ + 1 < r :=
    ⟨_, lt_add_one _⟩
  obtain ⟨Dtrace, hDtrace⟩ : ∃ Dtrace : ℝ, 64 * (r + (1 / 1000 : ℝ)⁻¹) < Dtrace :=
    ⟨_, lt_add_one _⟩
  obtain ⟨Dbig, hDbigT, hDbigcap, hDbigh⟩ :
      ∃ Dbig : ℝ, Dtrace + 1 ≤ Dbig ∧ Dcap ≤ Dbig ∧ Dh ≤ Dbig :=
    ⟨max (max Dcap (Dtrace + 1)) Dh, (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨εold, δold, hεold, hδold, hF⟩ :=
    hF Dtrace Dbig r (1 / 1000) Ctime hDbigT (by norm_num) le_rfl hr hDtrace
  obtain ⟨acc, hacc, haccold, hacccap, hacch, haccA⟩ :
      ∃ acc : ℝ, 0 < acc ∧ acc ≤ εold ∧ acc ≤ εcap ∧ acc ≤ εh ∧ acc ≤ εA :=
    ⟨min (min εold εcap) (min εh εA), lt_min (lt_min hεold hεcap) (lt_min hεh hεA),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hc0 : 0 < c := (by norm_num : (0 : ℝ) < 4).trans_le hc
  obtain ⟨δb, hδb, hδbold, hδbmax, hδbh, hδbA, hδbc⟩ :
      ∃ δb : ℝ, 0 < δb ∧ δb ≤ δold ∧ δb ≤ δmax ∧ δb ≤ δh ∧ δb ≤ δA ∧ δb ≤ (2 * c)⁻¹ :=
    ⟨min (min δold δmax) (min δh (min δA (2 * c)⁻¹)),
      lt_min (lt_min hδold hδmax) (lt_min hδh (lt_min hδA (inv_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 2) hc0)))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨mord, hmcap, hmtol, hmh⟩ :
      ∃ m : ℕ, mcap ≤ m ∧ ⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2 ≤ m ∧ mh ≤ m :=
    ⟨max (max mcap (⌈(1 / 1000 : ℝ)⁻¹⌉₊ + 2)) mh, (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨δ, εcut, -, -, hδη, hεcut, -, hF⟩ := hF mord acc hacc δb hδb
  have hεc : 0 < min εcut (1 / 4) := lt_min hεcut (by norm_num)
  obtain ⟨Kfine, hK, hsupply⟩ :=
    hsupply (min εcut (1 / 4)) hεc ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨C, Λ, -, -, hF⟩ := hF C1s C2s hC2s
  obtain ⟨ρb, hρb, hρbmax, hρbh, hρbA⟩ :
      ∃ ρb : ℝ, 0 < ρb ∧ ρb ≤ ρmax ∧ ρb ≤ ρh ∧ ρb ≤ ρA :=
    ⟨min ρmax (min ρh ρA), lt_min hρmax (lt_min hρh hρA), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨Q, v, -, hv, -, hF⟩ := hF qh (1 / 2 * ρb) 1 Kfine hqh0
    (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hρb) one_pos (zero_le_one.trans hK)
  obtain ⟨p₀, hpf, hpD, hpm, hpa, hpc, hpδ, hpρ, hpp⟩ : ∃ p₀ : Surgery.Topology.CutoffParameters,
      p₀.fixed = fixed ∧ p₀.modelRadius = Dbig ∧ p₀.modelOrder = mord ∧
      p₀.modelAccuracy = acc ∧ p₀.recenterConstant = c ∧
      p₀.delta = (fun _ => 1 / 2) ∧ p₀.neckRadius = (fun _ => ρb) ∧
      p₀.protectedRadius = (fun _ => 1) :=
    ⟨{ delta := fun _ => 1 / 2
       neckRadius := fun _ => ρb
       protectedRadius := fun _ => 1
       delta_pos := fun _ _ => by norm_num
       delta_lt_one := fun _ _ => by norm_num
       neckRadius_pos := fun _ _ => hρb
       protectedRadius_pos := fun _ _ => one_pos
       fixed := fixed
       modelRadius := Dbig
       modelRadius_pos := hDcap.trans_le hDbigcap
       modelOrder := mord
       modelAccuracy := acc
       modelAccuracy_pos := hacc
       recenterConstant := c
       recenterConstant_ge_four := hc }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨p₀, δb, ρb, v, hpa ▸ hacccap, hpD ▸ hDbigcap, hpm ▸ hmcap, hδb, hδbmax, hρb, hρbmax,
    hpc.le, hv, ?_⟩
  intro H initial hend hhor hclass hderH hgradH hcanH hspatH hHI hncH s G hs hG hsing hderG
    hgradG hcanG hspatG hncG
  obtain ⟨L⟩ := G.nonempty_terminalLimitMetric
  have hH : H.InCutoffClass g₀ B p₀ δb ρb := ⟨⟨initial⟩, hend, hhor, hclass,
    Surgery.Topology.CutoffParameters.recenterConstant_mul_le_half hc0 hpc.le hδbc⟩
  have hpinchH := hpinch p₀ δb ρb (hpa ▸ haccA) hδbA hρbA H hH
  obtain ⟨hstrongEv, hstrongT⟩ :=
    hstrong p₀ δb ρb (hpa ▸ hacch) (hpD ▸ hDbigh) (hpm ▸ hmh) hδbh hρbh H hH
      (fun j => hpinchH j.castSucc (H.time j.succ) (H.toHistory.event j).incoming
        (H.isContinuationSlab_event hhor j))
      (fun j _ => hcanH j) (fun j _ => hderH j) (fun j _ => hgradH j) (fun j _ => hspatH j) hncH
  have hstrongG := hstrongT s G ⟨hs, hG⟩ (hpinchH (Fin.last H.eventCount) s G ⟨hs, hG⟩) hcanG
    hderG hgradG hspatG hncG
  have hclassF : H.hasCanonicalCutoffRecords p₀ δold ρb :=
    hasCanonicalCutoffRecords_of_le hδbold le_rfl hclass
  have hspatF : G.SpatiallyCanonicalBefore εF C1s C2s qh s := fun y t ht hR =>
    G.spatiallyCanonicalBefore_mono_eps hεεF hεF11 hspatG y t ht (hqh.trans_lt hR)
  have hs0 : 0 ≤ s := (H.toHistory.time_nonneg _).trans G.lt.le
  have hFactoryRest :=
    hF p₀ hpD (hpm ▸ hmtol) (hpa ▸ haccold) H initial hend ρb hclassF s G L hsing p₀ hG
      (fun j y t ht hy => hderH j y t ht (hqh.trans_lt hy))
      (fun y t ht hy => hderG y t ht (hqh.trans_lt hy))
      (by change _ ≤ p₀.delta s * p₀.neckRadius s; rw [hpδ, hpρ])
      (by change _ ≤ p₀.protectedRadius s; rw [hpp]) hspatF
      (fun ρ' hρ' P' hKQ => fineCutNecks_of_le hεc (min_le_left _ _)
        (hsupply p₀ δb ρb H initial hend hclass hHI
          (fun j _ y t ht hy => hderH j y t ht (hqh.trans_lt hy))
          (fun j y t ht hy => hgradH j y t ht (hqh.trans_lt hy)) hstrongEv hncH G L hsing
          (p₀.withNeckRadius ρ' hρ') hG (fun y t ht hy => hderG y t ht (hqh.trans_lt hy))
          (fun y t ht hy => hgradG y t ht (hqh.trans_lt hy)) hstrongG hncG P' hεPη Q hKQ))
  rcases hFactoryRest with ⟨ρ, hFactoryRest⟩
  rcases hFactoryRest with ⟨hρ, hFactoryRest⟩
  have hρle := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  rcases hFactoryRest with ⟨P, hFactoryRest⟩
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  rcases hFactoryRest with ⟨Qout, hFactoryRest⟩
  rcases hFactoryRest with ⟨E, hFactoryRest⟩
  rcases hFactoryRest with ⟨hOld, hFactoryRest⟩
  rcases hFactoryRest with ⟨K', hFactoryRest⟩
  rcases hFactoryRest with ⟨initialK, hFactoryRest⟩
  rcases hFactoryRest with ⟨i, hFactoryRest⟩
  rcases hFactoryRest with ⟨parameters, hFactoryRest⟩
  rcases hFactoryRest with ⟨n, hFactoryRest⟩
  rcases hFactoryRest with ⟨δO, hFactoryRest⟩
  rcases hFactoryRest with ⟨kO, hFactoryRest⟩
  rcases hFactoryRest with ⟨NO, hFactoryRest⟩
  rcases hFactoryRest with ⟨hδO, hFactoryRest⟩
  rcases hFactoryRest with ⟨rot, hFactoryRest⟩
  rcases hFactoryRest with ⟨hmark, hFactoryRest⟩
  rcases hFactoryRest with ⟨side, hFactoryRest⟩
  rcases hFactoryRest with ⟨hord, hFactoryRest⟩
  rcases hFactoryRest with ⟨hδ1, hFactoryRest⟩
  rcases hFactoryRest with ⟨Nrec, hFactoryRest⟩
  rcases hFactoryRest with ⟨eO, hFactoryRest⟩
  replace hFactoryRest := And.right hFactoryRest
  have hEG := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hEL := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hbfr := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hi := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have happend := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hpδ' := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hpρ' := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hpf' := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hpc' := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hpm' := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hpD' := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hpa' := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hrecord := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  have hvol := And.left hFactoryRest
  replace hFactoryRest := And.right hFactoryRest
  obtain ⟨Record, -, -, -, -, hwin, hstdE, -, -⟩ := hrecord
  obtain ⟨Eappend, hOldAppend, hInitial, hHEq, hK⟩ := happend
  have hEE := eq_of_heq hHEq
  subst hEE
  subst hK
  have hi' : i = Fin.last H.eventCount := Fin.ext hi
  subst hi'
  refine ⟨Qout, Eappend.toRetainedCoreEvent hOldAppend, hInitial, parameters, hEG, ?_,
    hpf'.trans hpf.symm, hpD'.trans hpD.symm, hpm'.trans hpm.symm, hpa'.trans hpa.symm,
    hpc'.trans hpc.symm, ⟨Record⟩, hbfr, hstdE, ?_⟩
  · exact H.hasCanonicalCutoffRecords_appendEvent _ (Eappend.toRetainedCoreEvent hOldAppend)
      hInitial hclass Record (hpf'.trans hpf.symm) (hpD'.trans hpD.symm) (hpm'.trans hpm.symm)
      (hpa'.trans hpa.symm) (hpc'.trans hpc.symm) hwin ((congrFun hpδ' s).le.trans hδη)
      ((congrFun hpρ' s).le.trans ((hρle s hs0).trans (congrFun hpρ s).le))
  · exact exists_compact_volume_debit_of_incoming_eq Eappend G L hEG hEL _ hvol

end DifferentialGeometry.RicciFlow.Surgery.Contract

end
