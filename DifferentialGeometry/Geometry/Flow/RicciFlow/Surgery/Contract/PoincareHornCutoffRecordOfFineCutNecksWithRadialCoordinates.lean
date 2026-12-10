module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.HornFineCutoffRecordWithRadialCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFineCutNeckSupplyStrong
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.UniformDebitSurgeryStepOfFineCutNeckSupplyStrong

public section


open DifferentialGeometry.RicciFlow.Surgery.Contract (exists_uniform_selected_neck_retained_append_backward nonempty_incomingBackwardNeck_record_of_selected_restrictions)

open DifferentialGeometry.RicciFlow.Surgery.Contract (incoming_terminal_and_poincareStandardDiscarded_of_retainedEvent_heq)
open DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory (hasCanonicalCutoffRecords_of_appendEvent_eq)

open DifferentialGeometry.RicciFlow.Surgery.Contract (spatiallyCanonicalBefore_of_incoming_heq derivativeBoundBefore_of_incoming_heq exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical)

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

private theorem exists_horn_cutoff_record_at_scale_of_prepared_history_of_fineCutNecks_C11X :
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
          (∀ b, (Record.static b).hasCanonicalWindow) ∧
          (∀ b, (Record.static b).witness.HasRadialCoordinates)) ∧
        (∃ Kvol : Set D.slab.terminalRegularOpen, IsCompact Kvol ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel Qout.Carrier E.outputMetric univ + ENNReal.ofReal
            ((Nat.card E.transition.trace.tubes.Index : ℝ) * Q ^ (-3 / 2 : ℝ)) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel D.slab.terminalRegularOpen D.terminal.metric Kvol) ∧
        (∀ q ∈ E.capRegion, Q / 4 ≤ metricScalarAt E.outputMetric q) := by
  obtain ⟨fixed, c, hc, εcoarse, hεcoarse, hfactory⟩ :=
    exists_horn_cutoff_history_extension_with_canonical_windows_of_fineCutNecks_with_radial_coordinates.{u}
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
    linarith
  have hεm : (mstar : ℝ) + 1 ≤ εc⁻¹ := by
    have hh : εc ≤ ((mstar : ℝ) + 1)⁻¹ :=
      hεc₀.trans ((min_le_right _ _).trans (min_le_right _ _))
    simpa only [inv_inv] using inv_anti₀ hεc hh
  have hmFloor : mstar ≤ ⌊εc⁻¹⌋₊ + 1 :=
    (Nat.le_floor (by linarith : (mstar : ℝ) ≤ εc⁻¹)).trans (Nat.le_succ _)
  obtain ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmarkN, side, horderN, hδ1', Nrecord, eOriginal,
    hQ, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC, hpM, hpD,
    hpAcc,
    hprotected, hretained, hscale, hsource, hNrecord, hTube, hrecord, hvol, hcapNew⟩ :=
    hmake H initial htime D rfl rfl (heq_of_eq hinit) P hε hεc hεcε hεfactory' hfine Q hQscale
      hQnominal hQc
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
    have hsc : (((NOriginal j).monoDelta (hδOriginal j) hδ1').lowerOrder (horderN j)).scale = Q :=
      hscale j
    simpa only [hsc] using hb
  have hBrecord := nonempty_incomingBackwardNeck_record_of_selected_restrictions
    NOriginal hδOriginal hδ1' horderN rotation hmarkN side Nrecord eOriginal hNrecord hB
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows, hRecordCoordinates⟩ :=
    hrecord hBrecord
  exact ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmarkN, side, horderN, hδ1', Nrecord, eOriginal,
    hQ, hG, hL, hBoundary, hprefix, hhor, hcount, hlasttime, hlaststage, hlastmetric,
    hi, hsrc, hsrcTime, hout, houtTime, hEvent, happend, hpδ, hpR, hpρ, hpFixed, hpC, hpM, hpD,
    hpAcc,
    hprotected, hretained, hscale, hsource, hNrecord, hTube,
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows, hRecordCoordinates⟩, hvol, hcapNew⟩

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

private theorem exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks_with_radial_coordinates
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
          (∀ b, (Record.static b).hasCanonicalWindow) ∧
          (∀ b, (Record.static b).witness.HasRadialCoordinates)) ∧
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
    exists_horn_cutoff_record_at_scale_of_prepared_history_of_fineCutNecks_C11X.{u}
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

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

private theorem horn_cutoff_record_map_right {p q r : Prop}
    (h : q → r) (hpq : p ∧ q) : p ∧ r :=
  ⟨hpq.1, h hpq.2⟩

open OneStepIncoming in
theorem exists_horn_cutoff_record_with_uniform_volume_debit_of_spatiallyCanonical_of_fineCutNecks_with_radial_coordinates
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
          (∀ b, (Record.static b).witness.HasRadialCoordinates) ∧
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
    exists_horn_cutoff_record_with_uniform_volume_debit_of_fineCutNecks_with_radial_coordinates P₀ g₀
  obtain ⟨eta, heta, htopology⟩ :=
    exists_poincareStandardDiscarded_of_retainedEvent_heq_of_spatiallyCanonical.{u}
  have hεP : 0 < min εcoarse eta := lt_min hεcoarse heta
  obtain ⟨εbar, hεbar, hεbarSmall, hεbarP, hgeometry⟩ :=
    exists_neckRadius_terminalCorePresentation_with_radius_lower_bound_of_spatiallyCanonical.{u}
      hεP
  have hεbarTop : εbar ≤ eta := by
    exact (le_mul_of_one_le_left hεbar.le (by norm_num : (1 : ℝ) ≤ 104000)).trans
      (hεbarP.trans (min_le_right _ _))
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
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal, hdata⟩ :=
    hmake p₀ hpD hpm hpε H initial htime ρold hInv s G L hsing
      (stepParameters.withNeckRadius ρ hρ) hinit hderiv hfinal P (min_le_left _ _) hεcut
      (min_le_left _ _) (min_le_right _ _) (hfine ρ hρ P hfineP) le_rfl hfloor
  have hG := hdata.2.1
  have hBoundary := hdata.2.2.2.1
  have hi := hdata.2.2.2.2.2.2.2.2.2.2.1
  have hsrc := hdata.2.2.2.2.2.2.2.2.2.2.2.1
  have hsrcTime := hdata.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hout := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have houtTime := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hEvent := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have happend := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpδ := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpR := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpρ := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpFixed := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpC := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpM := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpDnew := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpAcc := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hrecord := hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows, hRecordCoordinates⟩ :=
    hrecord
  have hcanE : E.incoming.SpatiallyCanonicalBefore εbar C1 C2 qcan D.endTime :=
    spatiallyCanonicalBefore_of_incoming_heq rfl rfl rfl (heq_of_eq hG) hcanonical
  have hderivE : E.incoming.DerivativeBoundBefore Ctime qcan D.endTime :=
    derivativeBoundBefore_of_incoming_heq rfl rfl rfl (heq_of_eq hG) hfinal
  obtain ⟨hstdE, hstdK⟩ := htopology εbar hεbarTop E
    hsrc hout hsrcTime houtTime hOld hEvent hBoundary parameters Record C1 C2 qcan
    (P.coreRadius ^ 2)⁻¹ Q hC2 hqcan hqcore hQtop
    (congrArg (fun r : ℝ => (r ^ 2)⁻¹) (congrFun hpR _))
    (fun j => (congrFun hRecordDelta j).trans_le hδbar) hRecordScale hcanE Ctime hderivE
  have hInvK (hfixed : p₀.fixed = fixed) (hrecenter : p₀.recenterConstant = c)
      (hmodelOrder : p₀.modelOrder = m) (hmodelAccuracy : p₀.modelAccuracy = accuracy)
      (hηold : ηrecord ≤ δold) (hρold : D.parameters.neckRadius D.endTime ≤ ρold) :
      K.hasCanonicalCutoffRecords p₀ δold ρold := by
    obtain ⟨Eappend, hOldAppend, hInitial, _, hK⟩ := happend
    exact Surgery.Topology.RetainedCoreHistory.hasCanonicalCutoffRecords_of_appendEvent_eq H K Eappend hOldAppend
      hInitial hK i hi hInv Record (hpFixed.trans hfixed.symm) (hpDnew.trans hpD.symm)
      (hpM.trans hmodelOrder.symm) (hpAcc.trans hmodelAccuracy.symm)
      (hpC.trans hrecenter.symm) hRecordWindows
      ((congrFun hpδ _).trans_le (hδrecord.trans hηold))
      ((congrFun hpρ _).trans_le
        ((hρle D.endTime (D.startTime_nonneg.trans D.startTime_lt_endTime.le)).trans hρold))
  have hrecordNew : ∃ R : Surgery.Topology.GeometricCutoffRecord K.toHistory i parameters,
      R.delta = (fun _ => δ) ∧
      R.order = (fun _ => max (m + 6) (2 * ⌊δ⁻¹⌋₊ + 4)) ∧
      HEq R.neck Nrecord ∧ (∀ j, (R.neck j).scale = Q) ∧
      (∀ b, (R.static b).hasCanonicalWindow) ∧
      (∀ b, (R.static b).witness.HasRadialCoordinates) ∧
      E.poincareStandardDiscarded ∧ (K.toHistory.event i).poincareStandardDiscarded ∧
      (p₀.fixed = fixed → p₀.recenterConstant = c →
        p₀.modelOrder = m → p₀.modelAccuracy = accuracy → ηrecord ≤ δold →
        D.parameters.neckRadius D.endTime ≤ ρold →
          K.hasCanonicalCutoffRecords p₀ δold ρold) :=
    ⟨Record, hRecordDelta, hRecordOrder, hRecordNeck, hRecordScale, hRecordWindows,
      hRecordCoordinates, hstdE, hstdK, hInvK⟩
  exact ⟨Qout, E, hOld, K, initialK, i, parameters, n, δOriginal, kOriginal, NOriginal,
    hδOriginal, rotation, hmark, side, horder, hδ1', Nrecord, eOriginal,
    (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (horn_cutoff_record_map_right (fun htail => ⟨hrecordNew, htail.2⟩)))))))))))))))))))))))))))))))) hdata⟩

end DifferentialGeometry.RicciFlow.Surgery.Contract

end
