module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.EventDistanceScalar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecordHypFar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Noncollapsing.PreparedObservationData

@[expose] public section
section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def PreparedGeometricObservationExtensionWithNative
    (certificate : RetainedCoreHistory.{u} → Prop)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B ε κ : ℝ)
    (p₀ : CutoffParameters) (δb ρb : ℝ) : Prop :=
    ∀ (H : RetainedCoreHistory.{u}) (IH : InitialIdentification P g H.toHistory)
      (p : CutoffParameters)
      (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p),
      H.horizon < B → H.IsCanonicalCutoffRecordFamily p₀ δb ρb old →
      HistoryEventControl H →
    ∃ εK κK κJ : ℝ, 0 < εK ∧ εK < 1 / 11 ∧ 0 < κK ∧ 0 < κJ ∧
    ∀ (δcut ρcut εcut Dcut : ℝ) (mcut : ℕ),
      0 < δcut → 0 < ρcut → 0 < εcut → 0 < Dcut →
    ∃ (K : RetainedCoreHistory.{u})
      (IK : InitialIdentification (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount)) K.toHistory)
      (pB pF : CutoffParameters) (δbound ρbound v : ℝ)
      (fine : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pF),
      K.horizon = B - H.time (Fin.last H.eventCount) ∧
      (InitialIdentification.atZero (H.stage (Fin.last H.eventCount))
        (H.initialMetric (Fin.last H.eventCount))).IsPrefixOf IK ∧
      certificate K ∧ HistoryEventControl K ∧ K.NoncollapsedBefore κK εK K.horizon ∧
      pF.fixed = p.fixed ∧ pF.recenterConstant = p.recenterConstant ∧
      pF.modelAccuracy ≤ εcut ∧ Dcut ≤ pF.modelRadius ∧ mcut ≤ pF.modelOrder ∧
      0 < δbound ∧ δbound ≤ δcut ∧ 0 < ρbound ∧ ρbound ≤ ρcut ∧
      pB.recenterConstant * δbound ≤ 1 / 2 ∧ 0 < v ∧
      K.IsCanonicalCutoffRecordFamily pB δbound ρbound fine ∧
      (∀ i : Fin K.eventCount,
        ∃ F : Set (K.coreEvent i).incoming.terminalRegularOpen, IsCompact F ∧
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.stage i.succ).Carrier
              (K.coreEvent i).outputMetric univ +
            ENNReal.ofReal ((Nat.card (K.coreEvent i).transition.trace.tubes.Index : ℝ) * v) ≤
          riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.coreEvent i).incoming.terminalRegularOpen
            (K.coreEvent i).terminal.metric F) ∧
      ∃ (hwin : ∀ i b, ((fine i).static b).hasLinkedCanonicalWindow)
        (_hrecK : RecordHypFar (5 / 4) K fine)
        (hD : p.modelRadius ≤ pF.modelRadius)
        (hm : p.modelOrder ≤ pF.modelOrder)
        (hacc : pF.modelAccuracy ≤ p.modelAccuracy),
        let c := H.time (Fin.last H.eventCount)
        let pC := pF.withModelWindow p.modelRadius p.modelOrder p.modelAccuracy
          p.modelRadius_pos (pF.modelAccuracy_pos.trans_le hacc)
        let coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC :=
          fun i => (fine i).restrictModelWindow (fun b => (hwin i b).hasCanonicalWindow)
              p.modelRadius_pos hD hm hacc
        let q := p.spliceAfter (translateCutoffParameters pC c) H.horizon
        ∃ (J : RetainedCoreHistory.{u})
          (A : AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
          (_I : RawInitialPrefix H J)
          (hn : H.eventCount ≤ J.eventCount)
          (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i q)
          (_hp : H.toHistory.IsPrefixOf J.toHistory)
          (IJ : InitialIdentification P g J.toHistory),
          IH.IsPrefixOf IJ ∧ J.horizon = B ∧ HistoryEventControl J ∧
          J.NoncollapsedBefore κJ ε B ∧
          J.IsCanonicalCutoffRecordFamily p₀ δb ρb records ∧
          J.NoncollapsedBefore κ ε B ∧
          (q.fixed = p.fixed ∧ q.modelRadius = p.modelRadius ∧
            q.modelOrder = p.modelOrder ∧ q.modelAccuracy = p.modelAccuracy ∧
            q.recenterConstant = p.recenterConstant) ∧
          (∀ t : ℝ, HEq (J.toHistory.stageMetric (Fin.last J.eventCount) (t + c))
            (K.toHistory.stageMetric (Fin.last K.eventCount) t)) ∧
          (∀ t : ℝ, t ≤ H.horizon → q.delta t = p.delta t ∧
            q.neckRadius t = p.neckRadius t ∧ q.protectedRadius t = p.protectedRadius t) ∧
          (∀ i b, ((records i).static b).hasCanonicalWindow) ∧
          (∀ i : Fin H.eventCount,
            HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
            HEq (records (i.castLE hn)).delta (old i).delta ∧
            HEq (records (i.castLE hn)).order (old i).order ∧
            HEq (records (i.castLE hn)).neck (old i).neck ∧
            HEq (records (i.castLE hn)).static (old i).static) ∧
          ∀ i : Fin K.eventCount,
            HEq (records (A.eventIndex i)).nominalRadius (fine i).nominalRadius ∧
            HEq (records (A.eventIndex i)).delta (fine i).delta ∧
            HEq (records (A.eventIndex i)).order (fine i).order ∧
            HEq (records (A.eventIndex i)).neck (fine i).neck ∧
            HEq (records (A.eventIndex i)).static
              (fun b => translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b))

end DifferentialGeometry.RicciFlow.Surgery
end
end

section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

def PreparedClassProviderWithNative
    (certificate : RetainedCoreHistory.{u} → Prop)
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ) : Prop :=
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtensionWithNative certificate P g B ε κ p₀ δb ρb

theorem PreparedGeometricObservationExtensionWithNative.forget
    {certificate : RetainedCoreHistory.{u} → Prop}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {B ε κ : ℝ}
    {p₀ : CutoffParameters} {δb ρb : ℝ}
    (h : PreparedGeometricObservationExtensionWithNative certificate P g B ε κ p₀ δb ρb) :
    PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb := by
  intro H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  have nativeProjectionh4 := @h H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  obtain ⟨εK, κK, κJ, nativeProjectionh5⟩ := nativeProjectionh4
  refine ⟨εK, κK, κJ, ?_⟩
  obtain ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, nativeProjectionh10⟩ := nativeProjectionh5
  refine ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, ?_⟩
  intro δcut ρcut εcut Dcut mcut nativeProjectionx11 nativeProjectionx12 nativeProjectionx13
    nativeProjectionx14
  have nativeProjectionh15 := @nativeProjectionh10 δcut ρcut εcut Dcut mcut nativeProjectionx11
    nativeProjectionx12 nativeProjectionx13 nativeProjectionx14
  obtain ⟨K, IK, pB, pF, δbound, ρbound, v, fine, nativeProjectionh16⟩ := nativeProjectionh15
  refine ⟨K, IK, pB, pF, δbound, ρbound, v, fine, ?_⟩
  obtain ⟨nativeProjectionfield17, nativeProjectionfield18, nativeProjectionh19⟩ :=
    nativeProjectionh16
  refine ⟨nativeProjectionfield17, nativeProjectionfield18, ?_⟩
  exact nativeProjectionh19.2

theorem PreparedGeometricObservationExtension.withTrue
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {B ε κ : ℝ}
    {p₀ : CutoffParameters} {δb ρb : ℝ}
    (h : PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb) :
    PreparedGeometricObservationExtensionWithNative (fun _ => True)
      P g B ε κ p₀ δb ρb := by
  intro H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  have nativeProjectionh4 := @h H IH p old nativeProjectionx1 nativeProjectionx2 nativeProjectionx3
  obtain ⟨εK, κK, κJ, nativeProjectionh5⟩ := nativeProjectionh4
  refine ⟨εK, κK, κJ, ?_⟩
  obtain ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, nativeProjectionh10⟩ := nativeProjectionh5
  refine ⟨nativeProjectionfield6, nativeProjectionfield7, nativeProjectionfield8,
    nativeProjectionfield9, ?_⟩
  intro δcut ρcut εcut Dcut mcut nativeProjectionx11 nativeProjectionx12 nativeProjectionx13
    nativeProjectionx14
  have nativeProjectionh15 := @nativeProjectionh10 δcut ρcut εcut Dcut mcut nativeProjectionx11
    nativeProjectionx12 nativeProjectionx13 nativeProjectionx14
  obtain ⟨K, IK, pB, pF, δbound, ρbound, v, fine, nativeProjectionh16⟩ := nativeProjectionh15
  refine ⟨K, IK, pB, pF, δbound, ρbound, v, fine, ?_⟩
  obtain ⟨nativeProjectionfield17, nativeProjectionfield18, nativeProjectionh19⟩ :=
    nativeProjectionh16
  refine ⟨nativeProjectionfield17, nativeProjectionfield18, ?_⟩
  refine ⟨True.intro, ?_⟩
  exact nativeProjectionh19

theorem PreparedClassProviderWithNative.of_weak
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {recenter : ℝ}
    (h :
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb) :
    PreparedClassProviderWithNative.{u} (fun _ => True) fixed recenter := by
  intro P g B nativeProjectionx1
  have nativeProjectionh2 := @h P g B nativeProjectionx1
  obtain ⟨ε, κ, nativeProjectionh3⟩ := nativeProjectionh2
  refine ⟨ε, κ, ?_⟩
  obtain ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6,
    nativeProjectionh7⟩ := nativeProjectionh3
  refine ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest nativeProjectionx8 nativeProjectionx9
    nativeProjectionx10 nativeProjectionx11
  have nativeProjectionh12 := @nativeProjectionh7 δcap ρcap εcapRequest DcapRequest mcapRequest
    nativeProjectionx8 nativeProjectionx9 nativeProjectionx10 nativeProjectionx11
  obtain ⟨p₀, δb, ρb, nativeProjectionh13⟩ := nativeProjectionh12
  refine ⟨p₀, δb, ρb, ?_⟩
  obtain ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, nativeProjectionh26⟩
    := nativeProjectionh13
  refine ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, ?_⟩
  exact PreparedGeometricObservationExtension.withTrue nativeProjectionh26

theorem PreparedClassProviderWithNative.forget
    {certificate : RetainedCoreHistory.{u} → Prop}
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {recenter : ℝ}
    (h : PreparedClassProviderWithNative certificate fixed recenter) :
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb := by
  intro P g B nativeProjectionx1
  have nativeProjectionh2 := @h P g B nativeProjectionx1
  obtain ⟨ε, κ, nativeProjectionh3⟩ := nativeProjectionh2
  refine ⟨ε, κ, ?_⟩
  obtain ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6,
    nativeProjectionh7⟩ := nativeProjectionh3
  refine ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest nativeProjectionx8 nativeProjectionx9
    nativeProjectionx10 nativeProjectionx11
  have nativeProjectionh12 := @nativeProjectionh7 δcap ρcap εcapRequest DcapRequest mcapRequest
    nativeProjectionx8 nativeProjectionx9 nativeProjectionx10 nativeProjectionx11
  obtain ⟨p₀, δb, ρb, nativeProjectionh13⟩ := nativeProjectionh12
  refine ⟨p₀, δb, ρb, ?_⟩
  obtain ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, nativeProjectionh26⟩
    := nativeProjectionh13
  refine ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22,
    nativeProjectionfield23, nativeProjectionfield24, nativeProjectionfield25, ?_⟩
  exact PreparedGeometricObservationExtensionWithNative.forget nativeProjectionh26

end DifferentialGeometry.RicciFlow.Surgery
end
end

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.RicciFlow
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ContDiff NNReal ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery
universe u

def PreparedGeometricObservationExtensionWithDistance
    (Cdist : ℝ≥0)
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B ε κ : ℝ)
    (p₀ : CutoffParameters) (δb ρb : ℝ) : Prop :=
    PreparedGeometricObservationExtensionWithNative
      (fun K => ∀ i : Fin K.eventCount,
        (K.toHistory.event i).HasUniformDistanceScalar Cdist) P g B ε κ p₀ δb ρb

theorem PreparedGeometricObservationExtensionWithDistance.toNative
    {Cdist : ℝ≥0} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {B ε κ : ℝ} {p₀ : CutoffParameters} {δb ρb : ℝ}
    (h : PreparedGeometricObservationExtensionWithDistance Cdist P g B ε κ p₀ δb ρb) :
    PreparedGeometricObservationExtensionWithNative
      (fun K => ∀ i : Fin K.eventCount,
        (K.toHistory.event i).HasUniformDistanceScalar Cdist) P g B ε κ p₀ δb ρb := by
  exact h

theorem PreparedGeometricObservationExtensionWithDistance.forget
    {Cdist : ℝ≥0} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {B ε κ : ℝ} {p₀ : CutoffParameters} {δb ρb : ℝ}
    (h : PreparedGeometricObservationExtensionWithDistance Cdist P g B ε κ p₀ δb ρb) :
    PreparedGeometricObservationExtension P g B ε κ p₀ δb ρb := by
  exact PreparedGeometricObservationExtensionWithNative.forget h

def PreparedDistanceClassProvider
    (fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold) (recenter : ℝ) (Cdist : ℝ≥0) : Prop :=
    ∀ (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) (B : ℝ), 0 < B →
    ∃ ε κ : ℝ, 0 < ε ∧ ε < 1 / 11 ∧ 0 < κ ∧
    ∀ (δcap ρcap εcapRequest DcapRequest : ℝ) (mcapRequest : ℕ),
      0 < δcap → 0 < ρcap → 0 < εcapRequest → 0 < DcapRequest →
    ∃ (p₀ : CutoffParameters) (δb ρb : ℝ),
      p₀.fixed = fixed ∧ p₀.recenterConstant = recenter ∧
      0 < δb ∧ δb ≤ δcap ∧ 0 < ρb ∧ ρb ≤ ρcap ∧
      p₀.modelAccuracy ≤ εcapRequest ∧ DcapRequest ≤ p₀.modelRadius ∧
      mcapRequest ≤ p₀.modelOrder ∧
      p₀.modelAccuracy ≤ 1 / 2 ∧ DifferentialGeometry.Geometry.Neck.standardCapL + 1 ≤ p₀.modelRadius ∧
      DifferentialGeometry.Geometry.Neck.transitionEnd < p₀.modelRadius + 1 ∧
      p₀.recenterConstant * δb ≤ 1 / 2 ∧
      (∀ (L : RetainedCoreHistory.{u}) (_IL : InitialIdentification P g L.toHistory)
        (pL : CutoffParameters)
        (R : ∀ i : Fin L.eventCount, GeometricCutoffRecord L.toHistory i pL),
        L.horizon ≤ B → L.IsCanonicalCutoffRecordFamily p₀ δb ρb R →
        L.NoncollapsedBefore κ ε L.horizon) ∧
      PreparedGeometricObservationExtensionWithDistance Cdist P g B ε κ p₀ δb ρb

theorem PreparedDistanceClassProvider.toNative
    {Cdist : ℝ≥0} {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {recenter : ℝ}
    (h : PreparedDistanceClassProvider.{u} fixed recenter Cdist) :
    PreparedClassProviderWithNative.{u}
      (fun K => ∀ i : Fin K.eventCount,
        (K.toHistory.event i).HasUniformDistanceScalar Cdist) fixed recenter := by
  intro P g B nativeProjectionx1
  have nativeProjectionh2 := @h P g B nativeProjectionx1
  obtain ⟨ε, κ, nativeProjectionh3⟩ := nativeProjectionh2
  refine ⟨ε, κ, ?_⟩
  obtain ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6,
    nativeProjectionh7⟩ := nativeProjectionh3
  refine ⟨nativeProjectionfield4, nativeProjectionfield5, nativeProjectionfield6, ?_⟩
  intro δcap ρcap εcapRequest DcapRequest mcapRequest nativeProjectionx8 nativeProjectionx9
    nativeProjectionx10 nativeProjectionx11
  have nativeProjectionh12 := @nativeProjectionh7 δcap ρcap εcapRequest DcapRequest mcapRequest
    nativeProjectionx8 nativeProjectionx9 nativeProjectionx10 nativeProjectionx11
  obtain ⟨p₀, δb, ρb, nativeProjectionh13⟩ := nativeProjectionh12
  refine ⟨p₀, δb, ρb, ?_⟩
  obtain ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22, nativeProjectionh23⟩
    := nativeProjectionh13
  refine ⟨nativeProjectionfield14, nativeProjectionfield15, nativeProjectionfield16,
    nativeProjectionfield17, nativeProjectionfield18, nativeProjectionfield19,
    nativeProjectionfield20, nativeProjectionfield21, nativeProjectionfield22, ?_⟩
  obtain ⟨nativeProjectionfield24, nativeProjectionfield25, nativeProjectionfield26,
    nativeProjectionh27⟩ := ((nativeProjectionh23.2).2)
  refine ⟨nativeProjectionfield24, nativeProjectionfield25, nativeProjectionfield26, ?_⟩
  exact nativeProjectionh27

end DifferentialGeometry.RicciFlow.Surgery
