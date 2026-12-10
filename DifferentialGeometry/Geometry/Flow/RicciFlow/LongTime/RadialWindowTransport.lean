module

public import Batteries.Tactic.OpenPrivate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RecordHypFar
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRadialCoordinates
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodContinuationLeaves
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.PresentedStaticCapRestrictionPort
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CutoffRecordGeometry
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.LinkedCanonicalWindow
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.WindowComparisonGeometry
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.CutoffRecordConcatenation

public section

open DifferentialGeometry.RicciFlow.Surgery (TerminalStaticPresentation TerminalStaticPresentation.ofPresented TerminalStaticPresentation.toPresented TerminalStaticPresentation.castOpen TerminalStaticPresentation.witness)
open DifferentialGeometry.RicciFlow.Surgery (metricCutCapEvent_heq_of_retainedCoreEvent_heq)

set_option autoImplicit false

noncomputable section

open Set Function Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace MetricCutCapEvent.PresentedStaticCap
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ} {E : EventData.MetricCutCapEvent P Q a s}
  {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D D' ε ε' : ℝ} {m m' : ℕ}
  {b : E.RetainedBoundaryIndex}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_restrictCanonicalWindow
    (S : E.PresentedStaticCap fixed D m ε b) (hS : S.hasCanonicalWindow)
    (hD' : 0 < D') (hD'D : D' ≤ D) (hm : m' ≤ m) (hε : ε ≤ ε')
    (h : S.witness.HasRadialCoordinates) :
    (S.restrictCanonicalWindow hS hD' hD'D hm hε).witness.HasRadialCoordinates := by
  have hsub : DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D' ≤ DifferentialGeometry.Geometry.Neck.StaticCap.standardCapWindow D :=
    fun _ hx => hx.trans_le (add_le_add hD'D (le_refl 1))
  exact ⟨fun x hx hc => h.1 x (hsub hx) hc, fun x hx => h.2 x (hsub hx)⟩

end MetricCutCapEvent.PresentedStaticCap

namespace GeometricCutoffRecord
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p : Surgery.Topology.CutoffParameters}
  {D ε : ℝ} {m : ℕ}

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.GeometricCutoffRecord.radial_restrictModelWindow (R : Surgery.Topology.GeometricCutoffRecord H i p)
    (hR : ∀ b, (R.static b).hasCanonicalWindow)
    (hD : 0 < D) (hDp : D ≤ p.modelRadius) (hm : m ≤ p.modelOrder)
    (hε : p.modelAccuracy ≤ ε) (h : ∀ b, (R.static b).witness.HasRadialCoordinates)
    (b : (H.event i).RetainedBoundaryIndex) :
    ((R.restrictModelWindow hR hD hDp hm hε).static b).witness.HasRadialCoordinates :=
  EventData.MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_restrictCanonicalWindow
    (R.static b) (hR b) hD hDp hm hε (h b)

end GeometricCutoffRecord

theorem radialWindows_restrictModelWindow {H : Surgery.Topology.RetainedCoreHistory.{u}}
    {p : Surgery.Topology.CutoffParameters} {D ε : ℝ} {m : ℕ}
    (R : ∀ i : Fin H.eventCount, Surgery.Topology.GeometricCutoffRecord H.toHistory i p)
    (hR : ∀ i b, ((R i).static b).hasCanonicalWindow)
    (hD : 0 < D) (hDp : D ≤ p.modelRadius) (hm : m ≤ p.modelOrder)
    (hε : p.modelAccuracy ≤ ε) (h : Surgery.Topology.RadialWindows H R) :
    Surgery.Topology.RadialWindows H (fun i => (R i).restrictModelWindow (hR i) hD hDp hm hε) :=
  fun i b => (R i).radial_restrictModelWindow (hR i) hD hDp hm hε (h i) b

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery.Topology

universe v

private theorem _root_.DifferentialGeometry.RicciFlow.Surgery.TerminalStaticPresentation.castOpen_radial
    {P Q D₀ N₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {X : DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition P Q D₀ N₀}
    {U V : TopologicalSpace.Opens P.Carrier} (hUV : U = V)
    {h : SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel U} {g : Q.Metric}
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : {b : X.trace.tubes.Boundary //
      ∀ y, X.trace.tubes.coreBoundarySphere b y ∈ X.trace.retainedCore}}
    (S : TerminalStaticPresentation X U h g fixed D m ε b)
    (hS : (TerminalStaticPresentation.witness S).HasRadialCoordinates) :
    (TerminalStaticPresentation.witness
      (TerminalStaticPresentation.castOpen hUV S)).HasRadialCoordinates := by
  cases hUV
  exact hS

theorem translatePresentedStaticCap_radial
    {P Q : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{v}} {a s : ℝ} (E : RetainedCoreEvent P Q a s) (c : ℝ)
    {fixed : DifferentialGeometry.Geometry.Neck.StaticCap.StaticCapScaffold} {D ε : ℝ} {m : ℕ}
    {b : E.toMetricCutCapEvent.RetainedBoundaryIndex}
    (S : E.toMetricCutCapEvent.PresentedStaticCap fixed D m ε b)
    (hS : S.witness.HasRadialCoordinates) :
    (Surgery.translatePresentedStaticCap E c S).witness.HasRadialCoordinates := by
  unfold Surgery.translatePresentedStaticCap
  exact Surgery.TerminalStaticPresentation.castOpen_radial
    (U := E.toMetricCutCapEvent.incoming.terminalRegularOpen)
    (Surgery.translated_terminal_open E.incoming c).symm
    (TerminalStaticPresentation.ofPresented S) hS

theorem joined_static_radial
    {H K J : RetainedCoreHistory.{v}} {c : ℝ} (I : Surgery.RawInitialPrefix H J)
    (A : Surgery.AffineEventPrefix K J c H.eventCount (Fin.last K.eventCount))
    {pH pC q : CutoffParameters}
    (hqH : q.fixed = pH.fixed ∧ q.modelRadius = pH.modelRadius ∧ q.modelOrder = pH.modelOrder ∧
      q.modelAccuracy = pH.modelAccuracy)
    (hqC : q.fixed = pC.fixed ∧ q.modelRadius = pC.modelRadius ∧ q.modelOrder = pC.modelOrder ∧
      q.modelAccuracy = pC.modelAccuracy)
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (coarse : ∀ i : Fin K.eventCount, GeometricCutoffRecord K.toHistory i pC)
    (records : ∀ j : Fin J.eventCount, GeometricCutoffRecord J.toHistory j q)
    (hOld : ∀ i : Fin H.eventCount,
      HEq (records (i.castLE I.count_le)).static (old i).static)
    (hTail : ∀ i : Fin K.eventCount, HEq (records (A.eventIndex i)).static
      (fun b => Surgery.translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b)))
    (hradOld : RadialWindows H old) (hradCoarse : RadialWindows K coarse) :
    RadialWindows J records := by
  refine Surgery.cover_events A I.count_le
    (P := fun j => ∀ b, ((records j).static b).witness.HasRadialCoordinates) ?_ ?_
  · intro i
    exact EventData.MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
      (I.stage_eq i.castSucc) (I.stage_eq i.succ)
      (I.time_eq i.castSucc) (I.time_eq i.succ)
      (metricCutCapEvent_heq_of_retainedCoreEvent_heq
        (I.stage_eq i.castSucc) (I.stage_eq i.succ)
        (I.time_eq i.castSucc) (I.time_eq i.succ) (I.event_heq i))
      hqH.1 hqH.2.1 hqH.2.2.1 hqH.2.2.2 (old i).static (records (i.castLE I.count_le)).static
      (hOld i) (hradOld i)
  · intro i
    exact EventData.MetricCutCapEvent.PresentedStaticCap.hasRadialCoordinates_of_family_heq
      (A.stage_eq i.castSucc) (A.stage_eq i.succ)
      (A.time_eq i.castSucc) (A.time_eq i.succ)
      (metricCutCapEvent_heq_of_retainedCoreEvent_heq
        (A.stage_eq i.castSucc) (A.stage_eq i.succ)
        (A.time_eq i.castSucc) (A.time_eq i.succ) (A.event_heq i))
      hqC.1 hqC.2.1 hqC.2.2.1 hqC.2.2.2
      (fun b => Surgery.translatePresentedStaticCap (K.coreEvent i) c ((coarse i).static b))
      (records (A.eventIndex i)).static (hTail i)
      (fun b => translatePresentedStaticCap_radial (K.coreEvent i) c
        ((coarse i).static b) (hradCoarse i b))

end DifferentialGeometry.RicciFlow.LongTime

end
