import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationImport
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedProfileFull
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowBuild
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CompactPatchDatum
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelHistory
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.CompactPatchPatch
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.Producer1Basic
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.FamilyIsotopyCores
import DifferentialGeometry.Topology.Manifold.FamilyIsotopyStage
import DifferentialGeometry.Topology.FundamentalGroup.GluingInjectionMain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.PortAdapterPersistent
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Parameters
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.ObservationTower
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckProductAction
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassification
import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances
import DifferentialGeometry.Topology.Morse.Strip.Foundations.CriticalFinite
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeManifold
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceSign
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationDefs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksKept
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSplitting
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowDom
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.GluingInjectionTheorem
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Topology.Order.StepFunction

set_option autoImplicit false
noncomputable section
open Set Metric DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.LongTime
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

def NonSurgeryTime {P : OrientedThreeStage.{u}} {g : P.Metric} (T : ObservationTower P g)
    (τ : ℝ) : Prop :=
  ∀ (N : ℕ) (k : Fin ((T.history N).eventCount + 1)), (T.history N).time k ≠ τ

theorem exists_const_activeStage (H : ObservedHistory.{u}) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ H.horizon) (hne : ∀ k, H.time k ≠ τ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ) (h0' : 0 ≤ t) (h1' : t ≤ H.horizon), |t - τ| < δ →
      H.activeStage ⟨t, h0', h1'⟩ = H.activeStage ⟨τ, h0, h1⟩ := by
  obtain ⟨δ, hδ, hδc⟩ :=
    DifferentialGeometry.Topology.Order.exists_locallyConstant_stepFunction
      (s := Icc 0 H.horizon) (time := H.time) (stage := fun t => H.activeStage t)
      (fun t => H.activeStage_time_le t) (fun t j hj => H.le_activeStage t j hj)
      (τ := ⟨τ, h0, h1⟩) (fun j => hne j)
  refine ⟨δ, hδ, fun t h0' h1' ht => ?_⟩
  exact hδc ⟨t, h0', h1'⟩ (by simpa using ht)

theorem exists_right_const_activeStage (H : ObservedHistory.{u}) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ H.horizon) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ) (h0' : 0 ≤ t) (h1' : t ≤ H.horizon), τ ≤ t → t < τ + δ →
      H.activeStage ⟨t, h0', h1'⟩ = H.activeStage ⟨τ, h0, h1⟩ := by
  obtain ⟨δ, hδ, hδc⟩ :=
    DifferentialGeometry.Topology.Order.exists_rightConstant_stepFunction
      (s := Icc 0 H.horizon) (time := H.time) (stage := fun t => H.activeStage t)
      (fun t => H.activeStage_time_le t) (fun t j hj => H.le_activeStage t j hj)
      (τ := ⟨τ, h0, h1⟩)
  refine ⟨δ, hδ, fun t h0' h1' hτt htm => ?_⟩
  exact hδc ⟨t, h0', h1'⟩ (by simpa using hτt) (by simpa using htm)

end DifferentialGeometry.RicciFlow.LongTime
