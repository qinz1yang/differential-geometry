import DifferentialGeometry.Geometry.Thurston.NonnegativeClassificationImport
import DifferentialGeometry.Geometry.Collapse.CurvatureScaleBalls
import DifferentialGeometry.Geometry.Comparison.Volume.Bishop.Local
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSuppliesFromAstra
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformCore
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongUniformCrossing
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaEndToEnd
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Kappa.KappaRegionalCenter
import DifferentialGeometry.Analysis.Calculus.AdapterTrunc
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BackwardTraceDistortionTerminal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceChainCapture
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceChainBuffers
import DifferentialGeometry.Geometry.Metric.Distance.SublevelMinimizer
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedPositive
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BoundedCurvatureAtDistanceConstants
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BackwardTraceScalarControlTimeWindow
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.BoundedCurvatureAtDistanceTracedSecondLevel2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.CrossingDepthExtension2C
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.SlicePresentation
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BcadSliceComparison
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6ClosureAnchorP6M
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LatePinchingClosure
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6HUVCondP6M3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6HUVGlobalP6M3
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6HbdLateP6HB2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.BaseTimePosition
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6HtransEventCXHT
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6KDataSuppliedP6D
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.P6KappaDiagonalAlignP6D2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectedBadSequenceReduction
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SeedNormalization
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SlicePinchingLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Pre841Align
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Wire
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.MacroWholeBallWbd01
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialClosenessTimeJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.ReducedVolume.RegularEndpointBlock
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.BackwardTraceScalarControl.TimeLocal
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingAncientLimitSpatialC11X
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.IncomingNeckBandCylNK
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckIsometryGlobal
import DifferentialGeometry.Geometry.Metric.UniversalCover.DeckProductAction
import DifferentialGeometry.Geometry.Operator.Laplacian.Barrier
import DifferentialGeometry.Geometry.Thurston.NonnegativeClassification
import DifferentialGeometry.Topology.Manifold.EuclideanHalfSpace.Instances
import DifferentialGeometry.Topology.Morse.Strip.Foundations.CriticalFinite
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.ClosedTerminalPrimeProved
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.FillingEquivalenceSign
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeCutCapPresentationDefs
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.RelativeTerminalBlocksKept
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.SphereSplitting
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.External.StrongUniformClassYoungC12X
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.BoundedCurvatureAtDistanceSliceTerminal_P6L
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Local.BoundedCurvatureAtDistanceSliceTimeWindow_P6N

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open Perelman.CanonicalNeighborhood.FiniteHorn

namespace ObservedHistory

theorem htrans_history_CXHT (H : ObservedHistory.{u}) (i : Fin H.eventCount)
    {ε C1 C2 C1f C2f m η₁ C1₁ C2₁ : ℝ} {kk : ℕ} (hε : 0 < ε) (hη₁ : 0 < η₁)
    (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ backgroundJetSmallness ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (hC1f : max C1₁ 9 + Real.sqrt C2₁ ≤ C1f) (hC2f : 1200 * C2₁ ≤ C2f) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁)) (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2)
    (htube : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
      (H.event i).RegularCrossing p' q → ∀ j,
      Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
      (H.event i).RegularCrossing p' q →
      ∀ D : (H.event i).BufferedFootprintData_P6ST2 p' q ε C1f C2f m kk,
      (¬ ∃ W : SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 q,
        W.capTubeHasNeckChart ε) →
      ∃ᶠ n in atTop, ¬ ∃ W : SpatialCanonicalWitness
        ((H.event i).incoming.flow.base.metric (D.v n)) η₁ C1₁ C2₁ p', W.capTubeHasNeckChart η₁ :=
  fun p' q hc D hnot => MetricCutCapEvent.htrans_event_CXHT hc (htube p' q hc) D hε hη₁ hη hsmall
    hC1₁ hC2₁ hC1f hC2f hm hm' h1 h2 hnot

end ObservedHistory

theorem htrans_of_transfers_CXHT {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 C1f C2f m η₁ C1₁ C2₁ : ℝ} {kk : ℕ}
    (hε : 0 < ε) (hη₁ : 0 < η₁) (hη : 13000 * η₁ ≤ neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ backgroundJetSmallness ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (hC1f : max C1₁ 9 + Real.sqrt C2₁ ≤ C1f) (hC2f : 1200 * C2₁ ≤ C2f) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁)) (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2)
    (htube : ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale_P6N cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q → ∀ j,
        Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale_P6N cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q →
        ∀ D : (H.event i).BufferedFootprintData_P6ST2 p' q ε C1f C2f m kk,
        (¬ ∃ W : SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 q,
          W.capTubeHasNeckChart ε) →
        ∃ᶠ n in atTop, ¬ ∃ W : SpatialCanonicalWitness
          ((H.event i).incoming.flow.base.metric (D.v n)) η₁ C1₁ C2₁ p', W.capTubeHasNeckChart η₁ :=
  fun nn cc hcc i =>
    ObservedHistory.htrans_history_CXHT _ i hε hη₁ hη hsmall hC1₁ hC2₁ hC1f hC2f hm hm' h1 h2
      (htube nn cc hcc i)

end DifferentialGeometry.RicciFlow.Surgery.Topology
