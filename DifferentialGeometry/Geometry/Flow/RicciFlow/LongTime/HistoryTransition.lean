module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Local.HistoryRescale.Defs
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventTransition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.RawSurgery

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.htrans_history (H : EventData.ObservedHistory.{u}) (i : Fin H.eventCount)
    {ε C1 C2 C1f C2f m η₁ C1₁ C2₁ : ℝ} {kk : ℕ} (hε : 0 < ε) (hη₁ : 0 < η₁)
    (hη : 13000 * η₁ ≤ Geometry.Neck.neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (hC1f : max C1₁ 9 + Real.sqrt C2₁ ≤ C1f) (hC2f : 1200 * C2₁ ≤ C2f) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁)) (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2)
    (htube : ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
      (H.event i).RegularCrossing p' q → ∀ j,
      Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (p' : (H.stage i.castSucc).Carrier) (q : (H.stage i.succ).Carrier),
      (H.event i).RegularCrossing p' q →
      ∀ D : (H.event i).BufferedFootprintData p' q ε C1f C2f m kk,
      (¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 q,
        W.capTubeHasNeckChart ε) →
      ∃ᶠ n in atTop, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
        ((H.event i).incoming.flow.metric (D.v n)) η₁ C1₁ C2₁ p', W.capTubeHasNeckChart η₁ :=
  fun p' q hc D hnot => EventData.MetricCutCapEvent.htrans_event hc (htube p' q hc) D hε hη₁ hη hsmall
    hC1₁ hC2₁ hC1f hC2f hm hm' h1 h2 hnot

end ObservedHistory

theorem htrans_of_transfers {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 C1f C2f m η₁ C1₁ C2₁ : ℝ} {kk : ℕ}
    (hε : 0 < ε) (hη₁ : 0 < η₁) (hη : 13000 * η₁ ≤ Geometry.Neck.neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (hC1f : max C1₁ 9 + Real.sqrt C2₁ ≤ C1f) (hC2f : 1200 * C2₁ ≤ C2f) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁)) (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2)
    (htube : ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q → ∀ j,
        Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q →
        ∀ D : (H.event i).BufferedFootprintData p' q ε C1f C2f m kk,
        (¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 q,
          W.capTubeHasNeckChart ε) →
        ∃ᶠ n in atTop, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((H.event i).incoming.flow.metric (D.v n)) η₁ C1₁ C2₁ p', W.capTubeHasNeckChart η₁ :=
  fun nn cc hcc i =>
    EventData.ObservedHistory.htrans_history _ i hε hη₁ hη hsmall hC1₁ hC2₁ hC1f hC2f hm hm' h1 h2
      (htube nn cc hcc i)

end DifferentialGeometry.RicciFlow.LongTime
