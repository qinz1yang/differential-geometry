module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutTubeObstruction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryTransition

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u


theorem not_forall_connectedComponent_disjoint_tube_of_cutTube {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} (nn : ℕ) (cc : ℝ) (hcc : 0 < cc) {H : EventData.ObservedHistory.{u}}
    (hH : ((F.tower.history nn).rescale cc hcc).toHistory = H) (i : Fin H.eventCount)
    {pp : Surgery.Topology.CutoffParameters} (Rc : Surgery.Topology.GeometricCutoffRecord H i pp)
    (hcut : Nonempty (H.event i).transition.trace.tubes.Index)
    (hPC : ∀ x : (H.event i).incoming.terminalRegularOpen,
      x.1 ∈ (H.event i).transition.trace.tubes.core →
      metricScalarAt (H.event i).terminal.metric x ≤
        ((pp.protectedRadius (H.time i.succ)) ^ 2)⁻¹ →
      x.1 ∈ interior (Subtype.val '' (H.event i).transition.trace.retainedCore) →
      ∃ q, (H.event i).RegularCrossing x.1 q) :
    ¬ (∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q → ∀ j,
        Disjoint (connectedComponent p')
          (Set.range ((H.event i).transition.trace.tubes.tube j))) := by
  intro htube
  subst hH
  obtain ⟨α⟩ := hcut
  exact ((Rc.cutTubeDisjoint_iff_noCut hPC).mp (htube nn cc hcc i)).false α

theorem eventually_no_capTubeNeckChart_of_noCutTube {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ε C1 C2 C1f C2f m η₁ C1₁ C2₁ : ℝ} {kk : ℕ}
    (hε : 0 < ε) (hη₁ : 0 < η₁) (hη : 13000 * η₁ ≤ Geometry.Neck.neckModelTolerance (ε / 2))
    (hsmall : η₁ ≤ Geometry.Metric.backgroundJetSmallness DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace ⌈ε⁻¹⌉₊) (hC1₁ : 1 ≤ C1₁) (hC2₁ : 1 ≤ C2₁)
    (hC1f : max C1₁ 9 + Real.sqrt C2₁ ≤ C1f) (hC2f : 1200 * C2₁ ≤ C2f) (hm : m ≤ 1 / 20)
    (hm' : m ≤ 1 / (10 * C1₁ * Real.sqrt C2₁)) (h1 : 2 * C1f ≤ C1) (h2 : 1000 * C2f ≤ C2)
    (hnoCut : ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ i : Fin H.eventCount, IsEmpty (H.event i).transition.trace.tubes.Index) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q →
        ∀ D : (H.event i).BufferedFootprintData p' q ε C1f C2f m kk,
        (¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric ε C1 C2 q,
          W.capTubeHasNeckChart ε) →
        ∃ᶠ n in atTop, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((H.event i).incoming.flow.metric (D.v n)) η₁ C1₁ C2₁ p', W.capTubeHasNeckChart η₁ :=
  htrans_of_transfers (F := F) hε hη₁ hη hsmall hC1₁ hC2₁ hC1f hC2f hm hm' h1 h2
    (fun nn cc hcc i _ _ _ j => ((hnoCut nn cc hcc i).false j).elim)

end DifferentialGeometry.RicciFlow.LongTime
