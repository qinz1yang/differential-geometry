module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CeilingDomination
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalCanonicalWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HistoryTransition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

@[expose] public section


open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery

universe u

def htransMBad (Γ : ClosedBirthConstants) : ℝ :=
  min (1 / 20) (1 / (10 * p6BadC.{u} Γ * Real.sqrt (p6BadC.{u} Γ)))

theorem htransMBad_pos (Γ : ClosedBirthConstants) : 0 < htransMBad.{u} Γ := by
  have h1 := ((DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_first_ceiling.{u} Γ).trans (firstCeiling_le_badPointConstant Γ))
  have hs : 0 < Real.sqrt (p6BadC.{u} Γ) := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < 10 * p6BadC.{u} Γ * Real.sqrt (p6BadC.{u} Γ) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hs
  exact lt_min (by norm_num) (one_div_pos.mpr hc)

theorem htrans_bad (Γ : ClosedBirthConstants) {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {kk : ℕ}
    (htube : ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q → ∀ j,
        Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q →
        ∀ D : (H.event i).BufferedFootprintData p' q Γ.epsilon
          (max (p6BadC.{u} Γ) 9 + Real.sqrt (p6BadC.{u} Γ))
          (1200 * p6BadC.{u} Γ) (htransMBad.{u} Γ) kk,
        (¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness (H.event i).outputMetric Γ.epsilon
            (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ) (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) q,
          W.capTubeHasNeckChart Γ.epsilon) →
        ∃ᶠ n in atTop, ¬ ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness
          ((H.event i).incoming.flow.metric (D.v n)) (p6FineEta Γ.epsilon)
          (p6BadC.{u} Γ) (p6BadC.{u} Γ) p',
          W.capTubeHasNeckChart (p6FineEta Γ.epsilon) :=
  htrans_of_transfers (F := F) (kk := kk) Γ.epsilon_pos
    (p6FineEta_pos Γ.epsilon_pos) (thirteenK_mul_fineEta_le Γ.epsilon)
    (smallEta_le_backgroundJetSmallness Γ.epsilon) (((DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_first_ceiling.{u} Γ).trans (firstCeiling_le_badPointConstant Γ))) (((DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_first_ceiling.{u} Γ).trans (firstCeiling_le_badPointConstant Γ)))
    le_rfl le_rfl (min_le_left _ _) (min_le_right _ _) (hdomL_bad.{u} Γ).1
    (by linarith [(hdomL_bad.{u} Γ).2]) htube

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta)

theorem hlocH_bad {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) {Ctime : ℝ≥0} :
    let ε : ℝ := Γ.epsilon
    let C1 : ℝ := DifferentialGeometry.RicciFlow.LongTime.firstClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.firstStandardAdditionalCeiling.{u} Γ
    let C2 : ℝ := DifferentialGeometry.RicciFlow.LongTime.secondClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.secondStandardAdditionalCeiling.{u} Γ
    let ηf : ℝ := LongTime.p6FineEta ε
    let cb : ℝ := DifferentialGeometry.RicciFlow.LongTime.p6BadC.{u} Γ
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : EventData.ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (Tn aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (pT : (H.stageAt Tn).Carrier)
        (seedTrace : Surgery.Topology.BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
          (H.activeStage_mono haT) pT)
        (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
        (y : (H.stageAt σ).Carrier),
        H.time (Fin.last H.eventCount) < H.horizon → (σ : ℝ) = H.horizon → aSeed < σ →
        0 < metricScalarAt (H.stageMetric (H.activeStage σ) σ) y →
        ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y →
        ∀ L : ℝ, 0 < L →
        LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
          (fun t z => ¬ ∃ W : SpatialCanonicalWitness (H.stageMetric (H.activeStage t) t)
            ηf cb cb z, W.capTubeHasNeckChart ηf)
          (fun t z => metricScalarAt (H.stageMetric (H.activeStage t) t) z)
          (fun t z => if h : aSeed ≤ t ∧ t ≤ Tn then
            riemannianEDistOf (H.stageMetric (H.activeStage t) t)
              (seedTrace.point (H.activeStage t) (H.activeStage_mono h.1)
                (H.activeStage_mono h.2)) z
            else 0)
          σ (metricScalarAt (H.stageMetric (H.activeStage σ) σ) y) L
          (riemannianEDistOf (H.stageMetric (H.activeStage σ) σ)
            (seedTrace.point (H.activeStage σ) (H.activeStage_mono has)
              (H.activeStage_mono hsT)) y) := by
  intro ε C1 C2 ηf cb
  exact hlocH_of_transfers (Ctime := Ctime) F (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem Γ).2 (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le ε)
    (DifferentialGeometry.RicciFlow.LongTime.smallEta_le_backgroundJetSmallness ε) (DifferentialGeometry.RicciFlow.LongTime.hdomL_bad.{u} Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.hdomL_bad.{u} Γ).2

namespace ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

end ObservedHistory

end DifferentialGeometry.RicciFlow.LongTime
