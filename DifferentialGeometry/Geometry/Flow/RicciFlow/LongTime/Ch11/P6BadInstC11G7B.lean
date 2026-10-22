import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6OuterTwoLevelC11G7B
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HtransHistoryCXHT
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HlocHProducerP6LH
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilingDomC11CL2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HbdLateP6HB4

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery

universe u

def htransMBad_C11G7B (Γ : ClosedBirthConstants) : ℝ :=
  min (1 / 20) (1 / (10 * p6BadC_C11G2.{u} Γ * Real.sqrt (p6BadC_C11G2.{u} Γ)))

theorem htransMBad_pos_C11G7B (Γ : ClosedBirthConstants) : 0 < htransMBad_C11G7B.{u} Γ := by
  have h1 := one_le_p6BadC_C11G7B.{u} Γ
  have hs : 0 < Real.sqrt (p6BadC_C11G2.{u} Γ) := Real.sqrt_pos.mpr (by linarith)
  have hc : 0 < 10 * p6BadC_C11G2.{u} Γ * Real.sqrt (p6BadC_C11G2.{u} Γ) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hs
  exact lt_min (by norm_num) (one_div_pos.mpr hc)

theorem htrans_bad_C11G7B (Γ : ClosedBirthConstants) {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {kk : ℕ}
    (htube : ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale_P6N cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q → ∀ j,
        Disjoint (connectedComponent p') (Set.range ((H.event i).transition.trace.tubes.tube j))) :
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale_P6N cc hcc).toHistory
      ∀ (i : Fin H.eventCount) (p' : (H.stage i.castSucc).Carrier)
        (q : (H.stage i.succ).Carrier), (H.event i).RegularCrossing p' q →
        ∀ D : (H.event i).BufferedFootprintData_P6ST2 p' q Γ.epsilon
          (max (p6BadC_C11G2.{u} Γ) 9 + Real.sqrt (p6BadC_C11G2.{u} Γ))
          (1200 * p6BadC_C11G2.{u} Γ) (htransMBad_C11G7B.{u} Γ) kk,
        (¬ ∃ W : SpatialCanonicalWitness (H.event i).outputMetric Γ.epsilon
            (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ) (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ) q,
          W.capTubeHasNeckChart Γ.epsilon) →
        ∃ᶠ n in atTop, ¬ ∃ W : SpatialCanonicalWitness
          ((H.event i).incoming.flow.base.metric (D.v n)) (p6FineEta_C11GT6 Γ.epsilon)
          (p6BadC_C11G2.{u} Γ) (p6BadC_C11G2.{u} Γ) p',
          W.capTubeHasNeckChart (p6FineEta_C11GT6 Γ.epsilon) :=
  htrans_of_transfers_CXHT (F := F) (kk := kk) Γ.epsilon_pos
    (p6FineEta_pos_C11GT6 Γ.epsilon_pos) (thirteenK_mul_fineEta_le_C11CL3 Γ.epsilon)
    (fineEta_le_bJS_C11CL3 Γ.epsilon) (one_le_p6BadC_C11G7B.{u} Γ) (one_le_p6BadC_C11G7B.{u} Γ)
    le_rfl le_rfl (min_le_left _ _) (min_le_right _ _) (hdomL_bad_C11G7B.{u} Γ).1
    (by linarith [(hdomL_bad_C11G7B.{u} Γ).2]) htube

end DifferentialGeometry.RicciFlow.LongTime

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC_C11GT6 p6FineEta_C11GT6)

theorem hlocH_bad_C11G7B {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) {Ctime : ℝ≥0} :
    let ε : ℝ := Γ.epsilon
    let C1 : ℝ := DifferentialGeometry.RicciFlow.LongTime.C1P6_C11GT6.{u} DifferentialGeometry.RicciFlow.LongTime.p6X1std_C11GT6.{u} Γ
    let C2 : ℝ := DifferentialGeometry.RicciFlow.LongTime.C2P6_C11GT6.{u} DifferentialGeometry.RicciFlow.LongTime.p6X2std_C11GT6.{u} Γ
    let ηf : ℝ := p6FineEta_C11GT6 ε
    let cb : ℝ := DifferentialGeometry.RicciFlow.LongTime.p6BadC_C11G2.{u} Γ
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale_P6N cc hcc).toHistory
      ∀ (Tn aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (pT : (H.stageAt Tn).Carrier)
        (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
          (H.activeStage_mono haT) pT)
        (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
        (y : (H.stageAt σ).Carrier),
        H.time (Fin.last H.eventCount) < H.horizon → (σ : ℝ) = H.horizon → aSeed < σ →
        0 < metricScalarAt (H.stageMetric (H.activeStage σ) σ) y →
        ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y →
        ∀ L : ℝ, 0 < L →
        LeftLocalizedBadAt_CXST (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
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
  exact hlocH_of_transfers_P6LH (Ctime := Ctime) F (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem_C11GT6 Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem_C11GT6 Γ).2 (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le_C11CL3 ε)
    (DifferentialGeometry.RicciFlow.LongTime.fineEta_le_bJS_C11CL3 ε) (DifferentialGeometry.RicciFlow.LongTime.hdomL_bad_C11G7B.{u} Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.hdomL_bad_C11G7B.{u} Γ).2

namespace ObservedHistory

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
