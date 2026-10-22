import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HlocHProducerP6LH
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6CeilingDomC11CL2

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC_C11GT6 p6FineEta_C11GT6)

theorem hlocH_dom_ceiling_P6LH (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    2 * (max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon)) 9 +
        Real.sqrt (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon))) ≤
      DifferentialGeometry.RicciFlow.LongTime.C1P6_C11GT6.{u} DifferentialGeometry.RicciFlow.LongTime.p6X1std_C11GT6.{u} Γ ∧
    1200000 * p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤
      DifferentialGeometry.RicciFlow.LongTime.C2P6_C11GT6.{u} DifferentialGeometry.RicciFlow.LongTime.p6X2std_C11GT6.{u} Γ := by
  have hc := DifferentialGeometry.RicciFlow.LongTime.coarseFine_le_fineC_C11CL3.{u} Γ.epsilon
  have hm := max_le_max hc (le_refl (9 : ℝ))
  have hs := Real.sqrt_le_sqrt hc
  refine ⟨le_trans ?_ (DifferentialGeometry.RicciFlow.LongTime.two_mul_fineCX_le_C1P6_C11CL3.{u} Γ),
    le_trans ?_ (DifferentialGeometry.RicciFlow.LongTime.mul1200k_fineC_le_C2P6_C11CL3.{u} Γ)⟩
  · linarith
  · linarith

theorem hlocH_D15_P6LH {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0} (hε0 : 0 < ε)
    (hε : ε < 1 / 11)
    (hdomL : 2 * (max (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 ε)) 9 +
        Real.sqrt (p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 ε))) ≤ C1 ∧
      1200000 * p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 ε) ≤ C2) :
    let ηf : ℝ := p6FineEta_C11GT6 ε
    let Cf : ℝ := p6CoarseC_C11GT6.{u} ηf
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
            ηf Cf Cf z, W.capTubeHasNeckChart ηf)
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
  intro ηf Cf
  exact hlocH_of_transfers_P6LH F hε0 hε (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le_C11CL3 ε)
    (DifferentialGeometry.RicciFlow.LongTime.fineEta_le_bJS_C11CL3 ε) hdomL.1 hdomL.2

theorem hlocH_ceiling_P6LH {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) {Ctime : ℝ≥0} :
    let ε : ℝ := Γ.epsilon
    let C1 : ℝ := DifferentialGeometry.RicciFlow.LongTime.C1P6_C11GT6.{u} DifferentialGeometry.RicciFlow.LongTime.p6X1std_C11GT6.{u} Γ
    let C2 : ℝ := DifferentialGeometry.RicciFlow.LongTime.C2P6_C11GT6.{u} DifferentialGeometry.RicciFlow.LongTime.p6X2std_C11GT6.{u} Γ
    let ηf : ℝ := p6FineEta_C11GT6 ε
    let Cf : ℝ := p6CoarseC_C11GT6.{u} ηf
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
            ηf Cf Cf z, W.capTubeHasNeckChart ηf)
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
  intro ε C1 C2 ηf Cf
  exact hlocH_D15_P6LH (Ctime := Ctime) F (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem_C11GT6 Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem_C11GT6 Γ).2 (hlocH_dom_ceiling_P6LH.{u} Γ)

end DifferentialGeometry.RicciFlow.Surgery.Topology
