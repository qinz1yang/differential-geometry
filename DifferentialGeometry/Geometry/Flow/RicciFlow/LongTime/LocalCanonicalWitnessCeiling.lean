module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CeilingDomination
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalCanonicalWitness

@[expose] public section

open DifferentialGeometry.CheegerGromovCompactness

open DifferentialGeometry.Analysis.Calculus

set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn (SpatialCanonicalWitness)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta)

theorem hlocH_dom_ceiling (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) :
    2 * (max (LongTime.p6CoarseC.{u} (LongTime.p6FineEta Γ.epsilon)) 9 +
        Real.sqrt (LongTime.p6CoarseC.{u} (LongTime.p6FineEta Γ.epsilon))) ≤
      DifferentialGeometry.RicciFlow.LongTime.firstClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.firstStandardAdditionalCeiling.{u} Γ ∧
    1200000 * LongTime.p6CoarseC.{u} (LongTime.p6FineEta Γ.epsilon) ≤
      DifferentialGeometry.RicciFlow.LongTime.secondClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.secondStandardAdditionalCeiling.{u} Γ := by
  have hc := DifferentialGeometry.RicciFlow.LongTime.coarseFine_le_fineC.{u} Γ.epsilon
  have hm := max_le_max hc (le_refl (9 : ℝ))
  have hs := Real.sqrt_le_sqrt hc
  refine ⟨le_trans ?_ (DifferentialGeometry.RicciFlow.LongTime.two_mul_max_smallEtaCeiling_add_sqrt_le_firstClosedTermCeiling.{u} Γ),
    le_trans ?_ (DifferentialGeometry.RicciFlow.LongTime.mul1200k_fineC_le.{u} Γ)⟩
  · linarith
  · linarith

theorem hlocH {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) {ε C1 C2 : ℝ} {Ctime : ℝ≥0} (hε0 : 0 < ε)
    (hε : ε < 1 / 11)
    (hdomL : 2 * (max (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε)) 9 +
        Real.sqrt (LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε))) ≤ C1 ∧
      1200000 * LongTime.p6CoarseC.{u} (LongTime.p6FineEta ε) ≤ C2) :
    let ηf : ℝ := LongTime.p6FineEta ε
    let Cf : ℝ := LongTime.p6CoarseC.{u} ηf
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (Tn aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (pT : (H.stageAt Tn).Carrier)
        (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
          (H.activeStage_mono haT) pT)
        (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
        (y : (H.stageAt σ).Carrier),
        H.time (Fin.last H.eventCount) < H.horizon → (σ : ℝ) = H.horizon → aSeed < σ →
        0 < metricScalarAt (H.stageMetric (H.activeStage σ) σ) y →
        ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y →
        ∀ L : ℝ, 0 < L →
        LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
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
  exact hlocH_of_transfers F hε0 hε (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le ε)
    (DifferentialGeometry.RicciFlow.LongTime.smallEta_le_backgroundJetSmallness ε) hdomL.1 hdomL.2

theorem hlocH_ceiling {P : OrientedThreeStage.{u}} {g : P.Metric}
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (Γ : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants) {Ctime : ℝ≥0} :
    let ε : ℝ := Γ.epsilon
    let C1 : ℝ := DifferentialGeometry.RicciFlow.LongTime.firstClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.firstStandardAdditionalCeiling.{u} Γ
    let C2 : ℝ := DifferentialGeometry.RicciFlow.LongTime.secondClosedTermCeiling.{u} DifferentialGeometry.RicciFlow.LongTime.secondStandardAdditionalCeiling.{u} Γ
    let ηf : ℝ := LongTime.p6FineEta ε
    let Cf : ℝ := LongTime.p6CoarseC.{u} ηf
    ∀ (nn : ℕ) (cc : ℝ) (hcc : 0 < cc),
      let H : ObservedHistory.{u} := ((F.tower.history nn).rescale cc hcc).toHistory
      ∀ (Tn aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ Tn) (pT : (H.stageAt Tn).Carrier)
        (seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage Tn)
          (H.activeStage_mono haT) pT)
        (σ : Icc (0 : ℝ) H.horizon) (hsT : σ ≤ Tn) (has : aSeed ≤ σ)
        (y : (H.stageAt σ).Carrier),
        H.time (Fin.last H.eventCount) < H.horizon → (σ : ℝ) = H.horizon → aSeed < σ →
        0 < metricScalarAt (H.stageMetric (H.activeStage σ) σ) y →
        ¬ H.HasSpatialCanonicalTimeControl ε C1 C2 Ctime σ y →
        ∀ L : ℝ, 0 < L →
        LeftLocalizedBadAt (fun t : Icc (0 : ℝ) H.horizon => (t : ℝ))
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
  exact hlocH (Ctime := Ctime) F (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.epsilon_mem Γ).2 (hlocH_dom_ceiling.{u} Γ)

end DifferentialGeometry.RicciFlow.Surgery.Topology
