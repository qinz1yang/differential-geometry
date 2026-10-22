import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6GapProdFinalJ6W
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HPB3TruncKCCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HcapWLStdCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HcenCompatCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResEngMJ
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResJFConj2FS
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResThMJ
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HrestGateLocKCKFPHCTCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HscaleSepActualCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HstayEnvFullSlotsCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HstayGuardedFootHCT
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J11FHgapJ6W
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J11HgapDrvCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6J11HgapDrvJ11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6KernelCttV11
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6NonCWPCH2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6ParamCompatTwoP6SS
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SelectorCompatW9S
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SmallDeltaRecordsP6HD

set_option autoImplicit false

noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC_C11GT6 p6FineEta_C11GT6 p6FineEta_pos_C11GT6 epsW_CXOU2)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower_C11W capWindowRadius_C11E FineOf_C11G2 BudgetCertificate_C11GT2
  SameConstructionRetentionSupplyPlus_C11GT6 chainDiagonal_C11A C1P6_C11GT6 C2P6_C11GT6
  p6X1HN_CH2 p6X2HN_CH2 p6CtimeHN_CH2 p6BadCH2_CH2 htransMBadHN_CH2)
namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseCH2_CH2 one_le_p6CoarseCH2_CH2 p6CoarseC_le_p6CoarseCH2_CH2)

theorem hP6bTwoLevelTimeCollar_of_slots_v7_loc_v11fin2_hcap_hcol_FS
    (P : OrientedThreeStage.{u}) (g : P.Metric)
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hεP6 : ∀ Γ Γf, 0 < εP6 Γ Γf)
    (Cgsel : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hCg4 : ∀ Γ Γf, 4 ≤ Cgsel Γ Γf)
    (hresJF :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
      Γ.epsilon ≤ εStrong_C12X.{u} → Γ.epsilon ≤ epsW_CXOU2.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve),
      (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus_C11GT6 T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = C1P6_C11GT6.{u} p6X1HN_CH2.{u} Γ →
      C2 = C2P6_C11GT6.{u} p6X2HN_CH2.{u} Γ →
      Ctime = p6CtimeHN_CH2.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      HgwResJFE_Conj2_FS F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (hresJF8 :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
      Γ.epsilon ≤ εStrong_C12X.{u} → Γ.epsilon ≤ epsW_CXOU2.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve),
      (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus_C11GT6 T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = C1P6_C11GT6.{u} p6X1HN_CH2.{u} Γ →
      C2 = C2P6_C11GT6.{u} p6X2HN_CH2.{u} Γ →
      Ctime = p6CtimeHN_CH2.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      HgwResJF8E_Conj2_CH2_FS F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (hinit :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
      Γ.epsilon ≤ εStrong_C12X.{u} → Γ.epsilon ≤ epsW_CXOU2.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve),
      (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus_C11GT6 T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x,
        InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hrecT :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
      Γ.epsilon ≤ εStrong_C12X.{u} → Γ.epsilon ≤ epsW_CXOU2.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve),
      (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus_C11GT6 T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ pF : CutoffParameters,
        Nonempty (∀ i, GeometricCutoffRecord (F.tower.history n).toHistory i pF))
    (hdistLA :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
      Γ.epsilon ≤ εStrong_C12X.{u} → Γ.epsilon ≤ epsW_CXOU2.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve),
      (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus_C11GT6 T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      DifferentialGeometry.RicciFlow.LongTime.collarAdmitsAllOrders_C11E.{u} pB.fixed.collarLength pB.fixed.collar_pos →
      ∀ {ε C1 C2 : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = C1P6_C11GT6.{u} p6X1HN_CH2.{u} Γ →
      C2 = C2P6_C11GT6.{u} p6X2HN_CH2.{u} Γ →
      Ctime = p6CtimeHN_CH2.{u} Γ →
      ∀ Aseed : ℝ, 1 < Aseed →
        ∀ (T r : ℝ), 0 < T → 0 < r →
        ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
          let Kh : ℕ → ObservedHistory.{u} := fun k =>
            ((F.tower.history (ind k)).rescale_P6N (c k) (hc k)).toHistory
          ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
            (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
          ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
            (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
            (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
            (∀ k, ENNReal.ofReal (Aseed⁻¹ * 1 ^ 3) ≤
              riemannianVolumeMeasure ThreeModel ((Kh k).stageAt (Tn k)).Carrier
                ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                (riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                  (pT k) 1)) →
            (∀ k, 2 < (Tn k : ℝ)) →
            (∀ k (w : ℝ), (Tn k : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn k : ℝ) →
              q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k) ≤ 1) →
          ∀ (seedTrace : ∀ k, BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
              ((Kh k).activeStage (Tn k)) ((Kh k).activeStage_mono (haT k)) (pT k))
            (σ : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (y : ∀ k, ((Kh k).stageAt (σ k)).Carrier)
            (R : ℕ → ℝ) (hsT : ∀ k, σ k ≤ Tn k) (has : ∀ k, aSeed k ≤ σ k) (L : ℕ → ℝ),
            (∀ k, R k =
              metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k)) (y k)) →
            (∀ k, 0 < R k) → (∀ k : ℕ, (k : ℝ) + 1 ≤ R k) →
            Tendsto L atTop atTop →
            (∀ k, ¬ (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime (σ k) (y k)) →
            (∀ k, ∀ (v : Icc (0 : ℝ) (Kh k).horizon) (hav : aSeed k ≤ v) (hvs : v ≤ σ k),
              (σ k : ℝ) - L k ^ (2 : ℕ) / R k ≤ (v : ℝ) →
              ∀ z : ((Kh k).stageAt v).Carrier,
                riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage v) v)
                    ((seedTrace k).point ((Kh k).activeStage v) ((Kh k).activeStage_mono hav)
                      ((Kh k).activeStage_mono (hvs.trans (hsT k)))) z ≤
                  riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                      ((seedTrace k).point ((Kh k).activeStage (σ k))
                        ((Kh k).activeStage_mono (has k)) ((Kh k).activeStage_mono (hsT k))) (y k) +
                    ENNReal.ofReal (L k / Real.sqrt (R k)) →
                4 * R k ≤ metricScalarAt ((Kh k).stageMetric ((Kh k).activeStage v) v) z →
                (Kh k).HasSpatialCanonicalTimeControl ε C1 C2 Ctime v z) →
            (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (aSeed k : ℝ) ≤ σ k - T / R k) →
            (∀ T : ℝ, 0 < T → ∀ᶠ k in atTop, (Tn k : ℝ) - 1 ^ (2 : ℕ) / 2 ≤ (σ k : ℝ) - T / R k) →
            Tendsto (fun k => R k * ((σ k : ℝ) - ((Tn k : ℝ) - 1 ^ (2 : ℕ) / 2))) atTop atTop →
            Tendsto (fun k => 1 / 200 * Real.sqrt (R k)) atTop atTop →
            (∀ᶠ k in atTop,
              riemannianEDistOf ((Kh k).stageMetric ((Kh k).activeStage (σ k)) (σ k))
                  ((seedTrace k).point ((Kh k).activeStage (σ k)) ((Kh k).activeStage_mono (has k))
                    ((Kh k).activeStage_mono (hsT k))) (y k) +
                ENNReal.ofReal ((L k + 1) / Real.sqrt (R k)) ≤ ENNReal.ofReal ((Aseed + 3) * 1)) →
            (∀ k, R k ≤ ((q.rescale_P6N (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
          ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
            (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
            ((Kh k).event (i k)).RegularCrossing p' q →
            ∀ (h1 : (Kh k).activeStage (aSeed k) ≤ (i k).castSucc)
              (h2 : (i k).castSucc ≤ (Kh k).activeStage (Tn k)),
            ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ, ∀ τ : ℝ,
              t - T / R k ≤ τ → τ ≤ t → (Kh k).time (i k).castSucc < τ →
              ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.base.metric t) p'
                  (r / Real.sqrt (R k)),
                riemannianEDistOf (((Kh k).event (i k)).incoming.flow.base.metric τ)
                    ((seedTrace k).point (i k).castSucc h1 h2) z ≤
                  riemannianEDistOf (((Kh k).event (i k)).incoming.flow.base.metric t)
                    ((seedTrace k).point (i k).castSucc h1 h2) z + ENNReal.ofReal 1) :
  ∃ εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ,
    (∀ Γ Γf, 0 < εP6 Γ Γf) ∧
    ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
    Γ.epsilon ≤ εStrong_C12X.{u} → Γ.epsilon ≤ epsW_CXOU2.{u} → ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
      (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve),
    (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j (T.block j) (T.lookahead j)
      (T.request j)) →
    SameConstructionRetentionSupplyPlus_C11GT6 T →
    ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) →
    DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply_C11E F q →
    (∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
        (T.lookahead j).rNext) →
    pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder → collarAdmitsAllOrders_C11E.{u} pB.fixed.collarLength pB.fixed.collar_pos →
    CanonicalLateTimeCore_P6X F Γ.epsilon (C1P6_C11GT6.{u} p6X1HN_CH2.{u} Γ)
      (C2P6_C11GT6.{u} p6X2HN_CH2.{u} Γ) (p6CtimeHN_CH2.{u} Γ) := by
  refine ⟨fun Γ Γf => min (εP6 Γ Γf) (min DifferentialGeometry.RicciFlow.LongTime.εProf_C11E.{u}
        (DifferentialGeometry.RicciFlow.LongTime.epsilon0_C11FR Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1_C11KD Γf)
          (DifferentialGeometry.RicciFlow.LongTime.chainC2_C11KD Γf) P)),
    fun Γ Γf => lt_min (hεP6 Γ Γf) (lt_min DifferentialGeometry.RicciFlow.LongTime.εProf_pos_C11E.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0_pos_C11FR.{u} _ _ _ _)), ?_⟩
  intro pB Γ Γf hfine hs hW Cdist εReserve T hcert hS F _q hF _hq _hLate hcap hacc₂ hrad hord hcol
  let C1 : ℝ := C1P6_C11GT6.{u} p6X1HN_CH2.{u} Γ
  let C2 : ℝ := C2P6_C11GT6.{u} p6X2HN_CH2.{u} Γ
  let Ct : ℝ≥0 := p6CtimeHN_CH2.{u} Γ
  have hacc' : pB.modelAccuracy ≤ min (εP6 Γ Γf) (min DifferentialGeometry.RicciFlow.LongTime.εProf_C11E.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0_C11FR Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1_C11KD Γf)
        (DifferentialGeometry.RicciFlow.LongTime.chainC2_C11KD Γf) P)) := hacc₂
  have hacc : pB.modelAccuracy ≤ εP6 Γ Γf := hacc'.trans (min_le_left _ _)
  obtain ⟨-, hε11, -, hεX, hεN, hεc⟩ := DifferentialGeometry.RicciFlow.LongTime.joint_gates_of_closedBirth_CXOU2.{u} hs hW
  obtain ⟨F₀, q, -, records, ⟨hF₀, hq, -⟩, -, -, ⟨-, -, hδ₀⟩, ⟨-, hrcs, -, hP5L₀⟩, -, hTD, -, -,
    hnom⟩ := id hS
  have hFF : F = F₀ := DifferentialGeometry.RicciFlow.LongTime.rawSurgery_eq_of_tower_eq_C11KW (hF.trans hF₀.symm)
  subst F₀
  have hmargin := @hmargin_slot_P6F5_CH2 P g εP6
  have hrecords := @hrecords_slot_P6NC_CH2 P g εP6
  have hderivL := @hderivLStar_slot_full_P6HS_CH2 P g εP6 Cgsel hCg4
  have hgradL := @hgradLStar_slot_full_P6HS_CH2 P g εP6 Cgsel hCg4
  have hscaleSep := @hscaleSep_slot_of_actualLate_S14CXW_CH2 P g εP6
  obtain ⟨_c₀w, -, Cbw, Rnw, ζw, δ₀w, m₀w, hCbw, hζw, hδ₀w, hRnw, hm₀w, hWr⟩ :=
    outerTwoLevelTime_KC_CH2.{u}
  obtain ⟨_c₀r, -, Cbr, Rnr, ζr, δ₀r, m₀r, hCbr, hζr, hδ₀r, hRnr, hm₀r, -, hB⟩ :=
    hrestP_of_jointPrefix_bad_coarse_gate_KC_KFP_HCT_CH2.{u}
  have hLate := hP5L₀
  have hOS := DifferentialGeometry.RicciFlow.LongTime.outerSupply_twoLevel_C11G2 hS hfine F q hF hq
    (le_refl (DifferentialGeometry.RicciFlow.Surgery.C1ceil_C11SC.{u} Γ)) (le_refl (DifferentialGeometry.RicciFlow.Surgery.C2ceil_C11SC.{u} Γ))
    (le_refl Γ.Ctime)
  have hp6bc := DifferentialGeometry.RicciFlow.LongTime.p6BadC_le_p6BadCH2_CH2.{u} Γ
  have hcan₁ := DifferentialGeometry.RicciFlow.LongTime.historyCanonicalSupply_mono_all_C11G2
    (DifferentialGeometry.RicciFlow.LongTime.hcan1_of_scrsPlus_fine_C11G2 hS hfine F q hF hq) le_rfl
    (DifferentialGeometry.RicciFlow.LongTime.p6FineEta_lt_eleventh_C11G2 Γ) hp6bc hp6bc
  obtain ⟨hcb, hL1, hL2, -⟩ := hrestP_bad_numerics_CH2.{u} Γ
    (C1 := C1) (C2 := C2)
    (Ctime := Ct) le_rfl le_rfl le_rfl
  have hdom := DifferentialGeometry.RicciFlow.LongTime.hdomL_badHN_CH2.{u} Γ
  have hc1 := DifferentialGeometry.RicciFlow.LongTime.one_le_p6BadCH2_CH2.{u} Γ
  let c1fHi : ℝ := max (p6BadCH2_CH2.{u} Γ) 9 + Real.sqrt (p6BadCH2_CH2.{u} Γ)
  let c2fHi : ℝ := 1200 * p6BadCH2_CH2.{u} Γ
  let kkHi : ℕ := max 2 ⌈Γ.epsilon⁻¹⌉₊
  have hC1f : 1 ≤ max (p6BadCH2_CH2.{u} Γ) 9 + Real.sqrt (p6BadCH2_CH2.{u} Γ) :=
    le_add_of_le_of_nonneg (le_trans (by norm_num) (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hC2f : 1 ≤ 1200 * p6BadCH2_CH2.{u} Γ := by linarith only [hc1]
  have hm1 : htransMBadHN_CH2.{u} Γ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hE := htransE_of_P5L_P6HD (F := F) (qc := q) (ε := Γ.epsilon)
    (C1 := C1) (C2 := C2)
    (Ctime := Ct)
    (C1f := c1fHi)
    (C2f := c2fHi) (m := htransMBadHN_CH2.{u} Γ)
    (η₁ := p6FineEta_C11GT6 Γ.epsilon) (C1₁ := p6BadCH2_CH2.{u} Γ) (C2₁ := p6BadCH2_CH2.{u} Γ)
    (kk := kkHi) hP5L₀ hδ₀ Γ.epsilon_pos (p6FineEta_pos_C11GT6 Γ.epsilon_pos)
    (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le_C11CL3 Γ.epsilon)
    (DifferentialGeometry.RicciFlow.LongTime.fineEta_le_bJS_C11CL3 Γ.epsilon)
    hc1 hc1 le_rfl le_rfl (min_le_left _ _) (min_le_right _ _) hdom.1 (by linarith only [hdom.2])
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initialHI_P6WR F
  have hP3 : CollarWindowSupply_C11E.{u} pB := ⟨hcol, hrad⟩
  have hprof : ModelConstraintsSupply_C11E pB εProf_C11E.{u} := by
    refine ⟨hacc'.trans ((min_le_right _ _).trans (min_le_left _ _)), hord, ?_⟩
    have hte := StandardCap.transitionEnd_pos
    have hrad' := hrad
    unfold capWindowRadius_C11E at hrad'
    linarith only [hte, hrad']
  have hfresh := hfresh_of_certifiedTower_P6HA T hcert F hF q hq hP3 hprof
    (hacc'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δ₀w', hδ₀w', hlew, hδCw⟩ := kernelDelta_shrink_all_V11 hCbw hδ₀w
  obtain ⟨δ₀r', hδ₀r', hler, hδCr⟩ := kernelDelta_shrink_all_V11 hCbr hδ₀r
  have hpc : SurgeryParamCompat_P6PC q 2 :=
    paramCompat_q_of_requestCap_P6SS hq (fun j => by
      have h0 := hcap j
      have hr := (T.block j).radius_pos
      have hcp : 0 < (T.request j).accuracyCap := (T.ready j).2.cap_pos
      have hmul : 0 < (T.request j).accuracyCap * (T.block j).radius := mul_pos hcp hr
      have hge : 1 ≤ (3 : ℝ) ^ j + 1 := by
        have h3 : 0 < (3 : ℝ) ^ j := pow_pos (by norm_num) j
        linarith only [h3]
      have hmono : (T.request j).accuracyCap * (T.block j).radius ≤
          (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) :=
        le_mul_of_one_le_right (le_of_lt hmul) hge
      linarith only [h0, hmono])
  obtain ⟨ΘF, hΘF⟩ := hresJF hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  obtain ⟨ΘF8, hΘF8⟩ := hresJF8 hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord
    ha₀ hHI
  have hanti := hOS.1
  have hCtt : Γf.Ctime ≤ Ct :=
    (DifferentialGeometry.RicciFlow.LongTime.ctime_le_p6Ctime_of_fine_V11 hfine).trans
      (DifferentialGeometry.RicciFlow.LongTime.p6Ctime_le_p6CtimeHN_CH2.{u} Γ)
  have hC2pos : (0 : ℝ) ≤ C2 := by
    have h1 := DifferentialGeometry.RicciFlow.LongTime.one_le_p6BadCH2_CH2.{u} Γ
    have h2 : 1200000 * p6BadCH2_CH2.{u} Γ ≤ p6X2HN_CH2.{u} Γ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 := DifferentialGeometry.RicciFlow.LongTime.X_le_C2P6_C11GT6.{u} p6X2HN_CH2.{u} Γ
    linarith only [h1, h2, h3]
  have hfineR :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale
      := by
    intro D ζ m hζ
    obtain ⟨T₀', hT⟩ := hnom D ζ m hζ
    refine ⟨T₀', fun n => ?_⟩
    obtain ⟨p, -, -, -, -, hD, hζ', hm, rec', hlink, hrel⟩ := hT n
    exact ⟨p, hD, hζ', hm, rec', fun i hi b =>
      DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow_C11E _ (hlink i hi b),
      fun i hi b => (hrel i hi).2.2.2.2.1 b⟩
  have hderC := DifferentialGeometry.RicciFlow.LongTime.timeDerivativeSupply_congr_mono_CXOU hTD (fun _ _ => rfl) hCtt
  have hε11' : Γ.epsilon < 1 / 11 := hε11
  have hηpos : 0 < p6FineEta_C11GT6 Γ.epsilon := p6FineEta_pos_C11GT6 Γ.epsilon_pos
  have hη11 : p6FineEta_C11GT6 Γ.epsilon < 1 / 11 := DifferentialGeometry.RicciFlow.LongTime.p6FineEta_lt_eleventh_C11G2 Γ
  let ΘJ : ℕ → ℝ := thetaJ_MJ.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI Γ.epsilon_pos hε11'
    (Ct)
  let ΘJ8 : ℕ → ℝ := thetaJ_MJ.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI hηpos hη11
    (Ct)
  let ΘFF : ℕ → ℝ := thetaF_FS.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI Γ.epsilon_pos hε11'
    (Ct)
  let ΘFF8 : ℕ → ℝ := thetaF_FS.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI hηpos hη11
    (Ct)
  have hnd := DifferentialGeometry.RicciFlow.LongTime.hn_dominated_CH2.{u} Γ
  have hΘF4 := fun {T₀' : ℕ → ℝ} (h : ∀ n, ΘF n ≤ T₀' n)
      (hT₀δ' : ∀ (n : ℕ) (s : ℝ), T₀' n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
      (hTF : ∀ n, ΘFF n ≤ T₀' n)
      (hTr : ∀ n, recentThrN_HNS hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀' n)
      (hΛ : ∀ n, lateLambdaThr_P6HA q hδ₀ ≤ T₀' n) =>
    hgwResJFD_J6W_of_engine_FS (Qt := fun _ => (0 : ℝ)) Γ.epsilon_pos hε11' hεX hεN hεc
      hnd.1 hnd.2.1
      hnd.2.2 hC2pos hanti hderC hfresh records hrcs hδ₀
      hfineR ha₀ hHI hT₀δ' hTF hTr hΛ (hΘF rfl rfl rfl rfl rfl h)
  have hndF := DifferentialGeometry.RicciFlow.LongTime.hn_dominated_fine_CH2.{u} Γ
  have hΘF84 := fun {T₀' : ℕ → ℝ} (h : ∀ n, ΘF8 n ≤ T₀' n)
      (hT₀δ' : ∀ (n : ℕ) (s : ℝ), T₀' n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1))
      (hTF : ∀ n, ΘFF8 n ≤ T₀' n)
      (hTr : ∀ n, recentThrN_HNS hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀' n)
      (hΛ : ∀ n, lateLambdaThr_P6HA q hδ₀ ≤ T₀' n) =>
    hgwResJF8D_J6W_of_engine_CH2_FS (Qt := fun _ => (0 : ℝ)) Γ.epsilon_pos hεX hεN hεc hηpos hη11
      hndF.1
      hndF.2.1 hC2pos hanti hderC hfresh records hrcs
      hδ₀ hfineR ha₀ hHI hT₀δ' hTF hTr hΛ (hΘF8 rfl rfl rfl rfl rfl h)
  have hδT : ∀ n : ℕ, ∃ T : ℝ, ∀ s, T ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1) := fun n =>
    Filter.eventually_atTop.mp (hδ₀.eventually (ge_mem_nhds (by positivity)))
  obtain ⟨Tδ, hTδ⟩ : ∃ Tδ : ℕ → ℝ, ∀ (n : ℕ) (s : ℝ), Tδ n ≤ s →
      q.delta s ≤ 1 / ((n : ℝ) + 1) :=
    ⟨fun n => Classical.choose (hδT n), fun n s hs => Classical.choose_spec (hδT n) s hs⟩
  let rN : ℕ → ℝ := fun n => recentThrN_HNS hrcs (fun m : ℕ => (m : ℝ) + 1) n
  let fW : ℕ → ℝ := fun n => max (lateThrJ8_P6WR2 (fun n => Cbw Γf.Ctime n)
      (fun n => Rnw Γf.Ctime n) (fun n => ζw Γf.Ctime n) (fun n => δ₀w' Γf.Ctime n)
      (fun n => m₀w Γf.Ctime n) a₀ records hnom hδ₀ hanti n)
      (max (lateLambdaThr_P6HA q hδ₀) (recentThr_P6HGW hrcs n))
  let fR : ℕ → ℝ := fun n => max (lateThrJ8_P6WR2 (fun n => Cbr Γf.Ctime n)
      (fun n => Rnr Γf.Ctime n) (fun n => ζr Γf.Ctime n) (fun n => δ₀r' Γf.Ctime n)
      (fun n => m₀r Γf.Ctime n) a₀ records hnom hδ₀ hanti n)
      (max (lateLambdaThr_P6HA q hδ₀) (recentThr_P6HGW hrcs n))
  let fF : ℕ → ℝ := fun n => max (ΘF n) (max (lateThrJF_P6WR2 a₀ records hnom hδ₀ hanti n)
      (max (lateLambdaThr_P6HA q hδ₀) (recentThr_P6HGW hrcs n)))
  let fF8 : ℕ → ℝ := fun n => max (ΘF8 n) (max (lateThrJF_P6WR2 a₀ records hnom hδ₀ hanti n)
      (max (lateLambdaThr_P6HA q hδ₀) (recentThr_P6HGW hrcs n)))
  let fJ : ℕ → ℝ := fun n => max (Tδ n) (max (ΘJ n) (max (ΘJ8 n) (max (ΘFF n) (max (ΘFF8 n)
      (rN n)))))
  obtain ⟨T₀, hT₀m, hbw, hbr, hbF, hbF8, hbδ⟩ : ∃ T₀ : ℕ → ℝ, Monotone T₀ ∧
      (∀ n, fW n ≤ T₀ n) ∧ (∀ n, fR n ≤ T₀ n) ∧ (∀ n, fF n ≤ T₀ n) ∧ (∀ n, fF8 n ≤ T₀ n) ∧
      ∀ n, fJ n ≤ T₀ n := by
    have key := common_T₀_W9S fW fR fF (fun n => max (fF8 n) (fJ n))
    exact ⟨_, key.1, key.2.1, key.2.2.1, key.2.2.2.1,
      fun n => (le_max_left _ _).trans (key.2.2.2.2 n),
      fun n => (le_max_right _ _).trans (key.2.2.2.2 n)⟩
  have hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1) :=
    fun n s hs => hTδ n s (((le_max_left _ _).trans (hbδ n)).trans hs)
  have hbwJ : ∀ n, ΘJ n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbδ n))
  have hbrJ : ∀ n, ΘJ8 n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbδ n)))
  have hbFF : ∀ n, ΘFF n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (hbδ n))))
  have hbFF8 : ∀ n, ΘFF8 n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hbδ n)))))
  have hbRN : ∀ n, recentThrN_HNS hrcs (fun m : ℕ => (m : ℝ) + 1) n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (hbδ n)))))
  have hbwThr : ∀ n, lateThrJ8_P6WR2 (fun n => Cbw Γf.Ctime n) (fun n => Rnw Γf.Ctime n)
      (fun n => ζw Γf.Ctime n) (fun n => δ₀w' Γf.Ctime n) (fun n => m₀w Γf.Ctime n) a₀ records
      hnom hδ₀ hanti n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans (hbw n)
  have hbwLam : ∀ n, lateLambdaThr_P6HA q hδ₀ ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbw n))
  have hbwRec : ∀ n, recentThr_P6HGW hrcs n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans (hbw n))
  have hE4w : HgwResE4_V11 F q Γ.epsilon (C1)
      (C2) (Ct) Γf.Ctime T₀ (fun _ => (0 : ℝ))
      Cbw Rnw ζw δ₀w' m₀w a₀ :=
    hgwResE4_of_engine_MJ Γ.epsilon_pos hε11' hεX hεN hεc
      (csSeq_le_C1_ceiling_MJ.{u} Γ le_rfl) (csSeq_le_C2_ceiling_MJ.{u} Γ le_rfl)
      (ctSeq_le_Ctime_ceiling_MJ.{u} Γ le_rfl) hC2pos hanti hderC hfresh records hrcs hδ₀ hfineR
      ha₀ hHI hT₀δ hbwJ hpc hbRN hbwLam
  have hE4r : HgwResJ8H_V11_CH2 F q Γ.epsilon (C1)
      (C2) (Ct) Γf.Ctime T₀ (fun _ => (0 : ℝ))
      Cbr Rnr ζr δ₀r' m₀r a₀ :=
    hgwResJ8H_of_engine_MJ Γ.epsilon_pos hεX hεN hεc hηpos hη11
      (csSeq_le_fine_ceiling_MJ.{u} Γ) (ctSeq_le_fine_ceiling_MJ.{u} Γ) hC2pos hanti hderC
      hfresh records hrcs hδ₀ hfineR ha₀ hHI hT₀δ hbrJ hpc hbRN hbwLam
  have sJ := hgapJ_loc_of_producers_q0kTD_fresh_Q_V11 (P := P) (g := g) (F := F) (q := q)
    (ε := Γ.epsilon) (C1 := C1)
    (C2 := C2) (Ctime := Ct)
    Cbw Rnw ζw δ₀w' m₀w hCbw
    (fun C n => (hζw C n).1) (fun C n => (hδ₀w' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbwThr
    hE4w.1
    hδCw
    hbwLam
    (hJ11_loc_of_drv_J11S (T₀ := T₀) (Qt := (fun _ => (0 : ℝ))) (a₀ := a₀) Cbw Rnw ζw δ₀w' m₀w hanti
      hfresh hC2pos records hE4w.2.1) hfresh
    (by
      intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 hT0k
        seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      refine ⟨?_, hE4w.2.2 A hA ind Tno pTo r hr h1 h2 h3 h4
        aSeed haT h5 h6 h7 hT0k seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13⟩
      intro p recordsK hcan hδW hacc' hrad' hord' hJ7b hJ8 hwit n i hi b
      have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
        have hTnd : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
        rw [hTnd, mul_comm (c k) ((Tno k : ℝ) / c k)]
        exact (div_mul_cancel₀ _ (hc k).ne').symm
      exact j6_of_recent_seq_P6HGW records hrcs hanti hδ₀ ind (T₀ := T₀) (c := c)
        (σ := fun k => (σ k : ℝ)) (L := L) (R := R) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hbwRec hbwLam
        (fun k => by
          have h5k := h5 k
          have hT0k' := hT0k k
          have hk := hc k
          have hT := hTno k
          have hle : (aSeed k : ℝ) ≤ (Tn k : ℝ) := by
            rw [h5k]
            have hpow : (0 : ℝ) < 1 ^ (2 : ℕ) := by norm_num
            linarith only [hpow]
          have hmono : c k * (aSeed k : ℝ) ≤ Tno k := by
            rw [hT]
            exact mul_le_mul_of_nonneg_left hle (le_of_lt hk)
          exact hT0k'.trans hmono)
        hc hTno (fun k => (Tno k).2.1) h2 a9 hR1
        (fun k => by
          have := sel_orig_of_rescale_P6KT2c q (hc k) (Tno := (Tno k : ℝ)) (a8 k)
          rw [div_eq_mul_inv] at this
          exact this)
        recordsK hwit n i hi b)
  have hbrThr : ∀ n, lateThrJ8_P6WR2 (fun n => Cbr Γf.Ctime n) (fun n => Rnr Γf.Ctime n)
      (fun n => ζr Γf.Ctime n) (fun n => δ₀r' Γf.Ctime n) (fun n => m₀r Γf.Ctime n) a₀ records
      hnom hδ₀ hanti n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans (hbr n)
  have hbrLam : ∀ n, lateLambdaThr_P6HA q hδ₀ ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbr n))
  have hbrRec : ∀ n, recentThr_P6HGW hrcs n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans (hbr n))
  have sJ8 := hgapJ8_loc_of_producers_q0kTD_fresh_Q_V11_CH2 (P := P) (g := g) (F := F) (q := q)
    (ε := Γ.epsilon) (C1 := C1)
    (C2 := C2) (Ctime := Ct)
    Cbr Rnr ζr δ₀r' m₀r hCbr
    (fun C n => (hζr C n).1) (fun C n => (hδ₀r' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbrThr
    hE4r.1
    hδCr
    hbrLam
    (hJ11_8_loc_of_drv_J11S_CH2 (T₀ := T₀) (Qt := (fun _ => (0 : ℝ))) (a₀ := a₀) Cbr Rnr ζr δ₀r' m₀r
      hanti
      hfresh hC2pos records hE4r.2.1) hfresh
    (by
      intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 hT0k
        seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      refine ⟨?_, hE4r.2.2 A hA ind Tno pTo r hr h1 h2 h3 h4
        aSeed haT h5 h6 h7 hT0k seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13⟩
      intro p recordsK hcan hδW hacc' hrad' hord' hJ7b hJ8 hwit n i hi b
      have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
        have hTnd : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
        rw [hTnd, mul_comm (c k) ((Tno k : ℝ) / c k)]
        exact (div_mul_cancel₀ _ (hc k).ne').symm
      exact j6_of_recent_seq_P6HGW records hrcs hanti hδ₀ ind (T₀ := T₀) (c := c)
        (σ := fun k => (σ k : ℝ)) (L := L) (R := R) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hbrRec hbrLam
        (fun k => by
          have h5k := h5 k
          have hT0k' := hT0k k
          have hk := hc k
          have hT := hTno k
          have hle : (aSeed k : ℝ) ≤ (Tn k : ℝ) := by
            rw [h5k]
            have hpow : (0 : ℝ) < 1 ^ (2 : ℕ) := by norm_num
            linarith only [hpow]
          have hmono : c k * (aSeed k : ℝ) ≤ Tno k := by
            rw [hT]
            exact mul_le_mul_of_nonneg_left hle (le_of_lt hk)
          exact hT0k'.trans hmono)
        hc hTno (fun k => (Tno k).2.1) h2 a9 hR1
        (fun k => by
          have := sel_orig_of_rescale_P6KT2c q (hc k) (Tno := (Tno k : ℝ)) (a8 k)
          rw [div_eq_mul_inv] at this
          exact this)
        recordsK hwit n i hi b)
  have hΘF4app := hΘF4 (fun n => (le_max_left _ _).trans (hbF n)) hT₀δ hbFF hbRN hbwLam
  have sF := hgapJF_locCR_of_producers_J16_J6W (P := P) (g := g) (F := F) (q := q)
    (ε := Γ.epsilon) (C1 := C1)
    (C2 := C2) (Ctime := Ct)
    (Ctime₀ := Γf.Ctime) (a₀ := a₀) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ)))
    hanti hδ₀ records hnom hTD hCtt ha₀ hHI
    (fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbF n)))
    hrcs hbwRec hbwLam
    (hJ11F_loc_of_depthExt_J6W (P := P) (g := g) (F := F) (q := q)
      (ε := Γ.epsilon) (C1 := C1)
      (C2 := C2) (Ctime := Ct)
      (a₀ := a₀) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ))) hanti hfresh hC2pos
      records (hΘF4app).1)
    (hJ15F_loc_of_fresh_J6W (P := P) (g := g) (F := F) (q := q)
      (ε := Γ.epsilon) (C1 := C1)
      (C2 := C2) (Ctime := Ct)
      (a₀ := a₀) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ))) hanti hfresh records)
    ((hΘF4app).2 records hrcs
      hbwRec)
  have hΘF84app := hΘF84 (fun n => (le_max_left _ _).trans (hbF8 n)) hT₀δ hbFF8 hbRN hbwLam
  have sF8 := hgapJF8_locCR_of_producers_J16_J6W_CH2 (P := P) (g := g) (F := F) (q := q)
    (ε := Γ.epsilon) (C1 := C1)
    (C2 := C2) (Ctime := Ct)
    (Ctime₀ := Γf.Ctime) (a₀ := a₀) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ)))
    hanti hδ₀ records hnom hTD hCtt ha₀ hHI
    (fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbF8 n)))
    hrcs hbwRec hbwLam
    (hJ11F8_loc_of_depthExt_J6W_CH2 (P := P) (g := g) (F := F) (q := q)
      (ε := Γ.epsilon) (C1 := C1)
      (C2 := C2) (Ctime := Ct)
      (a₀ := a₀) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ))) hanti hfresh
      hC2pos
      records (hΘF84app).1)
    (hJ15F8_loc_of_fresh_J6W_CH2 (P := P) (g := g) (F := F) (q := q)
      (ε := Γ.epsilon) (C1 := C1)
      (C2 := C2) (Ctime := Ct)
      (a₀ := a₀) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ))) hanti hfresh records)
    ((hΘF84app).2 records hrcs
      hbwRec)
  have hder := hderivL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl
      rfl rfl rfl rfl
  obtain ⟨Cgrad, hgrad⟩ := hgradL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord
      rfl rfl rfl rfl rfl
  have hfoot := hfootE_of_fresh_hP6bEnv_HIProp_guarded_HCT (P := P) (g := g) (F := F)
    (ε := Γ.epsilon)
    (C1 := C1) (C2 := C2)
    (Ctime := Ct) (q := q)
    (C1f := c1fHi)
    (C2f := c2fHi) (m := htransMBadHN_CH2.{u} Γ) (kk := kkHi)
    (Cg := Cgsel Γ Γf) (Cder := Ct) (Cgrad := Cgrad) hεc
    (hinit hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hrecT hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hmargin hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl rfl rfl rfl)
    (hrecords hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl rfl rfl rfl)
    hder hgrad (min_le_right _ _) hcol
    T hcert hF hq hacc' hrad hord
    (hdistLA hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord hcol rfl rfl rfl rfl)
    (hscaleSep hfine hs hW Cdist εReserve T hcert hS F q hF hq hLate hacc hrad hord rfl rfl rfl rfl)
    Γ.epsilon_pos hε11 hC1f hC2f (DifferentialGeometry.RicciFlow.LongTime.htransMBadHN_pos_CH2.{u} Γ) hm1 le_rfl
  have hrest := (hB Γ.epsilon Γ.epsilon_pos hε11 hW hW hεX hεN hεc).2
    (C1 := C1) (C2 := C2)
    (Ctime := Ct)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le_C1P6HN_CH2.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le_C2P6HN_CH2.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarseTime_le_p6CtimeHN_CH2.{u} Γ)
    (P := P) (g := g) (F := F) (q := q)
    (C1f := c1fHi)
    (C2f := c2fHi) (m := htransMBadHN_CH2.{u} Γ) (kk := kkHi)
    Γf.Ctime T₀ (fun _ => (0 : ℝ)) (cb := p6BadCH2_CH2.{u} Γ) hcb hL1 hL2
    hOS.1 hT₀m monotone_const hCtt
    (hgapJ8Q_loc_mono_V11_CH2 (P := P) (g := g) (F := F) (q := q)
      (η₁ := p6FineEta_C11GT6 Γ.epsilon)
      (C1₁ := p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 Γ.epsilon))
      (C2₁ := p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 Γ.epsilon))
      (Ctime₁ := (p6CoarseCH2_CH2.{u} (p6FineEta_C11GT6 Γ.epsilon)).toNNReal)
      (ε := Γ.epsilon) (C1 := C1)
      (C2 := C2) (Ctime := Ct)
      (Ctime₀ := Γf.Ctime) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ)))
      (Cb := Cbr) (Rn := Rnr) (ζ := ζr) (δ₀ := δ₀r) (δ₀' := δ₀r') (m₀ := m₀r)
      hler sJ8)
    sF
    sF8
    (hcapWL_std_of_P5L_P6HPB_CH2 Γ hP5L₀)
    (hcenE_bad_P6HC_CH2 P g kkHi εP6 hfine hs hW Cdist εReserve T hcert hS F q hF
      hq
        hacc hrad hord
      rfl rfl rfl rfl rfl rfl rfl)
    hfoot hE hcan₁ (DifferentialGeometry.RicciFlow.LongTime.hdomF_twoLevel_CH2.{u} Γ).2.2
  have hbnd := DifferentialGeometry.RicciFlow.LongTime.p6CtimeHN_bounds_CH2.{u} Γ
  exact hWr Γ.epsilon T hS hfine rfl hs hW (F := F) (q := q) hF hq
    (Ctime := Ct) rfl rfl
    hbnd.1
    hbnd.2
    Γf.Ctime T₀ (fun _ => (0 : ℝ)) hT₀m monotone_const hCtt
    (hgapJQ_loc_mono_V11 (P := P) (g := g) (F := F) (q := q)
      (ε := Γ.epsilon) (C1 := C1)
      (C2 := C2) (Ctime := Ct)
      (Ctime₀ := Γf.Ctime) (T₀ := T₀) (Qt := (fun _ => (0 : ℝ)))
      (Cb := Cbw) (Rn := Rnw) (ζ := ζw) (δ₀ := δ₀w) (δ₀' := δ₀w') (m₀ := m₀w)
      hlew sJ)
    hrest

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
