module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalGapResidual
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RescaledLocallyCanonicalFromRecentCutoff
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterTwoLevelTimeEstimatesExtended
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExtendedCapWindowWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ExtendedCenterSelectionCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverCoreResidualWithSpatialWitnessCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverCrossingResidualAtHorizonWithSpatialWitnessCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.JointPrefixCoarseConstantsClosedTargetSpatialWitness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateScaleSeparationExtendedCeilings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalWindowSupplySpatialCeilings
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedFreshFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappaFromDepthAndFreshness
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffRecordKappaLowerBound
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappaFromDriverCoarseCeiling
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappaFromDriver
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.NonCapWindowPointRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParameterCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectorCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallDeltaRecords
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

public section


set_option autoImplicit false

noncomputable section
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
universe u
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling extendedFirstCeilingTerm extendedSecondCeilingTerm extendedTimeCeiling badSpatialWitnessCeiling badTransitionMargin)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime (coarseSpatialWitnessCeiling one_le_coarseSpatialWitnessCeiling coarseCanonicalConstant_le_coarseSpatialWitnessCeiling)

theorem canonicalLateTimeCore_of_gap_resolvents_and_extended_ceilings
    (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hεP6 : ∀ Γ Γf, 0 < εP6 Γ Γf)
    (Cgsel : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hCg4 : ∀ Γ Γf, 4 ≤ Cgsel Γ Γf)
    (hresJ :
      ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
      (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ →
      C2 = secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ →
      Ctime = extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      SurgeryParamCompat q 2 →
      driverResidualFromSpatialWitnessCeiling F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀
        a₀)
    (hresJ8 :
      ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
      (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ →
      C2 = secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ →
      Ctime = extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      SurgeryParamCompat q 2 →
      driverCoreResidualWithSpatialWitnessCeiling F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (hresJF :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ →
      C2 = secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ →
      Ctime = extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      uniformDriverResidualAndFourfoldDepthCrossingWithRescaledSeedTime F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (hresJF8 :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ →
      C2 = secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ →
      Ctime = extendedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      driverCrossingResidualAtHorizonWithSpatialWitnessCeiling F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (hinit :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x,
        Surgery.Topology.InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hrecT :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ pF : Surgery.Topology.CutoffParameters,
        Nonempty (∀ i, Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i pF))
    (hdistLA :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      DifferentialGeometry.RicciFlow.LongTime.collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos →
      ∀ {ε C1 C2 : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ →
      C2 = secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ →
      Ctime = extendedTimeCeiling.{u} Γ →
      ∀ Aseed : ℝ, 1 < Aseed →
        ∀ (T r : ℝ), 0 < T → 0 < r →
        ∀ (ind : ℕ → ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 < c k),
          let Kh : ℕ → ObservedHistory.{u} := fun k =>
            ((F.tower.history (ind k)).rescale (c k) (hc k)).toHistory
          ∀ (Tn : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (pT : ∀ k, ((Kh k).stageAt (Tn k)).Carrier),
            (∀ k : ℕ, (k : ℝ) + 1 ≤ c k * (Tn k : ℝ)) →
          ∀ (aSeed : ∀ k, Icc (0 : ℝ) (Kh k).horizon) (haT : ∀ k, aSeed k ≤ Tn k),
            (∀ k, (aSeed k : ℝ) = (Tn k : ℝ) - 1 ^ (2 : ℕ)) → (∀ k, 1 ≤ (aSeed k : ℝ)) →
            (∀ k, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (Kh k) (Tn k) (pT k) 1) →
            (∀ k, ENNReal.ofReal (Aseed⁻¹ * 1 ^ 3) ≤
              riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel ((Kh k).stageAt (Tn k)).Carrier
                ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                (riemannianBallOf ((Kh k).stageMetric ((Kh k).activeStage (Tn k)) (Tn k))
                  (pT k) 1)) →
            (∀ k, 2 < (Tn k : ℝ)) →
            (∀ k (w : ℝ), (Tn k : ℝ) - 1 ^ 2 / 2 ≤ w → w ≤ (Tn k : ℝ) →
              q.neckRadius (4 * (c k * w) / 3) / Real.sqrt (c k) ≤ 1) →
          ∀ (seedTrace : ∀ k, Surgery.Topology.BackwardPointTrace (Kh k) ((Kh k).activeStage (aSeed k))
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
            (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
          ∀ i : ∀ k, Fin (Kh k).eventCount, (∀ k, (σ k : ℝ) = (Kh k).time (i k).succ) →
          ∀ᶠ k in atTop, ∀ (p' : ((Kh k).stage (i k).castSucc).Carrier)
            (q : ((Kh k).stage (i k).succ).Carrier), HEq (y k) q →
            ((Kh k).event (i k)).RegularCrossing p' q →
            ∀ (h1 : (Kh k).activeStage (aSeed k) ≤ (i k).castSucc)
              (h2 : (i k).castSucc ≤ (Kh k).activeStage (Tn k)),
            ∀ᶠ t in 𝓝[<] (Kh k).time (i k).succ, ∀ τ : ℝ,
              t - T / R k ≤ τ → τ ≤ t → (Kh k).time (i k).castSucc < τ →
              ∀ z ∈ riemannianBallOf (((Kh k).event (i k)).incoming.flow.metric t) p'
                  (r / Real.sqrt (R k)),
                riemannianEDistOf (((Kh k).event (i k)).incoming.flow.metric τ)
                    ((seedTrace k).point (i k).castSucc h1 h2) z ≤
                  riemannianEDistOf (((Kh k).event (i k)).incoming.flow.metric t)
                    ((seedTrace k).point (i k).castSucc h1 h2) z + ENNReal.ofReal 1) :
  ∃ εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ,
    (∀ Γ Γf, 0 < εP6 Γ Γf) ∧
    ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
    Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} → ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
      (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
    (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j (T.block j) (T.lookahead j)
      (T.request j)) →
    SameConstructionRetentionSupplyPlus T →
    ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
    DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q →
    (∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
        (T.lookahead j).rNext) →
    pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder → collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos →
    CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ)
      (secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ) (extendedTimeCeiling.{u} Γ) := by
  have hmargin := @regularCrossing_seed_trace_edist_le_add_with_extended_ceiling P g εP6
  have hrecords := @eventually_exists_geometricCutoffRecord_and_no_capWindowPoint_of_not_hasSpatialCanonicalTimeControl P g
  have hderivL := @scalar_derivative_le_of_sameConstructionRetentionSupply_and_spatialWitnessCeiling P g εP6 Cgsel hCg4
  have hgradL := @scalarDifferential_le_of_sameConstructionRetentionSupply_and_spatialWitnessCeiling P g εP6 Cgsel hCg4
  have hscaleSep := @scale_separation_of_late_events_extended_ceilings P g εP6
  obtain ⟨_c₀w, -, Cbw, Rnw, ζw, δ₀w, m₀w, hCbw, hζw, hδ₀w, hRnw, hm₀w, hWr⟩ :=
    canonicalLateTimeCore_of_outer_two_level_time_with_extended_constants.{u}
  obtain ⟨_c₀r, -, Cbr, Rnr, ζr, δ₀r, m₀r, hCbr, hζr, hδ₀r, hRnr, hm₀r, -, hB⟩ :=
    exists_joint_prefix_coarse_constants_closed_target_spatial_witness.{u}
  refine ⟨fun Γ Γf => min (εP6 Γ Γf) (min DifferentialGeometry.RicciFlow.LongTime.εProf.{u}
        (DifferentialGeometry.RicciFlow.LongTime.epsilon0 Γf.epsilon (DifferentialGeometry.RicciFlow.LongTime.chainC1 Γf)
          (DifferentialGeometry.RicciFlow.LongTime.chainC2 Γf) P)),
    fun Γ Γf => lt_min (hεP6 Γ Γf) (lt_min DifferentialGeometry.RicciFlow.LongTime.εProf_pos.{u}
      (DifferentialGeometry.RicciFlow.LongTime.epsilon0_pos.{u} _ _ _ _)), ?_⟩
  intro pB Γ Γf hfine hs hW Cdist εReserve T hcert hS F _q hF _hq _hLate hcap hacc₂ hrad hord hcol
  have hacc' := hacc₂
  have hacc : pB.modelAccuracy ≤ εP6 Γ Γf := hacc'.trans (min_le_left _ _)
  obtain ⟨-, hε11, -, hεX, hεN, hεc⟩ := DifferentialGeometry.RicciFlow.LongTime.joint_gates_of_closedBirth.{u} hs hW
  obtain ⟨F₀, q, -, records, ⟨hF₀, hq, -⟩, -, -, ⟨-, -, hδ₀⟩, ⟨-, hrcs, -, hP5L₀⟩, -, hTD, -, -,
    hnom⟩ := id hS
  have hFF : F = F₀ := DifferentialGeometry.RicciFlow.LongTime.rawSurgery_ext (hF.trans hF₀.symm)
  subst F₀
  have hLate := hP5L₀
  have hOS := DifferentialGeometry.RicciFlow.LongTime.outerSupply_twoLevel hS hfine F q hF hq
    (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ)) (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ))
    (le_refl Γ.Ctime)
  have hcan₁ := DifferentialGeometry.RicciFlow.LongTime.historyCanonicalSupply_mono_all
    (DifferentialGeometry.RicciFlow.LongTime.hcan1_of_scrsPlus_fine hS hfine F q hF hq) le_rfl
    (DifferentialGeometry.RicciFlow.LongTime.p6FineEta_lt_eleventh Γ)
    (DifferentialGeometry.RicciFlow.LongTime.badConstant_le_badSpatialWitnessCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.badConstant_le_badSpatialWitnessCeiling.{u} Γ)
  obtain ⟨hcb, hL1, hL2, -⟩ := badConstant_numericalBounds.{u} Γ
    (C1 := firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ) (C2 := secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ)
    (Ctime := extendedTimeCeiling.{u} Γ) le_rfl le_rfl le_rfl
  have hdom := DifferentialGeometry.RicciFlow.LongTime.badConstants_le_extendedCeilings.{u} Γ
  have hc1 := DifferentialGeometry.RicciFlow.LongTime.one_le_badSpatialWitnessCeiling.{u} Γ
  have hC1f : 1 ≤ max (badSpatialWitnessCeiling.{u} Γ) 9 + Real.sqrt (badSpatialWitnessCeiling.{u} Γ) :=
    le_add_of_le_of_nonneg (le_trans (by norm_num) (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hC2f : 1 ≤ 1200 * badSpatialWitnessCeiling.{u} Γ := by linarith only [hc1]
  have hm1 : badTransitionMargin.{u} Γ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hE := transverse_estimate_of_late_linked_records (F := F) (qc := q) (ε := Γ.epsilon)
    (C1 := firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ) (C2 := secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ)
    (Ctime := extendedTimeCeiling.{u} Γ)
    (C1f := max (badSpatialWitnessCeiling.{u} Γ) 9 + Real.sqrt (badSpatialWitnessCeiling.{u} Γ))
    (C2f := 1200 * badSpatialWitnessCeiling.{u} Γ) (m := badTransitionMargin.{u} Γ)
    (η₁ := p6FineEta Γ.epsilon) (C1₁ := badSpatialWitnessCeiling.{u} Γ) (C2₁ := badSpatialWitnessCeiling.{u} Γ)
    (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊) hP5L₀ hδ₀ Γ.epsilon_pos (p6FineEta_pos Γ.epsilon_pos)
    (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le Γ.epsilon)
    (DifferentialGeometry.RicciFlow.LongTime.smallEta_le_backgroundJetSmallness Γ.epsilon)
    hc1 hc1 le_rfl le_rfl (min_le_left _ _) (min_le_right _ _) hdom.1 (by linarith only [hdom.2])
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  have hP3 : CollarWindowSupply.{u} pB := ⟨hcol, hrad⟩
  have hprof : ModelConstraintsSupply pB εProf.{u} := by
    refine ⟨hacc'.trans ((min_le_right _ _).trans (min_le_left _ _)), hord, ?_⟩
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    have hrad' := hrad
    unfold capWindowRadius at hrad'
    linarith only [hrad', hte]
  have hfresh := hfresh_of_certifiedTower T hcert F hF q hq hP3 hprof
    (hacc'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δ₀w', hδ₀w', hlew, hδCw⟩ := kernelDelta_shrink_all hCbw hδ₀w
  obtain ⟨δ₀r', hδ₀r', hler, hδCr⟩ := kernelDelta_shrink_all hCbr hδ₀r
  have hpc : SurgeryParamCompat q 2 :=
    paramCompat_q_of_requestCap hq (fun j => by
      have h0 := hcap j
      have hr := (T.block j).radius_pos
      have hcp : 0 < (T.request j).accuracyCap := (T.ready j).2.cap_pos
      exact (le_mul_of_one_le_right (le_of_lt (mul_pos hcp hr))
        (le_add_of_nonneg_left (le_of_lt (pow_pos (show (0 : ℝ) < 3 by norm_num) j)))).trans h0)
  obtain ⟨Θw, hΘw0⟩ := hresJ Cbw Rnw ζw δ₀w' m₀w hCbw hζw hδ₀w' hRnw hm₀w hfine hs hW Cdist
    εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  obtain ⟨Θr, hΘr0⟩ := hresJ8 Cbr Rnr ζr δ₀r' m₀r hCbr hζr hδ₀r' hRnr hm₀r hfine hs hW Cdist
    εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  obtain ⟨ΘF, hΘF⟩ := hresJF hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  obtain ⟨ΘF8, hΘF8⟩ := hresJF8 hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord
    ha₀ hHI
  have hanti := hOS.1
  obtain ⟨Tδ, hTδ⟩ : ∃ Tδ : ℕ → ℝ, ∀ (n : ℕ) (s : ℝ), Tδ n ≤ s →
      q.delta s ≤ 1 / ((n : ℝ) + 1) := by
    have h : ∀ n : ℕ, ∃ T : ℝ, ∀ s, T ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1) := fun n =>
      Filter.eventually_atTop.mp (hδ₀.eventually (ge_mem_nhds (by positivity)))
    choose Tδ h using h
    exact ⟨Tδ, h⟩
  let Lw : ℕ → ℝ := fun n => fineLateThreshold (fun n => Cbw Γf.Ctime n)
      (fun n => Rnw Γf.Ctime n) (fun n => ζw Γf.Ctime n) (fun n => δ₀w' Γf.Ctime n)
      (fun n => m₀w Γf.Ctime n) a₀ records hnom hδ₀ hanti n
  let Lr : ℕ → ℝ := fun n => fineLateThreshold (fun n => Cbr Γf.Ctime n)
      (fun n => Rnr Γf.Ctime n) (fun n => ζr Γf.Ctime n) (fun n => δ₀r' Γf.Ctime n)
      (fun n => m₀r Γf.Ctime n) a₀ records hnom hδ₀ hanti n
  let LF : ℕ → ℝ := fun n => lateCanonicalCutoffThreshold a₀ records hnom hδ₀ hanti n
  let LLam : ℝ := lateLambdaThr q hδ₀
  let LRec : ℕ → ℝ := recentThr hrcs
  let fw : ℕ → ℝ := fun n => max (Θw n) (max (Lw n) (max LLam (LRec n)))
  let fr : ℕ → ℝ := fun n => max (Θr n) (max (Lr n) (max LLam (LRec n)))
  let fF : ℕ → ℝ := fun n => max (ΘF n) (max (LF n) (max LLam (LRec n)))
  let fF8 : ℕ → ℝ := fun n => max (ΘF8 n) (max (LF n) (max LLam (LRec n)))
  obtain ⟨T₀, hT₀m, hbw, hbr, hbF, hbF8, hbδ⟩ : ∃ T₀ : ℕ → ℝ, Monotone T₀ ∧
      (∀ n, fw n ≤ T₀ n) ∧ (∀ n, fr n ≤ T₀ n) ∧ (∀ n, fF n ≤ T₀ n) ∧
      (∀ n, fF8 n ≤ T₀ n) ∧ ∀ n, Tδ n ≤ T₀ n := by
    have key := common_T₀ fw fr fF (fun n => max (fF8 n) (Tδ n))
    exact ⟨_, key.1, key.2.1, key.2.2.1, key.2.2.2.1,
      fun n => (le_max_left _ _).trans (key.2.2.2.2 n),
      fun n => (le_max_right _ _).trans (key.2.2.2.2 n)⟩
  have hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1) :=
    fun n s hs => hTδ n s ((hbδ n).trans hs)
  have hbwΘ : ∀ n, Θw n ≤ T₀ n := fun n => (le_max_left _ _).trans (hbw n)
  have hbwThr : ∀ n, Lw n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbw n))
  have hbwLam : ∀ n, LLam ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbw n)))
  have hbwRec : ∀ n, LRec n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbw n)))
  have hCtt : Γf.Ctime ≤ extendedTimeCeiling.{u} Γ :=
    (le_max_of_le_left hfine.2.2.2).trans
      (DifferentialGeometry.RicciFlow.LongTime.standardTimeCeiling_le_extendedTimeCeiling.{u} Γ)
  have hC2pos : (0 : ℝ) ≤ secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ := by
    have h1 := DifferentialGeometry.RicciFlow.LongTime.one_le_badSpatialWitnessCeiling.{u} Γ
    have h2 : 1200000 * badSpatialWitnessCeiling.{u} Γ ≤ extendedSecondCeilingTerm.{u} Γ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 := DifferentialGeometry.RicciFlow.LongTime.additional_term_le_second_closed_term_ceiling.{u} extendedSecondCeilingTerm.{u} Γ
    linarith only [h1, h2, h3]
  have hfineR :
      ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ T₀ : ℝ, ∀ n, ∃ p : Surgery.Topology.CutoffParameters,
        D ≤ p.modelRadius ∧ p.modelAccuracy ≤ ζ ∧ m ≤ p.modelOrder ∧
        ∃ records' : ∀ i : Fin (F.tower.history n).eventCount,
            T₀ ≤ (F.tower.history n).time i.succ →
            Surgery.Topology.GeometricCutoffRecord (F.tower.history n).toHistory i p,
          (∀ i hi b, ((records' i hi).static b).hasCanonicalWindow) ∧
          ∀ i hi b, ((records' i hi).static b).neck.scale = ((records n i).static b).neck.scale
      := by
    intro D ζ m hζ
    obtain ⟨T₀', hT⟩ := hnom D ζ m hζ
    refine ⟨T₀', fun n => ?_⟩
    obtain ⟨p, -, -, -, -, hD, hζ', hm, rec', hlink, hrel⟩ := hT n
    exact ⟨p, hD, hζ', hm, rec', fun i hi b =>
      DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _ (hlink i hi b),
      fun i hi b => (hrel i hi).2.2.2.2.1 b⟩
  have hderC := DifferentialGeometry.RicciFlow.LongTime.timeDerivativeSupply_congr_mono hTD (fun _ _ => rfl) hCtt
  have hΘw4 := fun {T₀' : ℕ → ℝ} (h : ∀ n, Θw n ≤ T₀' n)
      (hδ' : ∀ (n : ℕ) (s : ℝ), T₀' n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) =>
    driverResidual_of_spatialWitnessCeiling Γ.epsilon_pos hεX hεN hεc hC2pos hanti hderC hfresh records hfineR ha₀ hHI
      hδ' (hΘw0 rfl rfl rfl rfl rfl h hpc)
  have hΘr4 := fun {T₀' : ℕ → ℝ} (h : ∀ n, Θr n ≤ T₀' n)
      (hδ' : ∀ (n : ℕ) (s : ℝ), T₀' n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) =>
    driver_and_depth_residual_with_spatial_witness_ceiling_of_driver_core_residual_with_spatial_witness_ceiling Γ.epsilon_pos hεX hεN hεc hC2pos hanti hderC hfresh records
      hfineR ha₀ hHI hδ' (hΘr0 rfl rfl rfl rfl rfl h hpc)
  have hΘF4 := fun {T₀' : ℕ → ℝ} (h : ∀ n, ΘF n ≤ T₀' n) =>
    depthCrossingResidualAtHorizon_of_driverResidual Γ.epsilon_pos hεX hεN hεc hC2pos hanti hderC hfresh records hfineR
      (hΘF rfl rfl rfl rfl rfl h)
  have hΘF84 := fun {T₀' : ℕ → ℝ} (h : ∀ n, ΘF8 n ≤ T₀' n) =>
    depth_crossing_residual_at_horizon_with_spatial_witness_ceiling_of_driver_crossing_residual_at_horizon_with_spatial_witness_ceiling Γ.epsilon_pos hεX hεN hεc hC2pos hanti hderC hfresh records
      hfineR (hΘF8 rfl rfl rfl rfl rfl h)
  have hw4 := hΘw4 hbwΘ hT₀δ
  have sJ := local_gap_cutoff_of_fresh_cutoff_records Cbw Rnw ζw δ₀w' m₀w hCbw
    (fun C n => (hζw C n).1) (fun C n => (hδ₀w' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbwThr
    hw4.1
    hδCw
    hbwLam
    (kappa_noncollapsing_at_four_radius_of_driver (T₀ := T₀) (Qt := fun _ => (0 : ℝ)) (a₀ := a₀) Cbw Rnw ζw δ₀w' m₀w hanti
      hfresh hC2pos records hw4.2.1) hfresh
    (by
      intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 hT0k
        seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      refine ⟨?_, hw4.2.2 A hA ind Tno pTo r hr h1 h2 h3 h4
        aSeed haT h5 h6 h7 hT0k seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13⟩
      intro p recordsK hcan hδW hacc' hrad' hord' hJ7b hJ8 hwit n i hi b
      have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
        have : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
        rw [this]; field_simp [(hc k).ne']
      exact j6_of_recent_seq records hrcs hanti hδ₀ ind (T₀ := T₀) (c := c)
        (σ := fun k => (σ k : ℝ)) (L := L) (R := R) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hbwRec (fun k => hbwLam k)
        (fun k => by
          have h5k := h5 k
          have := hT0k k
          have hk := hc k
          have hT := hTno k
          nlinarith only [h5k, this, hk, hT])
        hc hTno (fun k => (Tno k).2.1) (fun k => h2 k) a9 hR1
        (fun k => by
          have := sel_orig_of_rescale q (hc k) (Tno := (Tno k : ℝ)) (a8 k)
          rw [div_eq_mul_inv] at this
          exact this)
        recordsK hwit n i hi b)
  have hbrΘ : ∀ n, Θr n ≤ T₀ n := fun n => (le_max_left _ _).trans (hbr n)
  have hbrThr : ∀ n, Lr n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbr n))
  have hbrLam : ∀ n, LLam ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbr n)))
  have hbrRec : ∀ n, LRec n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbr n)))
  have hr4 := hΘr4 hbrΘ hT₀δ
  have sJ8 := local_gap_cutoff_with_spatial_witness_ceiling_of_fresh_cutoff_records Cbr Rnr ζr δ₀r' m₀r hCbr
    (fun C n => (hζr C n).1) (fun C n => (hδ₀r' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbrThr
    hr4.1
    hδCr
    hbrLam
    (local_kappa_lower_bound_of_driver_of_scalar_curvature_ge_eight_mul (T₀ := T₀) (Qt := fun _ => (0 : ℝ)) (a₀ := a₀) Cbr Rnr ζr δ₀r' m₀r
      hanti
      hfresh hC2pos records hr4.2.1) hfresh
    (by
      intro A hA ind Ho Tno pTo r hr h1 h2 h3 h4 c hc K Kh Tn pT aSeed haT h5 h6 h7 hT0k
        seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      refine ⟨?_, hr4.2.2 A hA ind Tno pTo r hr h1 h2 h3 h4
        aSeed haT h5 h6 h7 hT0k seedTrace σ y R hsT has L hRdef hRpos hR1 hQtk
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13⟩
      intro p recordsK hcan hδW hacc' hrad' hord' hJ7b hJ8 hwit n i hi b
      have hTno : ∀ k, (Tno k : ℝ) = c k * (Tn k : ℝ) := fun k => by
        have : (Tn k : ℝ) = (Tno k : ℝ) / c k := rfl
        rw [this]; field_simp [(hc k).ne']
      exact j6_of_recent_seq records hrcs hanti hδ₀ ind (T₀ := T₀) (c := c)
        (σ := fun k => (σ k : ℝ)) (L := L) (R := R) (Tn := fun k => (Tn k : ℝ))
        (Tno := fun k => (Tno k : ℝ)) hbrRec (fun k => hbrLam k)
        (fun k => by
          have h5k := h5 k
          have := hT0k k
          have hk := hc k
          have hT := hTno k
          nlinarith only [h5k, this, hk, hT])
        hc hTno (fun k => (Tno k).2.1) (fun k => h2 k) a9 hR1
        (fun k => by
          have := sel_orig_of_rescale q (hc k) (Tno := (Tno k : ℝ)) (a8 k)
          rw [div_eq_mul_inv] at this
          exact this)
        recordsK hwit n i hi b)
  have hJ6R_cut : ∀ n, LF n ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (hbF n))
  have hJ6R_rec : ∀ n, LRec n ≤ T₀ n := fun n =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbF n)))
  have hJ6R_lam : ∀ n, LLam ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbF n)))
  have hF4 := hΘF4 (fun n => (le_max_left _ _).trans (hbF n))
  have sF := canonicalNeighborhoodContract_of_recentCutoffSupply hanti hδ₀ records hnom hTD hCtt ha₀ hHI
    hJ6R_cut
    hrcs
    hJ6R_rec
    hJ6R_lam
    (kappa_noncollapsing_at_four_radius_of_depth_extension (T₀ := T₀) (Qt := fun _ => (0 : ℝ)) (a₀ := a₀) hanti hfresh hC2pos
      records hF4.1)
    (kappa_noncollapsing_at_horizon_of_fresh_kappa_seed hanti hfresh)
    hF4.2
  have hJ6R_cut8 : ∀ n, LF n ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans (hbF8 n))
  have hJ6R_rec8 : ∀ n, LRec n ≤ T₀ n := fun n =>
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbF8 n)))
  have hJ6R_lam8 : ∀ n, LLam ≤ T₀ n := fun n =>
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbF8 n)))
  have hF84 := hΘF84 (fun n => (le_max_left _ _).trans (hbF8 n))
  have sF8 := rescaled_locally_canonical_of_recent_cutoff hanti hδ₀ records hnom hTD hCtt ha₀ hHI
    hJ6R_cut8
    hrcs
    hJ6R_rec8
    hJ6R_lam8
    (terminal_kappa_lower_bound_of_cutoff_records_of_scalar_curvature_ge_eight_mul (T₀ := T₀) (Qt := fun _ => (0 : ℝ)) (a₀ := a₀) hanti hfresh
      hC2pos
      records hF84.1)
    (event_slab_kappa_lower_bound_of_cutoff_records_of_scalar_curvature_ge_eight_mul hanti hfresh)
    hF84.2
  have hder := hderivL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl
      rfl rfl rfl rfl
  obtain ⟨Cgrad, hgrad⟩ := hgradL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord
      rfl rfl rfl rfl rfl
  have hfoot := eventually_nonempty_bufferedFootprintData_of_freshHamiltonIveyCanonicalCore (P := P) (g := g) (F := F)
    (ε := Γ.epsilon)
    (C1 := firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ) (C2 := secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ)
    (Ctime := extendedTimeCeiling.{u} Γ) (q := q)
    (C1f := max (badSpatialWitnessCeiling.{u} Γ) 9 + Real.sqrt (badSpatialWitnessCeiling.{u} Γ))
    (C2f := 1200 * badSpatialWitnessCeiling.{u} Γ) (m := badTransitionMargin.{u} Γ) (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊)
    (Cg := Cgsel Γ Γf) (Cder := extendedTimeCeiling.{u} Γ) (Cgrad := Cgrad) hεc
    (hinit hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hrecT hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hmargin hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl rfl rfl rfl)
    (hrecords hfine Cdist εReserve T hS F hF rfl rfl rfl rfl)
    hder hgrad (min_le_right _ _) hcol
    T hcert hF hq hacc' hrad hord
    (hdistLA hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord hcol rfl rfl rfl rfl)
    (hscaleSep hfine hs hW Cdist εReserve T hcert hS F q hF hq hLate hacc hrad hord rfl rfl rfl rfl)
    Γ.epsilon_pos hε11 hC1f hC2f (DifferentialGeometry.RicciFlow.LongTime.badTransitionMargin_pos.{u} Γ) hm1 le_rfl
  have hrest := (hB Γ.epsilon Γ.epsilon_pos hε11 hW hW hεX hεN hεc).2
    (C1 := firstClosedTermCeiling.{u} extendedFirstCeilingTerm.{u} Γ) (C2 := secondClosedTermCeiling.{u} extendedSecondCeilingTerm.{u} Γ)
    (Ctime := extendedTimeCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le_extendedFirstCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le_extendedSecondCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarseTime_le_extendedTimeCeiling.{u} Γ)
    (P := P) (g := g) (F := F) (q := q)
    (C1f := max (badSpatialWitnessCeiling.{u} Γ) 9 + Real.sqrt (badSpatialWitnessCeiling.{u} Γ))
    (C2f := 1200 * badSpatialWitnessCeiling.{u} Γ) (m := badTransitionMargin.{u} Γ) (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊)
    Γf.Ctime T₀ (fun _ => (0 : ℝ)) (cb := badSpatialWitnessCeiling.{u} Γ) hcb hL1 hL2
    hOS.1 hT₀m monotone_const hCtt
    (local_gap_estimate_at_eight_radius_mono_delta hler sJ8)
    sF
    sF8
    (extended_capWindow_witness_of_late_linked_records Γ hP5L₀)
    (seed_distance_le_at_event_time_of_extended_ceiling P g (max 2 ⌈Γ.epsilon⁻¹⌉₊) hfine Cdist εReserve T hS F hF
      rfl rfl rfl rfl rfl rfl rfl)
    hfoot hE hcan₁ (DifferentialGeometry.RicciFlow.LongTime.extendedTwoLevelDomination.{u} Γ).2.2
  exact hWr Γ.epsilon T hS hfine rfl hs hW (F := F) (q := q) hF hq
    (Ctime := extendedTimeCeiling.{u} Γ) rfl rfl
    (DifferentialGeometry.RicciFlow.LongTime.extendedTimeCeiling_bounds.{u} Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.extendedTimeCeiling_bounds.{u} Γ).2
    Γf.Ctime T₀ (fun _ => (0 : ℝ)) hT₀m monotone_const hCtt
    (local_gap_estimate_at_four_radius_mono_delta hlew sJ)
    hrest



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
