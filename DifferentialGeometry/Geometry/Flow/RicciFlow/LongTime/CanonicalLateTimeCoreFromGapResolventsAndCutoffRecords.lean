import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalCurvatureRadiusGapFromRecentCutoff
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterTwoLevelTimeEstimates
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StandardCapWindowWitness
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StandardCenterSelectionCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DriverCrossingResidualWithRecentCutoffSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ThetaTail
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.JointPrefixCoarseConstantsClosedTargetNoncollapsed
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LateRecordScaleSeparation
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalWindowSupply
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GuardedFreshFootprint
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RestrictedRecordKappaLowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EventKappaLowerBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LocalKappaFromDriver
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CtimeBound
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutoffRecordCapWindowAvoidance
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ParameterCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SelectorCompatibility
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallDeltaRecords
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.KappaTimeConstantSelection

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
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling retainedFirstParameter retainedSecondParameter retainedTimeCeiling p6Bad retainedTransitionMargin)

namespace ObservedHistory
open DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime (p6Coarse one_le_p6Coarse p6CoarseC_le_p6Coarse)

structure CanonicalCutoffConfiguration (P : OrientedThreeStage.{u}) (g : P.Metric) where
  F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g
  q : CutoffParameters
  records : CutoffRecords F q
  ε : ℝ
  C1 : ℝ
  C2 : ℝ
  Ctime : ℝ≥0
  T₀ : ℕ → ℝ
  Qt : ℕ → ℝ

def CanonicalCutoffConfiguration.ofEngine {P : OrientedThreeStage.{u}} {g : P.Metric} (Γ : ClosedBirthConstants)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (T₀ : ℕ → ℝ) : CanonicalCutoffConfiguration P g where
  F := F
  q := q
  records := records
  ε := Γ.epsilon
  C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ
  C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ
  Ctime := retainedTimeCeiling.{u} Γ
  T₀ := T₀
  Qt := fun _ => (0 : ℝ)

theorem CanonicalCutoffConfiguration.ofEngine_spec {P : OrientedThreeStage.{u}} {g : P.Metric}
    (Γ : ClosedBirthConstants) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
    (records : CutoffRecords F q) (T₀ : ℕ → ℝ) :
    (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).F = F ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).q = q ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).ε = Γ.epsilon ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).Ctime = retainedTimeCeiling.{u} Γ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).T₀ = T₀ ∧
      (CanonicalCutoffConfiguration.ofEngine Γ F q records T₀).Qt = fun _ => (0 : ℝ) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem canonicalLateTimeCore_of_gap_resolvents_and_cutoff_records
    (P : OrientedThreeStage.{u}) (g : P.Metric)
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
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ →
      C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ →
      Ctime = retainedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      SurgeryParamCompat q 2 →
      driverResidualWithEventTimeNeckSeparation F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀
        a₀)
    (hresJ8 :
      ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
      (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ →
      C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ →
      Ctime = retainedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      SurgeryParamCompat q 2 →
      eightRadiusDriverResidualWithEventTimeNeckSeparation F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀
        m₀ a₀)
    (hresJF :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ →
      C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ →
      Ctime = retainedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      driverCrossingResidualWithRecentCutoffSupply F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (hresJF8 :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ →
      C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ →
      Ctime = retainedTimeCeiling.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      driverCrossingResidualWithNeckCeilingAndRecentCutoffSupply F q ε C1 C2 Ctime T₀ (fun _ => (0 : ℝ)) a₀)
    (hinit :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ x,
        InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
          -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hrecT :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ n, ∃ pF : CutoffParameters,
        Nonempty (∀ i, GeometricCutoffRecord (F.tower.history n).toHistory i pF))
    (hdistLA :
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      DifferentialGeometry.RicciFlow.LongTime.collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos →
      ∀ {ε C1 C2 : ℝ} {Ctime : ℝ≥0}, ε = Γ.epsilon →
      C1 = firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ →
      C2 = secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ →
      Ctime = retainedTimeCeiling.{u} Γ →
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
            (∀ k, R k ≤ ((q.rescale (c k) (hc k)).neckRadius (Tn k) ^ 2)⁻¹) →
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
    ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
    Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} → ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
      (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
    (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j (T.block j) (T.lookahead j)
      (T.request j)) →
    SameConstructionRetentionSupplyPlus T →
    ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
    DifferentialGeometry.RicciFlow.LongTime.LateLinkedRecordsSupply F q →
    (∀ j : ℕ, (T.request j).accuracyCap * (T.block j).radius * ((3 : ℝ) ^ j + 1) ≤
        (T.lookahead j).rNext) →
    pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder → collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos →
    CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ)
      (secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ) (retainedTimeCeiling.{u} Γ) := by
  have hmargin := @regularCrossing_seed_trace_edist_le_add_with_witness_ceiling P g εP6
  have hrecords := @eventually_exists_cutoff_records_with_capWindowAvoidance_nearCrossing P g εP6
  have hderivL := @scalar_derivative_le_of_sameConstructionRetentionSupply P g εP6 Cgsel hCg4
  have hgradL := @scalarDifferential_le_of_sameConstructionRetentionSupply P g εP6 Cgsel hCg4
  have hscaleSep := @eventually_exists_scale_separation_of_lateLinkedRecords P g εP6
  obtain ⟨_c₀w, -, Cbw, Rnw, ζw, δ₀w, m₀w, hCbw, hζw, hδ₀w, hRnw, hm₀w, hWr⟩ :=
    canonicalLateTimeCore_of_outer_two_level_time.{u}
  obtain ⟨_c₀r, -, Cbr, Rnr, ζr, δ₀r, m₀r, hCbr, hζr, hδ₀r, hRnr, hm₀r, -, hB⟩ :=
    exists_joint_prefix_coarse_constants_closed_target_noncollapsed.{u}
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
    (le_refl (DifferentialGeometry.RicciFlow.Surgery.surgeryFirstCeiling.{u} Γ)) (le_refl (DifferentialGeometry.RicciFlow.Surgery.surgerySecondCeiling.{u} Γ))
    (le_refl Γ.Ctime)
  have hcan₁ := DifferentialGeometry.RicciFlow.LongTime.historyCanonicalSupply_mono_all
    (DifferentialGeometry.RicciFlow.LongTime.hcan1_of_scrsPlus_fine hS hfine F q hF hq) le_rfl
    (DifferentialGeometry.RicciFlow.LongTime.p6FineEta_lt_eleventh Γ)
    (DifferentialGeometry.RicciFlow.LongTime.p6BadC_le_p6Bad.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.p6BadC_le_p6Bad.{u} Γ)
  obtain ⟨hcb, hL1, hL2, -⟩ := hrestP_bad_numerics.{u} Γ
    (C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
    (Ctime := retainedTimeCeiling.{u} Γ) le_rfl le_rfl le_rfl
  have hdom := DifferentialGeometry.RicciFlow.LongTime.badConstant_bounds_first_and_secondCeilings.{u} Γ
  have hc1 := DifferentialGeometry.RicciFlow.LongTime.one_le_p6Bad.{u} Γ
  have hC1f : 1 ≤ max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ) :=
    le_add_of_le_of_nonneg (le_trans (by norm_num) (le_max_right _ _)) (Real.sqrt_nonneg _)
  have hC2f : 1 ≤ 1200 * p6Bad.{u} Γ := by linarith only [hc1]
  have hm1 : retainedTransitionMargin.{u} Γ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  have hE := transverse_estimate_of_late_linked_records (F := F) (qc := q) (ε := Γ.epsilon)
    (C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
    (Ctime := retainedTimeCeiling.{u} Γ)
    (C1f := max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ))
    (C2f := 1200 * p6Bad.{u} Γ) (m := retainedTransitionMargin.{u} Γ)
    (η₁ := p6FineEta Γ.epsilon) (C1₁ := p6Bad.{u} Γ) (C2₁ := p6Bad.{u} Γ)
    (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊) hP5L₀ hδ₀ Γ.epsilon_pos (p6FineEta_pos Γ.epsilon_pos)
    (DifferentialGeometry.RicciFlow.LongTime.thirteenK_mul_fineEta_le Γ.epsilon)
    (DifferentialGeometry.RicciFlow.LongTime.smallEta_le_backgroundJetSmallness Γ.epsilon)
    hc1 hc1 le_rfl le_rfl (min_le_left _ _) (min_le_right _ _) hdom.1 (by linarith only [hdom.2])
  obtain ⟨a₀, ha₀, hHI⟩ := exists_initial_hamilton_ivey_region_and_scalar_lower_bound_tower F
  have hP3 : CollarWindowSupply.{u} pB := ⟨hcol, hrad⟩
  have hprof : ModelConstraintsSupply pB εProf.{u} := by
    refine ⟨hacc'.trans ((min_le_right _ _).trans (min_le_left _ _)), hord, ?_⟩
    have hte := StandardCap.transitionEnd_pos
    have hrad' := hrad
    unfold capWindowRadius at hrad'
    linarith only [hte, hrad']
  have hfresh := hfresh_of_certifiedTower T hcert F hF q hq hP3 hprof
    (hacc'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨δ₀w', hδ₀w', hlew, hδCw⟩ := kernelDelta_shrink_all hCbw hδ₀w
  obtain ⟨δ₀r', hδ₀r', hler, hδCr⟩ := kernelDelta_shrink_all hCbr hδ₀r
  have hpc : SurgeryParamCompat q 2 :=
    paramCompat_q_of_requestCap hq (fun j => by
      have h0 := hcap j
      have hr := (T.block j).radius_pos
      have hc0 := (T.request j).accuracyCap
      have hcp : 0 < (T.request j).accuracyCap := (T.ready j).2.cap_pos
      exact (le_mul_of_one_le_right (le_of_lt (mul_pos hcp hr))
        (le_add_of_nonneg_left (pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) j))).trans h0)
  obtain ⟨Θw, hΘw0⟩ := hresJ Cbw Rnw ζw δ₀w' m₀w hCbw hζw hδ₀w' hRnw hm₀w hfine hs hW Cdist
    εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  obtain ⟨Θr, hΘr0⟩ := hresJ8 Cbr Rnr ζr δ₀r' m₀r hCbr hζr hδ₀r' hRnr hm₀r hfine hs hW Cdist
    εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  obtain ⟨ΘF, hΘF⟩ := hresJF hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord ha₀ hHI
  obtain ⟨ΘF8, hΘF8⟩ := hresJF8 hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord
    ha₀ hHI
  have hanti := hOS.1
  have hCtt : Γf.Ctime ≤ retainedTimeCeiling.{u} Γ :=
    (DifferentialGeometry.RicciFlow.LongTime.fine_Ctime_le_p6Ctime hfine).trans
      (DifferentialGeometry.RicciFlow.LongTime.standardTimeCeiling_le_retainedTimeCeiling.{u} Γ)
  have hC2pos : (0 : ℝ) ≤ secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ := by
    have h1 := DifferentialGeometry.RicciFlow.LongTime.one_le_p6Bad.{u} Γ
    have h2 : 1200000 * p6Bad.{u} Γ ≤ retainedSecondParameter.{u} Γ :=
      (le_max_left _ _).trans (le_max_right _ _)
    have h3 := DifferentialGeometry.RicciFlow.LongTime.additional_term_le_second_closed_term_ceiling.{u} retainedSecondParameter.{u} Γ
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
      DifferentialGeometry.RicciFlow.LongTime.linkedCanonicalWindow_hasCanonicalWindow _ (hlink i hi b),
      fun i hi b => (hrel i hi).2.2.2.2.1 b⟩
  have hderC := DifferentialGeometry.RicciFlow.LongTime.timeDerivativeSupply_congr_mono hTD (fun _ _ => rfl) hCtt
  have hΘF4 := fun {T₀' : ℕ → ℝ} (h : ∀ n, ΘF n ≤ T₀' n) =>
    depth_crossing_residual_at_horizon_with_recent_cutoff_supply_of_driver_crossing_residual_with_recent_cutoff_supply Γ.epsilon_pos hεX hεN hεc hC2pos hanti hderC hfresh records
      hfineR (hΘF rfl rfl rfl rfl rfl h)
  have hΘF84 := fun {T₀' : ℕ → ℝ} (h : ∀ n, ΘF8 n ≤ T₀' n) =>
    depth_crossing_residual_at_horizon_with_neck_ceiling_and_recent_cutoff_supply_of_driver_crossing_residual_with_neck_ceiling_and_recent_cutoff_supply Γ.epsilon_pos hεX hεN hεc hC2pos hanti hderC hfresh
      records hfineR (hΘF8 rfl rfl rfl rfl rfl h)
  have hε11' : Γ.epsilon < 1 / 11 := hε11
  have hηpos : 0 < p6FineEta Γ.epsilon := p6FineEta_pos Γ.epsilon_pos
  have hη11 : p6FineEta Γ.epsilon < 1 / 11 := DifferentialGeometry.RicciFlow.LongTime.p6FineEta_lt_eleventh Γ
  let ΘJ : ℕ → ℝ := thetaJ.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI Γ.epsilon_pos hε11'
    (retainedTimeCeiling.{u} Γ)
  let ΘJ8 : ℕ → ℝ := thetaJ.{u} records hrcs hanti hδ₀ hfineR ha₀ hHI hηpos hη11
    (retainedTimeCeiling.{u} Γ)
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
  let fδ : ℕ → ℝ := fun n => max (Tδ n) (max (ΘJ n) (ΘJ8 n))
  obtain ⟨T₀, hT₀m, hbw, hbr, hbF, hbF8, hbδ⟩ : ∃ T₀ : ℕ → ℝ, Monotone T₀ ∧
      (∀ n, fw n ≤ T₀ n) ∧ (∀ n, fr n ≤ T₀ n) ∧ (∀ n, fF n ≤ T₀ n) ∧
      (∀ n, fF8 n ≤ T₀ n) ∧ ∀ n, fδ n ≤ T₀ n := by
    have key := common_T₀ fw fr fF (fun n => max (fF8 n) (fδ n))
    exact ⟨_, key.1, key.2.1, key.2.2.1, key.2.2.2.1,
      fun n => (le_max_left _ _).trans (key.2.2.2.2 n),
      fun n => (le_max_right _ _).trans (key.2.2.2.2 n)⟩
  have hT₀δ : ∀ (n : ℕ) (s : ℝ), T₀ n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1) :=
    fun n s hs => hTδ n s (((le_max_left _ _).trans (hbδ n)).trans hs)
  have hbwJ : ∀ n, ΘJ n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbδ n))
  have hbrJ : ∀ n, ΘJ8 n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans (hbδ n))
  have hbwΘ : ∀ n, Θw n ≤ T₀ n := fun n => (le_max_left _ _).trans (hbw n)
  have hbwThr : ∀ n, Lw n ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbw n))
  have hbwLam : ∀ n, LLam ≤ T₀ n :=
    fun n => (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbw n)))
  have hbwRec : ∀ n, LRec n ≤ T₀ n :=
    fun n => (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (hbw n)))
  let X : CanonicalCutoffConfiguration P g := CanonicalCutoffConfiguration.ofEngine Γ F q records T₀
  have hΘw4 := fun {T₀' : ℕ → ℝ} (h : ∀ n, Θw n ≤ T₀' n) (hJ : ∀ n, ΘJ n ≤ T₀' n)
      (hδ' : ∀ (n : ℕ) (s : ℝ), T₀' n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) =>
    driverResidualAndDepthExtension_of_eventTimeNeckResidual Γ.epsilon_pos hε11' hεX hεN hεc
      (csSeq_le_C1_ceiling.{u} Γ le_rfl) (csSeq_le_C2_ceiling.{u} Γ le_rfl)
      (ctSeq_le_Ctime_ceiling.{u} Γ le_rfl) hC2pos hanti hderC hfresh records hrcs hδ₀ hfineR
      ha₀ hHI hδ' hJ (hΘw0 rfl rfl rfl rfl rfl h hpc)
  have hΘr4 := fun {T₀' : ℕ → ℝ} (h : ∀ n, Θr n ≤ T₀' n) (hJ : ∀ n, ΘJ8 n ≤ T₀' n)
      (hδ' : ∀ (n : ℕ) (s : ℝ), T₀' n ≤ s → q.delta s ≤ 1 / ((n : ℝ) + 1)) =>
    localGapDepthExtensionResidualAtEightRadiusWithRefinedCeiling_of_eventTimeNeckResidual Γ.epsilon_pos hεX hεN hεc hηpos hη11
      (csSeq_le_fine_ceiling.{u} Γ) (ctSeq_le_fine_ceiling.{u} Γ) hC2pos hanti hderC
      hfresh records hrcs hδ₀ hfineR ha₀ hHI hδ' hJ (hΘr0 rfl rfl rfl rfl rfl h hpc)
  have hw4 := hΘw4 hbwΘ hbwJ hT₀δ
  have sJ := local_gap_cutoff_of_fresh_cutoff_records Cbw Rnw ζw δ₀w' m₀w hCbw
    (fun C n => (hζw C n).1) (fun C n => (hδ₀w' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbwThr
    hw4.1
    hδCw
    hbwLam
    (kappa_noncollapsing_at_four_radius_of_driver (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) Cbw Rnw ζw δ₀w' m₀w hanti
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
        exact ((eq_div_iff (hc k).ne').mp this).symm.trans (mul_comm _ _)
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
  have hr4 := hΘr4 hbrΘ hbrJ hT₀δ
  have sJ8 := exists_cutoff_records_and_scalar_control_with_radius_bound_of_slab_estimates_and_kappaSeedWindow Cbr Rnr ζr δ₀r' m₀r hCbr
    (fun C n => (hζr C n).1) (fun C n => (hδ₀r' C n).1) hanti hδ₀ records hnom hrcs hTD ha₀ hHI
    hbrThr
    hr4.1
    hδCr
    hbrLam
    (event_kappa_lower_bound_of_driver_of_scalar_curvature_ge_eight_mul (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) Cbr Rnr ζr δ₀r' m₀r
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
        exact ((eq_div_iff (hc k).ne').mp this).symm.trans (mul_comm _ _)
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
  have hF4 := hΘF4 (fun n => (le_max_left _ _).trans (hbF n))
  have hF84 := hΘF84 (fun n => (le_max_left _ _).trans (hbF8 n))
  have sF := local_curvature_radius_gap_of_recent_cutoff_supply hanti hδ₀ records hnom hTD hCtt ha₀ hHI
    (fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbF n)))
    hrcs hbwRec hbwLam
    (terminal_kappa_lower_bound_of_restricted_records (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) hanti hfresh hC2pos
      records hF4.1)
    (event_slab_kappa_lower_bound_of_restricted_records hanti hfresh records)
    (hF4.2 records hrcs hbwRec)
  have sF8 := local_curvature_radius_gap_of_recent_cutoff_supply_with_witness_ceiling hanti hδ₀ records hnom hTD hCtt ha₀ hHI
    (fun n => (le_max_left _ _).trans ((le_max_right _ _).trans (hbF8 n)))
    hrcs hbwRec hbwLam
    (terminal_kappa_lower_bound_of_restricted_records_of_scalar_curvature_ge_eight_mul (T₀ := X.T₀) (Qt := X.Qt) (a₀ := a₀) hanti hfresh
      hC2pos
      records hF84.1)
    (event_slab_kappa_lower_bound_of_restricted_records_of_scalar_curvature_ge_eight_mul hanti hfresh records)
    (hF84.2 records hrcs hbwRec)
  have hder := hderivL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl
      rfl rfl rfl rfl
  obtain ⟨Cgrad, hgrad⟩ := hgradL hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord
      rfl rfl rfl rfl rfl
  have hfoot := eventually_nonempty_bufferedFootprintData_of_freshHamiltonIveyCanonicalCore (P := P) (g := g) (F := F)
    (ε := Γ.epsilon)
    (C1 := firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ) (C2 := secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ)
    (Ctime := retainedTimeCeiling.{u} Γ) (q := q)
    (C1f := max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ))
    (C2f := 1200 * p6Bad.{u} Γ) (m := retainedTransitionMargin.{u} Γ) (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊)
    (Cg := Cgsel Γ Γf) (Cder := retainedTimeCeiling.{u} Γ) (Cgrad := Cgrad) hεc
    (hinit hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hrecT hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord)
    (hmargin hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl rfl rfl rfl)
    (hrecords hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord rfl rfl rfl rfl)
    hder hgrad (min_le_right _ _) hcol
    T hcert hF hq hacc' hrad hord
    (hdistLA hfine hs hW Cdist εReserve T hcert hS F q hF hq hacc hrad hord hcol rfl rfl rfl rfl)
    (hscaleSep hfine hs hW Cdist εReserve T hcert hS F q hF hq hLate hacc hrad hord rfl rfl rfl rfl)
    Γ.epsilon_pos hε11 hC1f hC2f (DifferentialGeometry.RicciFlow.LongTime.retainedTransitionMargin_pos.{u} Γ) hm1 le_rfl
  have hrest := (hB Γ.epsilon Γ.epsilon_pos hε11 hW hW hεX hεN hεc).2
    (C1 := X.C1) (C2 := X.C2)
    (Ctime := X.Ctime)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarse_le_retainedSecondCeiling.{u} Γ)
    (DifferentialGeometry.RicciFlow.LongTime.coarseConstant_toNNReal_le_retainedTimeCeiling.{u} Γ)
    (P := P) (g := g) (F := X.F) (q := X.q)
    (C1f := max (p6Bad.{u} Γ) 9 + Real.sqrt (p6Bad.{u} Γ))
    (C2f := 1200 * p6Bad.{u} Γ) (m := retainedTransitionMargin.{u} Γ) (kk := max 2 ⌈Γ.epsilon⁻¹⌉₊)
    Γf.Ctime X.T₀ X.Qt (cb := p6Bad.{u} Γ) hcb hL1 hL2
    hOS.1 hT₀m monotone_const hCtt
    (local_gap_estimate_at_eight_radius_with_refined_ceiling_mono_delta hler sJ8)
    sF
    sF8
    (capWindow_witness_of_late_linked_records Γ hP5L₀)
    (seed_distance_le_at_event_time_of_standard_ceiling P g (max 2 ⌈Γ.epsilon⁻¹⌉₊) εP6 hfine hs hW Cdist εReserve T hcert hS F q hF
      hq
        hacc hrad hord
      rfl rfl rfl rfl rfl rfl rfl)
    hfoot hE hcan₁ (DifferentialGeometry.RicciFlow.LongTime.retainedTwoLevelDomination.{u} Γ).2.2
  exact hWr X.ε T hS hfine rfl hs hW (F := X.F) (q := X.q) hF hq
    (Ctime := X.Ctime) rfl rfl
    (DifferentialGeometry.RicciFlow.LongTime.birthTime_and_coarseConstant_le_retainedTimeCeiling.{u} Γ).1
    (DifferentialGeometry.RicciFlow.LongTime.birthTime_and_coarseConstant_le_retainedTimeCeiling.{u} Γ).2
    Γf.Ctime X.T₀ X.Qt hT₀m monotone_const hCtt
    (local_gap_estimate_at_four_radius_mono_delta hlew sJ)
    hrest

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
