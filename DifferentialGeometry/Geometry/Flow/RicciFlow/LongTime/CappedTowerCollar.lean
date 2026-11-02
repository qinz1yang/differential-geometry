import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalSupplyCoarsening
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RetainedCoreCeilings
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.AccuracyTower
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelBaseParameters
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreDefinition
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Topology.ThreeManifold.EventData
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedAdmissibilityFromGapsAndCollarAccuracyCap

set_option autoImplicit false

noncomputable section

universe u

section V8Engine

open Set Filter DifferentialGeometry MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open DifferentialGeometry.RicciFlow.LongTime (p6Coarse one_le_p6Coarse p6CoarseC_le_p6Coarse)

theorem a12EnhancedFull_of_collar_hcap (P : OrientedThreeStage.{u})
    (g : P.Metric)
    (Rn : ClosedBirthConstants → ℝ) (mn : ClosedBirthConstants → ℕ)
    (hspine : ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ,
      (∀ Γ Γf, 0 < εsp Γ Γf) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ → ∀
      (S : PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      TimeDerivativeSupply F q.neckRadius Γf.Ctime →
      pB.modelAccuracy ≤ εsp Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder → (Rn Γf ≤ pB.modelRadius ∧ mn Γf ≤ pB.modelOrder) →
      ∀ A : ℝ, 1 < A →
      (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
        ∀ n, let H := (F.tower.history n).toHistory;
        ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
          T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
          ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ ballVolume (H.stageMetric (H.activeStage t) t) p r →
          q.neckRadius t ≤ r →
          ∀ (aSeed : Icc (0 : ℝ) H.horizon) (haT : aSeed ≤ t),
            (aSeed : ℝ) = (t : ℝ) - r ^ 2 →
          ∀ seedTrace : BackwardPointTrace H (H.activeStage aSeed) (H.activeStage t)
            (H.activeStage_mono haT) p,
          ∀ (v : Icc (0 : ℝ) H.horizon) (hav : aSeed ≤ v) (hvt : v ≤ t),
            (t : ℝ) - r ^ 2 / 2 ≤ (v : ℝ) →
          ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage v) v)
            (seedTrace.point (H.activeStage v) (H.activeStage_mono hav) (H.activeStage_mono hvt))
            (A * r),
          ∀ ρ' : ℝ, 0 ≤ ρ' → ρ' < r / 100 → H.isParabolicallyRmControlledBall v x ρ' →
            ENNReal.ofReal (κ'' * ρ' ^ 3) ≤
              ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
        CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ)
          (secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ) (retainedTimeCeiling.{u} Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hp :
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
        2 ≤ pB.modelOrder → collarAdmitsAllOrders.{u} pB.fixed.collarLength
          pB.fixed.collar_pos →
        CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} retainedFirstParameter.{u} Γ)
          (secondClosedTermCeiling.{u} retainedSecondParameter.{u} Γ) (retainedTimeCeiling.{u} Γ)) :
    enhancedSurgeryFullExistence P g :=
  a12EnhancedFull_of_gaps_v8Collar_hcap P g retainedFirstParameter.{u} retainedSecondParameter.{u}
    retainedTimeCeiling.{u} Rn mn hspine hp

end DifferentialGeometry.RicciFlow.LongTime

end V8Engine
