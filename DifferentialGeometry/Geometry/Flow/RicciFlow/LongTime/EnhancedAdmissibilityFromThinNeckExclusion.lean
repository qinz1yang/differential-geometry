module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSurgeryProfileFromSpineAndCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelTimeFromVanishingNeckRatio
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedAdmissibilityFromRegularNeckExclusion

public section


set_option autoImplicit false

noncomputable section

open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold NNReal Topology ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC p6FineEta p6FineEta_pos epsW)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower capWindowRadius FineOf BudgetCertificate SameConstructionRetentionSupplyPlus chainDiagonal firstClosedTermCeiling secondClosedTermCeiling firstStandardAdditionalCeiling secondStandardAdditionalCeiling p6Ctime p6BadC htransMBad)


open scoped DifferentialGeometry.RicciFlow.Surgery.Topology












theorem enhancedAdmissibilityFull_of_thinNeckExclusion_and_cutoffEstimates (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hnzero :
        ∃ ε₀ : ℝ, 0 < ε₀ ∧
          ∀ {pBase : Surgery.Topology.CutoffParameters} {Γf : ClosedBirthConstants}
            {ε C1 C2 : ℝ} {Ctime : ℝ≥0}
            (S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
            (q : Surgery.Topology.CutoffParameters), F.tower = S.tower →
            (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal S).delta t ∧
              q.neckRadius t = (LongTime.chainDiagonal S).neckRadius t) →
            pBase.modelAccuracy ≤ ε₀ → LongTime.capWindowRadius + 1 ≤ pBase.modelRadius →
            2 ≤ pBase.modelOrder → DifferentialGeometry.RicciFlow.LongTime.CanonicalLateTimeCore F ε C1 C2 Ctime →
            ε ≤ Surgery.Topology.coneAccuracy →
            DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ C1 → DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ C2 →
          ∀ A : ℝ, 0 < A →
          ∀ idx : ℕ → ℕ,
          let H : ℕ → ObservedHistory.{u} := fun i => (F.tower.history (idx i)).toHistory
          ∀ (t : ∀ i, Icc (0 : ℝ) (H i).horizon) (s : ℕ → DifferentialGeometry.RicciFlow.LongTime.RegularSlice F.observation),
            (∀ i, (s i).time = (t i : ℝ)) →
          ∀ (p x : ∀ i, ((H i).stageAt (t i)).Carrier) (r : ℕ → ℝ),
            (∀ i, 2 * r i ^ 2 < (t i : ℝ)) →
            (∀ i, DifferentialGeometry.RicciFlow.LongTime.hasSmallParabolicCurvature (H i) (t i) (p i) (r i)) →
            (∀ i, ENNReal.ofReal (A⁻¹ * r i ^ 3) ≤
              DifferentialGeometry.Geometry.Measure.ballVolume ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (r i)) →
            (∀ i, x i ∈ riemannianBallOf
              ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (p i) (A * r i)) →
            Tendsto (fun i => (t i : ℝ)) atTop atTop →
            Tendsto (fun i => metricScalarAt
              ((H i).stageMetric ((H i).activeStage (t i)) (t i)) (x i) * r i ^ 2) atTop atTop →
            (∀ i, r i < q.neckRadius (t i)) →
            Tendsto (fun i => r i / q.neckRadius (t i)) atTop (𝓝 0) →
            Tendsto (fun i => r i / Real.sqrt (t i : ℝ)) atTop (𝓝 0) →
          False)
    (εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hεP6 : ∀ Γ Γf, 0 < εP6 Γ Γf)
    (Csel :
      ∀ {pB : Surgery.Topology.CutoffParameters}, ClosedBirthConstants →
      ∀ {Γf : ClosedBirthConstants} {Cdist : ℝ≥0} {εReserve : ℝ},
      LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve →
      DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g → Surgery.Topology.CutoffParameters → ℝ≥0)
    (T₀sel Qtsel :
      ∀ {pB : Surgery.Topology.CutoffParameters}, ClosedBirthConstants →
      ∀ {Γf : ClosedBirthConstants} {Cdist : ℝ≥0} {εReserve : ℝ},
      LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve →
      DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g → Surgery.Topology.CutoffParameters → ℕ → ℝ)
    (hmono :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ LongTime.εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      Monotone (T₀sel Γ T F q) ∧ Monotone (Qtsel Γ T F q))
    (Cgsel : ClosedBirthConstants → ClosedBirthConstants → ℝ)
    (hgapJ : EnhancedAdmissibilityFromRegularNeckExclusion.GapResolventOfEventSlab P g εP6 Csel T₀sel Qtsel)
    (hgapJ8 : EnhancedAdmissibilityFromRegularNeckExclusion.FineGapResolventOfEventSlab P g εP6 Csel T₀sel Qtsel)
    (hgapJF : EnhancedAdmissibilityFromRegularNeckExclusion.GapResolventOfTerminalSlab P g εP6 Csel T₀sel Qtsel)
    (hgapJF8 : EnhancedAdmissibilityFromRegularNeckExclusion.FineGapResolventOfTerminalSlab P g εP6 Csel T₀sel Qtsel)
    (hmargin : EnhancedAdmissibilityFromRegularNeckExclusion.Margin P g εP6)
    (hrecords : EnhancedAdmissibilityFromRegularNeckExclusion.Records P g εP6)
    (hpinch : EnhancedAdmissibilityFromRegularNeckExclusion.Pinch P g εP6)
    (hderivL : EnhancedAdmissibilityFromRegularNeckExclusion.DerivL P g εP6 Cgsel)
    (hgradL : EnhancedAdmissibilityFromRegularNeckExclusion.GradL P g εP6 Cgsel)
    (hdistLA : EnhancedAdmissibilityFromRegularNeckExclusion.BackwardDistanceBoundAtRegularCrossing P g εP6)
    (hscaleSep : EnhancedAdmissibilityFromRegularNeckExclusion.ScaleSep P g εP6)
    (hcollar :
      ∀ {pB : Surgery.Topology.CutoffParameters} {Γ Γf : ClosedBirthConstants}, LongTime.FineOf.{u} Γf Γ →
      Γ.epsilon ≤ LongTime.εStrong.{u} → Γ.epsilon ≤ LongTime.epsW.{u} →
      ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : LongTime.BlockTower pB Γf P g Cdist 1 (LongTime.capWindowRadius + 1) εReserve),
      (∀ j, LongTime.BudgetCertificate pB.recenterConstant Γf.Ctime j
        (T.block j) (T.lookahead j) (T.request j)) →
      LongTime.SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : Surgery.Topology.CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (LongTime.chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (LongTime.chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ Γf → LongTime.capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      DifferentialGeometry.RicciFlow.LongTime.collarAdmitsAllOrders.{u} pB.fixed.collarLength
        pB.fixed.collar_pos) :
    DifferentialGeometry.RicciFlow.LongTime.enhancedSurgeryFullExistence P g := by
  have hspine := DifferentialGeometry.RicciFlow.LongTime.hspineTwoLevelTime_of_hnzero P g hnzero
  have hp6b := canonicalLateTimeCore_of_gapEstimates P g εP6 hεP6 Csel T₀sel Qtsel hmono Cgsel hgapJ hgapJ8
    hgapJF hgapJF8 hmargin hrecords hpinch hderivL hgradL hdistLA hscaleSep hcollar
  exact DifferentialGeometry.RicciFlow.LongTime.enhanced_surgery_full_existence_of_two_level_gap_contracts P g hspine hp6b



end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
