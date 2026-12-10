module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SpatialCanonicalConstants
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.OuterSupplyOfRetention
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.JointCanonicalLateCore
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ClosedBirthAccuracyReserve

@[expose] public section

open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem historyCanonicalSupply_mono_all {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε ε' C1 C2 C1' C2' : ℝ}
    (h : HistoryCanonicalSupply F ρ ε C1 C2) (hε : ε ≤ ε') (hsmall : ε' < 1 / 11)
    (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    HistoryCanonicalSupply F ρ ε' C1' C2' :=
  historyCanonicalSupply_mono
    (fun n t x hx => EventData.ObservedHistory.exists_witness_monoEps hε hsmall (h n t x hx)) h1 h2

theorem historyCanonicalSupply_monoEps {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε ε' C1 C2 : ℝ}
    (h : HistoryCanonicalSupply F ρ ε C1 C2) (hε : ε ≤ ε') (hsmall : ε' < 1 / 11) :
    HistoryCanonicalSupply F ρ ε' C1 C2 :=
  historyCanonicalSupply_mono_all h hε hsmall le_rfl le_rfl

theorem p6FineEta_lt_eleventh (Γ : ClosedBirthConstants) :
    p6FineEta Γ.epsilon < 1 / 11 := by
  have h1 := p6FineEta_le Γ.epsilon
  have h2 := Γ.epsilon_small
  linarith

def FineOf (Γf Γ : ClosedBirthConstants) : Prop :=
  Γf.epsilon ≤ p6FineEta Γ.epsilon ∧ DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ ∧
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ ∧ Γf.Ctime ≤ Γ.Ctime

def coarsenTo (Γf : ClosedBirthConstants) (εc : ℝ) (h0 : 0 < εc) (h1 : εc < 1 / 100)
    (hcone : εc ≤ coneAccuracy) : ClosedBirthConstants where
  epsilon := εc
  C1 := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf
  C2 := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf
  C1s := Γf.C1s
  C2s := Γf.C2s
  Cs := Γf.Cs
  tauMin := Γf.tauMin
  Cbirth := Γf.Cbirth
  Ctime := Γf.Ctime
  Cgrad := Γf.Cgrad
  epsilon_pos := h0
  epsilon_small := h1
  C1_ge_one := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_first_ceiling.{u} Γf
  C2_ge_one := DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_second_ceiling.{u} Γf
  C1spatial_ge_one := Γf.C1spatial_ge_one
  C2spatial_ge_one := Γf.C2spatial_ge_one
  Cs_ge_one := Γf.Cs_ge_one
  tauMin_pos := Γf.tauMin_pos
  Cbirth_ge_one := Γf.Cbirth_ge_one
  epsilon_cone := hcone

theorem fineOf_coarsenTo (Γf : ClosedBirthConstants) (εc : ℝ) (h0 : 0 < εc)
    (h1 : εc < 1 / 100) (hcone : εc ≤ coneAccuracy) (hf : Γf.epsilon ≤ p6FineEta εc) :
    FineOf.{u} Γf (coarsenTo.{u} Γf εc h0 h1 hcone) := by
  refine ⟨hf, ?_, ?_, le_rfl⟩
  · exact (le_max_left _ _ :
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ strongC1.{u} εc (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf)).trans
      (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.strongC1_le.{u} (coarsenTo.{u} Γf εc h0 h1 hcone))
  · exact (le_max_left _ _ :
      DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ strongC2.{u} εc (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf) Γf.Cgrad).trans
      (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.strongC2_le.{u} (coarsenTo.{u} Γf εc h0 h1 hcone))

theorem FineOf.epsilon_le {Γf Γ : ClosedBirthConstants} (h : FineOf.{u} Γf Γ) :
    Γf.epsilon ≤ Γ.epsilon := by
  have h1 := p6FineEta_le Γ.epsilon
  have h2 := Γ.epsilon_pos
  linarith [h.1]

theorem coarseFine_le_p6BadC (Γ : ClosedBirthConstants) :
    p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤ p6BadC.{u} Γ :=
  (le_max_left _ _ :
    p6CoarseC.{u} (p6FineEta Γ.epsilon) ≤ p6FineC.{u} Γ.epsilon).trans
    (le_max_left _ _ : p6FineC.{u} Γ.epsilon ≤ p6BadC.{u} Γ)

theorem firstCeiling_le_badPointConstant (Γ : ClosedBirthConstants) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ ≤ p6BadC.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem secondCeiling_le_badPointConstant (Γ : ClosedBirthConstants) :
    DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ ≤ p6BadC.{u} Γ :=
  (le_max_right _ _).trans (le_max_right _ _)

def enlargedFirstClosedTermThreshold (Γ : ClosedBirthConstants) : ℝ :=
  max (firstStandardAdditionalCeiling.{u} Γ)
    (2 * (max (p6BadC.{u} Γ) 9 + Real.sqrt (p6BadC.{u} Γ)))

def enlargedSecondClosedTermThreshold (Γ : ClosedBirthConstants) : ℝ :=
  max (secondStandardAdditionalCeiling.{u} Γ) (1200000 * p6BadC.{u} Γ)

theorem two_mul_bad_le (Γ : ClosedBirthConstants) :
    2 * (max (p6BadC.{u} Γ) 9 + Real.sqrt (p6BadC.{u} Γ)) ≤
      firstClosedTermCeiling.{u} enlargedFirstClosedTermThreshold.{u} Γ :=
  (le_max_right _ _ : _ ≤ enlargedFirstClosedTermThreshold.{u} Γ).trans (X_le enlargedFirstClosedTermThreshold.{u} Γ)

theorem bad_le (Γ : ClosedBirthConstants) :
    1200000 * p6BadC.{u} Γ ≤ secondClosedTermCeiling.{u} enlargedSecondClosedTermThreshold.{u} Γ :=
  (le_max_right _ _ : _ ≤ enlargedSecondClosedTermThreshold.{u} Γ).trans (additional_term_le_second_closed_term_ceiling enlargedSecondClosedTermThreshold.{u} Γ)

theorem badPointConstant_le_badPointCeilingC1 (Γ : ClosedBirthConstants) :
    p6BadC.{u} Γ ≤ firstClosedTermCeiling.{u} enlargedFirstClosedTermThreshold.{u} Γ := by
  have h := two_mul_bad_le Γ
  have hs := Real.sqrt_nonneg (p6BadC.{u} Γ)
  have hm : p6BadC.{u} Γ ≤ max (p6BadC.{u} Γ) 9 := le_max_left _ _
  have h9 : (9 : ℝ) ≤ max (p6BadC.{u} Γ) 9 := le_max_right _ _
  linarith

theorem badPointConstant_le_badPointCeilingC2 (Γ : ClosedBirthConstants) :
    p6BadC.{u} Γ ≤ secondClosedTermCeiling.{u} enlargedSecondClosedTermThreshold.{u} Γ := by
  have h := bad_le Γ
  have h1 := (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.one_le_first_ceiling.{u} Γ).trans (firstCeiling_le_badPointConstant Γ)
  linarith

theorem outerSupply_twoLevel {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γf P g Cdist cMax Dstar εReserve}
    (hS : SameConstructionRetentionSupplyPlus T) (hfine : FineOf.{u} Γf Γ)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t)
    {C1 C2 : ℝ} {Ctime : ℝ≥0} (hC1 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ ≤ C1) (hC2 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ ≤ C2)
    (hCt : Γ.Ctime ≤ Ctime) :
    AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply F q.neckRadius Γ.epsilon C1 C2 ∧
      HistoryCanonicalSupply F q.neckRadius (p6FineEta Γ.epsilon)
        (p6BadC.{u} Γ) (p6BadC.{u} Γ) ∧
      TimeDerivativeSupply F q.neckRadius Ctime := by
  have hf1 : max Γf.C1s Γf.Cbirth ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.oldC1_le.{u} Γf).trans hfine.2.1
  have hf2 : max Γf.C2s (max Γf.Cbirth (Γf.Cgrad : ℝ)) ≤ DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ :=
    (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.oldC2_le.{u} Γf).trans hfine.2.2.1
  obtain ⟨hanti, hcanf, hTD⟩ := outerSupply_of_scrsPlus hS F q hF hq (hf1.trans hC1)
    (hf2.trans hC2) (hfine.2.2.2.trans hCt)
  have hfineLt := p6FineEta_lt_eleventh Γ
  have hΓ : Γ.epsilon < 1 / 11 := by
    have := Γ.epsilon_small
    linarith
  refine ⟨hanti, historyCanonicalSupply_monoEps hcanf hfine.epsilon_le hΓ, ?_, hTD⟩
  obtain ⟨-, hcan₁, -⟩ := outerSupply_of_scrsPlus hS F q hF hq
    (hf1.trans (firstCeiling_le_badPointConstant Γ)) (hf2.trans (secondCeiling_le_badPointConstant Γ)) le_rfl
  exact historyCanonicalSupply_monoEps hcan₁ hfine.1 hfineLt

theorem hcan1_of_scrsPlus_fine {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower pB Γf P g Cdist cMax Dstar εReserve}
    (hS : SameConstructionRetentionSupplyPlus T) (hfine : FineOf.{u} Γf Γ)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) :
    HistoryCanonicalSupply F q.neckRadius (p6FineEta Γ.epsilon)
      (p6BadC.{u} Γ) (p6BadC.{u} Γ) :=
  (outerSupply_twoLevel hS hfine F q hF hq (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γ))
    (le_refl (DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γ)) (le_refl Γ.Ctime)).2.2.1

def HSpineTwoLevel (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ, (∀ Γ Γf, 0 < εsp Γ Γf) ∧
    ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
    ∀ (S : History.PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (q : CutoffParameters),
    F.tower = S.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
      q.neckRadius t = (chainDiagonal S).neckRadius t) →
    pB.modelAccuracy ≤ εsp Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder →
    ∀ A : ℝ, 1 < A →
    (∃ κ'' : ℝ, 0 < κ'' ∧ ∃ T : ℝ, 0 < T ∧
      ∀ n, let H := (F.tower.history n).toHistory;
      ∀ (t : Icc (0 : ℝ) H.horizon) (p : (H.stageAt t).Carrier) (r : ℝ),
        T ≤ (t : ℝ) → 2 * r ^ 2 < (t : ℝ) → hasSmallParabolicCurvature H t p r →
        ENNReal.ofReal (A⁻¹ * r ^ 3) ≤ DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage t) t) p r →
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
            DifferentialGeometry.Geometry.Measure.ballVolume (H.stageMetric (H.activeStage v) v) x ρ') →
      LargerBallCanonicalLateSupply F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
        (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) →
      LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A

def hasTwoLevelCanonicalLateCore (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ, (∀ Γ Γf, 0 < εP6 Γ Γf) ∧
    ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
    Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} →
    ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
      (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
    (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j (T.block j) (T.lookahead j)
      (T.request j)) →
    SameConstructionRetentionSupplyPlus T →
    ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
    pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder →
    CanonicalLateCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
      (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ)

def GapTop7Statement (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  HSpineTwoLevel.{u} P g → hasTwoLevelCanonicalLateCore.{u} P g → enhancedSurgeryFullExistence P g

def HpbaseTwoLevel (εW : ℝ) (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf.{u} Γf Γ ∧
    Γ.epsilon ≤ εStrong.{u} ∧ Γ.epsilon ≤ εW ∧
    Γf.epsilon ≤ εStrong.{u} ∧ Γf.epsilon ≤ εW ∧
    ∀ εReserve : ℝ, 0 < εReserve →
    ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γf P g 1),
      prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
      collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
      ∀ j : ℕ, BlockStep pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve j

def epsCoarse (εW : ℝ) : ℝ :=
  min (1 / 200) (min coneAccuracy (min εStrong.{u} εW))

theorem epsCoarse_pos {εW : ℝ} (hεW : 0 < εW) : 0 < epsCoarse.{u} εW :=
  lt_min (by norm_num) (lt_min coneAccuracy_pos (lt_min fullNeckAccuracy_pos hεW))

theorem hpbaseTwoLevel_of_accuracy (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hacc : ∀ εcap : ℝ, 0 < εcap →
      ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), Γ.epsilon ≤ εStrong.{u} ∧
        Γ.epsilon ≤ εcap ∧
        ∀ εReserve : ℝ, 0 < εReserve →
        ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γ P g 1),
          prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
          prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
          collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
          ∀ j : ℕ, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j)
    (εW : ℝ) (hεW : 0 < εW) : HpbaseTwoLevel.{u} εW P g := by
  have hc0 : 0 < epsCoarse.{u} εW := epsCoarse_pos hεW
  have hc1 : epsCoarse.{u} εW < 1 / 100 :=
    (min_le_left _ _).trans_lt (by norm_num)
  have hccone : epsCoarse.{u} εW ≤ coneAccuracy :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcs : epsCoarse.{u} εW ≤ εStrong.{u} :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcW : epsCoarse.{u} εW ≤ εW :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcap : 0 < min εW (p6FineEta (epsCoarse.{u} εW)) :=
    lt_min hεW (p6FineEta_pos hc0)
  obtain ⟨Cdist, Γf, hfs, hfcap, hmake⟩ := hacc _ hcap
  refine ⟨Cdist, coarsenTo.{u} Γf (epsCoarse.{u} εW) hc0 hc1 hccone, Γf,
    fineOf_coarsenTo Γf _ hc0 hc1 hccone (hfcap.trans (min_le_right _ _)), hcs, hcW, hfs,
    hfcap.trans (min_le_left _ _), hmake⟩

theorem hpbaseTwoLevel (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    HpbaseTwoLevel.{u} epsW.{u} P g :=
  hpbaseTwoLevel_of_accuracy P g (hpbase_accuracy P g) epsW.{u}
    epsW_pos.{u}

theorem enhanced_surgery_full_existence_of_chain_and_cone {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε ≤ coneAccuracy ∧
        (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
          q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
        CanonicalConstantsSupply ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
        AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
        HistoryCanonicalSupply F q.neckRadius ε C1 C2 ∧
        (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
          (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
        Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply records ∧
        LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) ∧
        LinkedWindowsSupply records ∧ TimeDerivativeSupply F q.neckRadius C.Ctime ∧
        LateLinkedRecordsSupply F q ∧ LargerBallCanonicalLateSupply F ε C1 C2 ∧
        strongCanonicalSupply F q.neckRadius ε C1 C2 ∧
        CompatibleCapsSupply F q records ∧ FrontierCollarSupplyFull F q) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨_, F, q, κ, records, ε, C1, C2, -, hcone, ⟨hfixed, hrad, hord, hacc⟩, hconst, hκ,
    hκanti, hδanti, hρanti, hcan, hnc, hδlim, hrecent, hS8, hP1, hP2, hP5, hP6, hStrong, hCompat,
    hRFC⟩ := hext
  have hδ := supply1_of_astra q hδanti hδlim
  refine ⟨q.delta, F, hδ.1, hδ.2, ⟨EnhancedSurgeryProfile.toFull
    (enhancedProfileOfSupplies F q records _ C1 C2 κ (diagonalAccuracy q.delta) C.Ctime
      hρanti hconst (supply5_of_astra F q _ C1 C2 hcan)
      (supply6_of_astra F κ _ hκ hκanti hnc) (largerBallAccuracySupply_diagonal q hδanti) hS8 hrecent
      ⟨hP1, hP2, collarWindowSupply_of_static hfixed hrad hP3,
        coneEpsilonSupply_of_le_coneAccuracy hcone, hP5, hP6, hStrong, hCompat,
        modelConstraintsSupply_of_static hacc hord hrad hprof,
        frontierCollarSupply_of_full hRFC⟩) hRFC⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
