import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.A12GapTopV6FwdC11GT6
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6OuterCompatCXOU
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6GoodConstantsP6P
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6ReserveAccuracyCXOU2
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HrestJointPrefixP6HP

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Collapse
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem historyCanonicalSupply_monoEps_C11G2 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε ε' C1 C2 : ℝ}
    (h : HistoryCanonicalSupply_C11S F ρ ε C1 C2) (hε : ε ≤ ε') (hsmall : ε' < 1 / 11) :
    HistoryCanonicalSupply_C11S F ρ ε' C1 C2 := fun n t x hx =>
  ObservedHistory.exists_witness_monoEps_P6P hε hsmall (h n t x hx)

theorem historyCanonicalSupply_mono_all_C11G2 {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {ρ : ℝ → ℝ} {ε ε' C1 C2 C1' C2' : ℝ}
    (h : HistoryCanonicalSupply_C11S F ρ ε C1 C2) (hε : ε ≤ ε') (hsmall : ε' < 1 / 11)
    (h1 : C1 ≤ C1') (h2 : C2 ≤ C2') :
    HistoryCanonicalSupply_C11S F ρ ε' C1' C2' :=
  historyCanonicalSupply_mono_C12X (historyCanonicalSupply_monoEps_C11G2 h hε hsmall) h1 h2

theorem p6FineEta_lt_eleventh_C11G2 (Γ : ClosedBirthConstants) :
    p6FineEta_C11GT6 Γ.epsilon < 1 / 11 := by
  have h1 := p6FineEta_le_C11GT6 Γ.epsilon
  have h2 := Γ.epsilon_small
  linarith

def FineOf_C11G2 (Γf Γ : ClosedBirthConstants) : Prop :=
  Γf.epsilon ≤ p6FineEta_C11GT6 Γ.epsilon ∧ C1ceil_C11SC.{u} Γf ≤ C1ceil_C11SC.{u} Γ ∧
    C2ceil_C11SC.{u} Γf ≤ C2ceil_C11SC.{u} Γ ∧ Γf.Ctime ≤ Γ.Ctime

def coarsenTo_C11G2 (Γf : ClosedBirthConstants) (εc : ℝ) (h0 : 0 < εc) (h1 : εc < 1 / 100)
    (hcone : εc ≤ coneAccuracy) : ClosedBirthConstants where
  epsilon := εc
  C1 := C1ceil_C11SC.{u} Γf
  C2 := C2ceil_C11SC.{u} Γf
  C1s := Γf.C1s
  C2s := Γf.C2s
  Cs := Γf.Cs
  tauMin := Γf.tauMin
  Cbirth := Γf.Cbirth
  Ctime := Γf.Ctime
  Cgrad := Γf.Cgrad
  epsilon_pos := h0
  epsilon_small := h1
  C1_ge_one := one_le_C1ceil_C11SC.{u} Γf
  C2_ge_one := one_le_C2ceil_C11SC.{u} Γf
  C1s_ge_one := Γf.C1s_ge_one
  C2s_ge_one := Γf.C2s_ge_one
  Cs_ge_one := Γf.Cs_ge_one
  tauMin_pos := Γf.tauMin_pos
  Cbirth_ge_one := Γf.Cbirth_ge_one
  epsilon_cone := hcone

theorem fineOf_coarsenTo_C11G2 (Γf : ClosedBirthConstants) (εc : ℝ) (h0 : 0 < εc)
    (h1 : εc < 1 / 100) (hcone : εc ≤ coneAccuracy) (hf : Γf.epsilon ≤ p6FineEta_C11GT6 εc) :
    FineOf_C11G2.{u} Γf (coarsenTo_C11G2.{u} Γf εc h0 h1 hcone) := by
  refine ⟨hf, ?_, ?_, le_rfl⟩
  · exact (le_max_left _ _ :
      C1ceil_C11SC.{u} Γf ≤ strongC1_C11SC.{u} εc (C1ceil_C11SC.{u} Γf)).trans
      (strongC1_le_C1ceil_C11SC.{u} (coarsenTo_C11G2.{u} Γf εc h0 h1 hcone))
  · exact (le_max_left _ _ :
      C2ceil_C11SC.{u} Γf ≤ strongC2_C11SC.{u} εc (C2ceil_C11SC.{u} Γf) Γf.Cgrad).trans
      (strongC2_le_C2ceil_C11SC.{u} (coarsenTo_C11G2.{u} Γf εc h0 h1 hcone))

theorem FineOf_C11G2.epsilon_le {Γf Γ : ClosedBirthConstants} (h : FineOf_C11G2.{u} Γf Γ) :
    Γf.epsilon ≤ Γ.epsilon := by
  have h1 := p6FineEta_le_C11GT6 Γ.epsilon
  have h2 := Γ.epsilon_pos
  linarith [h.1]

theorem fineC_le_p6BadC_C11G2 (Γ : ClosedBirthConstants) :
    p6FineC_C11GT6.{u} Γ.epsilon ≤ p6BadC_C11G2.{u} Γ :=
  le_max_left _ _

theorem coarseFine_le_p6BadC_C11G2 (Γ : ClosedBirthConstants) :
    p6CoarseC_C11GT6.{u} (p6FineEta_C11GT6 Γ.epsilon) ≤ p6BadC_C11G2.{u} Γ :=
  (le_max_left _ _ : _ ≤ p6FineC_C11GT6.{u} Γ.epsilon).trans (fineC_le_p6BadC_C11G2 Γ)

theorem C1ceil_le_p6BadC_C11G2 (Γ : ClosedBirthConstants) :
    C1ceil_C11SC.{u} Γ ≤ p6BadC_C11G2.{u} Γ :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem C2ceil_le_p6BadC_C11G2 (Γ : ClosedBirthConstants) :
    C2ceil_C11SC.{u} Γ ≤ p6BadC_C11G2.{u} Γ :=
  (le_max_right _ _).trans (le_max_right _ _)

def p6X1two_C11G2 (Γ : ClosedBirthConstants) : ℝ :=
  max (p6X1std_C11GT6.{u} Γ)
    (2 * (max (p6BadC_C11G2.{u} Γ) 9 + Real.sqrt (p6BadC_C11G2.{u} Γ)))

def p6X2two_C11G2 (Γ : ClosedBirthConstants) : ℝ :=
  max (p6X2std_C11GT6.{u} Γ) (1200000 * p6BadC_C11G2.{u} Γ)

theorem C1P6std_le_C1P6two_C11G2 (Γ : ClosedBirthConstants) :
    C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ ≤ C1P6_C11GT6.{u} p6X1two_C11G2.{u} Γ :=
  max_le_max le_rfl (le_max_left _ _)

theorem C2P6std_le_C2P6two_C11G2 (Γ : ClosedBirthConstants) :
    C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ ≤ C2P6_C11GT6.{u} p6X2two_C11G2.{u} Γ :=
  max_le_max le_rfl (le_max_left _ _)

theorem two_mul_bad_le_C1P6two_C11G2 (Γ : ClosedBirthConstants) :
    2 * (max (p6BadC_C11G2.{u} Γ) 9 + Real.sqrt (p6BadC_C11G2.{u} Γ)) ≤
      C1P6_C11GT6.{u} p6X1two_C11G2.{u} Γ :=
  (le_max_right _ _ : _ ≤ p6X1two_C11G2.{u} Γ).trans (X_le_C1P6_C11GT6 p6X1two_C11G2.{u} Γ)

theorem bad_le_C2P6two_C11G2 (Γ : ClosedBirthConstants) :
    1200000 * p6BadC_C11G2.{u} Γ ≤ C2P6_C11GT6.{u} p6X2two_C11G2.{u} Γ :=
  (le_max_right _ _ : _ ≤ p6X2two_C11G2.{u} Γ).trans (X_le_C2P6_C11GT6 p6X2two_C11G2.{u} Γ)

theorem p6BadC_le_C1P6two_C11G2 (Γ : ClosedBirthConstants) :
    p6BadC_C11G2.{u} Γ ≤ C1P6_C11GT6.{u} p6X1two_C11G2.{u} Γ := by
  have h := two_mul_bad_le_C1P6two_C11G2 Γ
  have hs := Real.sqrt_nonneg (p6BadC_C11G2.{u} Γ)
  have hm : p6BadC_C11G2.{u} Γ ≤ max (p6BadC_C11G2.{u} Γ) 9 := le_max_left _ _
  have h9 : (9 : ℝ) ≤ max (p6BadC_C11G2.{u} Γ) 9 := le_max_right _ _
  linarith

theorem p6BadC_le_C2P6two_C11G2 (Γ : ClosedBirthConstants) :
    p6BadC_C11G2.{u} Γ ≤ C2P6_C11GT6.{u} p6X2two_C11G2.{u} Γ := by
  have h := bad_le_C2P6two_C11G2 Γ
  have h1 := (one_le_C1ceil_C11SC.{u} Γ).trans (C1ceil_le_p6BadC_C11G2 Γ)
  linarith

theorem outerSupply_twoLevel_C11G2 {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower_C11W pB Γf P g Cdist cMax Dstar εReserve}
    (hS : SameConstructionRetentionSupplyPlus_C11GT6 T) (hfine : FineOf_C11G2.{u} Γf Γ)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t)
    {C1 C2 : ℝ} {Ctime : ℝ≥0} (hC1 : C1ceil_C11SC.{u} Γ ≤ C1) (hC2 : C2ceil_C11SC.{u} Γ ≤ C2)
    (hCt : Γ.Ctime ≤ Ctime) :
    AntitoneOn q.neckRadius (Ici 0) ∧
      HistoryCanonicalSupply_C11S F q.neckRadius Γ.epsilon C1 C2 ∧
      HistoryCanonicalSupply_C11S F q.neckRadius (p6FineEta_C11GT6 Γ.epsilon)
        (p6BadC_C11G2.{u} Γ) (p6BadC_C11G2.{u} Γ) ∧
      TimeDerivativeSupply_C11E F q.neckRadius Ctime := by
  have hf1 : max Γf.C1s Γf.Cbirth ≤ C1ceil_C11SC.{u} Γ :=
    (oldC1_le_C1ceil_C11SC.{u} Γf).trans hfine.2.1
  have hf2 : max Γf.C2s (max Γf.Cbirth (Γf.Cgrad : ℝ)) ≤ C2ceil_C11SC.{u} Γ :=
    (oldC2_le_C2ceil_C11SC.{u} Γf).trans hfine.2.2.1
  obtain ⟨hanti, hcanf, hTD⟩ := outerSupply_of_scrsPlus_CXOU hS F q hF hq (hf1.trans hC1)
    (hf2.trans hC2) (hfine.2.2.2.trans hCt)
  have hfineLt := p6FineEta_lt_eleventh_C11G2 Γ
  have hΓ : Γ.epsilon < 1 / 11 := by
    have := Γ.epsilon_small
    linarith
  refine ⟨hanti, historyCanonicalSupply_monoEps_C11G2 hcanf hfine.epsilon_le hΓ, ?_, hTD⟩
  obtain ⟨-, hcan₁, -⟩ := outerSupply_of_scrsPlus_CXOU hS F q hF hq
    (hf1.trans (C1ceil_le_p6BadC_C11G2 Γ)) (hf2.trans (C2ceil_le_p6BadC_C11G2 Γ)) le_rfl
  exact historyCanonicalSupply_monoEps_C11G2 hcan₁ hfine.1 hfineLt

theorem hcan1_of_scrsPlus_fine_C11G2 {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}
    {P : OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    {T : BlockTower_C11W pB Γf P g Cdist cMax Dstar εReserve}
    (hS : SameConstructionRetentionSupplyPlus_C11GT6 T) (hfine : FineOf_C11G2.{u} Γf Γ)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hF : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) :
    HistoryCanonicalSupply_C11S F q.neckRadius (p6FineEta_C11GT6 Γ.epsilon)
      (p6BadC_C11G2.{u} Γ) (p6BadC_C11G2.{u} Γ) :=
  (outerSupply_twoLevel_C11G2 hS hfine F q hF hq (le_refl (C1ceil_C11SC.{u} Γ))
    (le_refl (C2ceil_C11SC.{u} Γ)) (le_refl Γ.Ctime)).2.2.1

def HSpineTwoLevel_C11G2 (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ, (∀ Γ Γf, 0 < εsp Γ Γf) ∧
    ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
    ∀ (S : PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g)
      (q : CutoffParameters),
    F.tower = S.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A S).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A S).neckRadius t) →
    pB.modelAccuracy ≤ εsp Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder →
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
      LargerBallCanonicalLateSupply_C11E F Γ.epsilon (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ)
        (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ) →
      LargerBallScalarAt_C11S F q.delta (diagonalAccuracy_C11S q.delta) A

def HP6bTwoLevel_C11G2 (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ, (∀ Γ Γf, 0 < εP6 Γ Γf) ∧
    ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf_C11G2.{u} Γf Γ →
    Γ.epsilon ≤ εStrong_C12X.{u} → Γ.epsilon ≤ epsW_CXOU2.{u} →
    ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
      (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve),
    (∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j (T.block j) (T.lookahead j)
      (T.request j)) →
    SameConstructionRetentionSupplyPlus_C11GT6 T →
    ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
    (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t) →
    pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder →
    CanonicalLateCore_P6X F Γ.epsilon (C1P6_C11GT6.{u} p6X1std_C11GT6.{u} Γ)
      (C2P6_C11GT6.{u} p6X2std_C11GT6.{u} Γ)

def GapTop7Statement_C11G2 (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  HSpineTwoLevel_C11G2.{u} P g → HP6bTwoLevel_C11G2.{u} P g → A12EnhancedFullConclusion_C11F P g

def HpbaseTwoLevel_C11G2 (εW : ℝ) (P : OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ (Cdist : ℝ≥0) (Γ Γf : ClosedBirthConstants), FineOf_C11G2.{u} Γf Γ ∧
    Γ.epsilon ≤ εStrong_C12X.{u} ∧ Γ.epsilon ≤ εW ∧
    Γf.epsilon ≤ εStrong_C12X.{u} ∧ Γf.epsilon ≤ εW ∧
    ∀ εReserve : ℝ, 0 < εReserve →
    ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γf P g 1),
      prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
      prepared.HasReserveQuality (capWindowRadius_C11E + 1) εReserve ∧
      collarAdmitsAllOrders_C11E.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
      ∀ j : ℕ, BlockStep_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εReserve j

def epsCoarse_C11G2 (εW : ℝ) : ℝ :=
  min (1 / 200) (min coneAccuracy (min εStrong_C12X.{u} εW))

theorem epsCoarse_pos_C11G2 {εW : ℝ} (hεW : 0 < εW) : 0 < epsCoarse_C11G2.{u} εW :=
  lt_min (by norm_num) (lt_min coneAccuracy_pos (lt_min εStrong_C12X_pos hεW))

theorem hpbaseTwoLevel_of_accuracy_C11G2 (P : OrientedThreeStage.{u}) (g : P.Metric)
    (hacc : ∀ εcap : ℝ, 0 < εcap →
      ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), Γ.epsilon ≤ εStrong_C12X.{u} ∧
        Γ.epsilon ≤ εcap ∧
        ∀ εReserve : ℝ, 0 < εReserve →
        ∃ (pB : CutoffParameters) (prepared : ClosedBirthPreparedClass pB Γ P g 1),
          prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
          prepared.HasReserveQuality (capWindowRadius_C11E + 1) εReserve ∧
          collarAdmitsAllOrders_C11E.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
          ∀ j : ℕ, BlockStep_C11W pB Γ P g Cdist 1 (capWindowRadius_C11E + 1) εReserve j)
    (εW : ℝ) (hεW : 0 < εW) : HpbaseTwoLevel_C11G2.{u} εW P g := by
  have hc0 : 0 < epsCoarse_C11G2.{u} εW := epsCoarse_pos_C11G2 hεW
  have hc1 : epsCoarse_C11G2.{u} εW < 1 / 100 :=
    (min_le_left _ _).trans_lt (by norm_num)
  have hccone : epsCoarse_C11G2.{u} εW ≤ coneAccuracy :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hcs : epsCoarse_C11G2.{u} εW ≤ εStrong_C12X.{u} :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcW : epsCoarse_C11G2.{u} εW ≤ εW :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcap : 0 < min εW (p6FineEta_C11GT6 (epsCoarse_C11G2.{u} εW)) :=
    lt_min hεW (p6FineEta_pos_C11GT6 hc0)
  obtain ⟨Cdist, Γf, hfs, hfcap, hmake⟩ := hacc _ hcap
  refine ⟨Cdist, coarsenTo_C11G2.{u} Γf (epsCoarse_C11G2.{u} εW) hc0 hc1 hccone, Γf,
    fineOf_coarsenTo_C11G2 Γf _ hc0 hc1 hccone (hfcap.trans (min_le_right _ _)), hcs, hcW, hfs,
    hfcap.trans (min_le_left _ _), hmake⟩

theorem hpbaseTwoLevel_C11G2 (P : OrientedThreeStage.{u}) (g : P.Metric) :
    HpbaseTwoLevel_C11G2.{u} epsW_CXOU2.{u} P g :=
  hpbaseTwoLevel_of_accuracy_C11G2 P g (hpbase_accuracy_CXOU2 P g) epsW_CXOU2.{u}
    epsW_CXOU2_pos.{u}

theorem a12EnhancedFull_of_chain_cone_C11G2 {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply_C11E.{u} pBase)
    (hprof : ModelConstraintsSupply_C11E pBase εProf_C11E.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.Surgery.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords_C11S F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε ≤ coneAccuracy ∧
        (q.fixed = pBase.fixed ∧ q.modelRadius = pBase.modelRadius ∧
          q.modelOrder = pBase.modelOrder ∧ q.modelAccuracy = pBase.modelAccuracy) ∧
        CanonicalConstantsSupply_C11S ε C1 C2 ∧ (∀ t : ℝ, 0 < κ t) ∧ Antitone κ ∧
        AntitoneOn q.delta (Ici 0) ∧ AntitoneOn q.neckRadius (Ici 0) ∧
        HistoryCanonicalSupply_C11S F q.neckRadius ε C1 C2 ∧
        (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) (n : ℝ) →
          (F.tower.history n).NoncollapsedBefore (κ t) ε t) ∧
        Tendsto q.delta atTop (𝓝 0) ∧ RecentCutoffSupply_C11S records ∧
        LargerBallScalarLargeSupply_C11S F q.delta (diagonalAccuracy_C11S q.delta) ∧
        LinkedWindowsSupply_C11E records ∧ TimeDerivativeSupply_C11E F q.neckRadius C.Ctime ∧
        LateLinkedRecordsSupply_C11E F q ∧ LargerBallCanonicalLateSupply_C11E F ε C1 C2 ∧
        StrongCanonicalSupplyV2_C11E F q.neckRadius ε C1 C2 ∧
        CompatibleCapsSupply_C11E F q records ∧ FrontierCollarSupplyFull_C11F F q) :
    A12EnhancedFullConclusion_C11F P g := by
  obtain ⟨_, F, q, κ, records, ε, C1, C2, -, hcone, ⟨hfixed, hrad, hord, hacc⟩, hconst, hκ,
    hκanti, hδanti, hρanti, hcan, hnc, hδlim, hrecent, hS8, hP1, hP2, hP5, hP6, hStrong, hCompat,
    hRFC⟩ := hext
  have hδ := supply1_of_astra_C11A q hδanti hδlim
  refine ⟨q.delta, F, hδ.1, hδ.2, ⟨EnhancedSurgeryProfile_C11E.toFull_C12X
    (enhancedProfileOfSupplies_C11E F q records _ C1 C2 κ (diagonalAccuracy_C11S q.delta) C.Ctime
      hρanti hconst (supply5_of_astra_C11A F q _ C1 C2 hcan)
      (supply6_of_astra_C11A F κ _ hκ hκanti hnc) (supply7_of_astra_C11A q hδanti) hS8 hrecent
      ⟨hP1, hP2, collarWindowSupply_of_static_C11P2 hfixed hrad hP3,
        coneEpsilonSupply_of_le_coneAccuracy_C11E hcone, hP5, hP6, hStrong, hCompat,
        modelConstraintsSupply_of_static_C11P2 hacc hord hrad hprof,
        frontierCollarSupply_of_full_C11F hRFC⟩) hRFC⟩⟩

end DifferentialGeometry.RicciFlow.LongTime
