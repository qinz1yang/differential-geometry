import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResD0CHN
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResDTV11
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6HgwResDrvW
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6ParamCompatTwoP6SS
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.P6SelectorCompatW9S

set_option autoImplicit false

noncomputable section
universe u
open Set Filter Function
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Geometry.Collapse
open scoped Manifold NNReal Topology ContDiff ENNReal
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
open Perelman.CanonicalNeighborhood.FiniteHorn
open DifferentialGeometry.RicciFlow.Surgery (ClosedBirthConstants)
open DifferentialGeometry.RicciFlow.LongTime (p6CoarseC_C11GT6 p6FineEta_C11GT6 p6FineEta_pos_C11GT6 epsW_CXOU2)
open DifferentialGeometry.RicciFlow.LongTime (BlockTower_C11W capWindowRadius_C11E FineOf_C11G2 BudgetCertificate_C11GT2
  SameConstructionRetentionSupplyPlus_C11GT6 chainDiagonal_C11A C1P6_C11GT6 C2P6_C11GT6
  p6X1HN_CHN p6X2HN_CHN p6CtimeHN_CHN p6BadCHN_CHN htransMBadHN_CHN)
namespace ObservedHistory
open DifferentialGeometry.RicciFlow.Surgery (PreparedSpatialChain)

def tupCb_VAC : ℝ≥0 → ℕ → ℝ := fun _ n => 1 / ((n : ℝ) + 1) ^ (2 : ℕ)

def tupDelta_VAC : ℝ≥0 → ℕ → ℝ := fun _ n => 1 / ((n : ℝ) + 1)

def tupRn_VAC : ℝ≥0 → ℕ → ℝ := fun _ n => (n : ℝ) + 1

def tupM0_VAC : ℝ≥0 → ℕ → ℕ := fun _ n => n + 2

theorem tuple_premises_VAC :
    (∀ (C : ℝ≥0) (n : ℕ), 0 < tupCb_VAC C n ∧ tupCb_VAC C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) ∧
    (∀ (C : ℝ≥0) (n : ℕ), 0 < tupDelta_VAC C n ∧ tupDelta_VAC C n ≤ 1 / ((n : ℝ) + 1)) ∧
    (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ tupRn_VAC C n) ∧
    (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ tupM0_VAC C n) :=
  ⟨fun _ n => ⟨by
      unfold tupCb_VAC
      exact one_div_pos.mpr (pow_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one) 2),
    le_rfl⟩,
    fun _ n => ⟨by
      unfold tupDelta_VAC
      exact one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one),
    le_rfl⟩, fun _ _ => le_rfl, fun _ _ => le_rfl⟩

def stepRho_VAC : ℝ → ℝ := fun t => if t < 1 then 1 else 1 / 4

def halfDelta_VAC : ℝ → ℝ := fun _ => 1 / 2

theorem halfDelta_pos_VAC : ∀ t, 0 < halfDelta_VAC t := fun _ => by
  unfold halfDelta_VAC; norm_num

theorem halfDelta_lt_one_VAC : ∀ t, halfDelta_VAC t < 1 := fun _ => by
  unfold halfDelta_VAC; norm_num

theorem stepRho_pos_VAC : ∀ t, 0 < stepRho_VAC t := fun t => by
  unfold stepRho_VAC; split_ifs <;> norm_num

theorem not_paramCompat_step_VAC (p₀ : CutoffParameters) :
    ¬ SurgeryParamCompat_P6PC (withRadii_P6PC p₀ halfDelta_VAC stepRho_VAC halfDelta_pos_VAC
      halfDelta_lt_one_VAC stepRho_pos_VAC) 2 := by
  rintro ⟨-, h⟩
  have h0 := h (9 / 10) 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num [withRadii_P6PC, halfDelta_VAC, stepRho_VAC] at h0

theorem paramCompat_const_VAC (p₀ : CutoffParameters) :
    SurgeryParamCompat_P6PC (withRadii_P6PC p₀ halfDelta_VAC (fun _ => 1) halfDelta_pos_VAC
      halfDelta_lt_one_VAC (fun _ => one_pos)) 2 :=
  paramCompat_of_const_P6PC _ 2 (fun _ _ => rfl)

theorem hpc_of_hcap_VAC {P : OrientedThreeStage.{u}} {g : P.Metric} {pB : CutoffParameters}
    {Γf : ClosedBirthConstants} {Cdist : ℝ≥0} {εR : ℝ}
    {T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εR} {q : CutoffParameters}
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t)
    (hcap : ∀ j, (T.request j).accuracyCap * (T.block j).radius ≤ (T.lookahead j).rNext) :
    SurgeryParamCompat_P6PC q 2 :=
  paramCompat_q_of_requestCap_P6SS hq hcap

theorem not_E4_of_not_pc_VAC {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    {a₀ : ℝ} (hbad : ¬ SurgeryParamCompat_P6PC q 2) :
    ¬ HgwResE4_V11 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  fun h => hbad h.1

theorem not_E5_of_not_pc_VAC {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    {a₀ : ℝ} (hbad : ¬ SurgeryParamCompat_P6PC q 2) :
    ¬ HgwResE5_DW F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  fun h => hbad h.1

theorem not_E6_of_not_pc_VAC {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    {a₀ : ℝ} (hbad : ¬ SurgeryParamCompat_P6PC q 2) :
    ¬ HgwResE6_V11 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  fun h => hbad h.1

theorem not_J8H_of_not_pc_VAC {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    {a₀ : ℝ} (hbad : ¬ SurgeryParamCompat_P6PC q 2) :
    ¬ HgwResJ8H_V11 F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  fun h => hbad h.1

theorem not_J8HCHN_of_not_pc_VAC {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} {ε C1 C2 : ℝ}
    {Ctime Ctime₀ : ℝ≥0} {T₀ Qt : ℕ → ℝ} {Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ} {m₀ : ℝ≥0 → ℕ → ℕ}
    {a₀ : ℝ} (hbad : ¬ SurgeryParamCompat_P6PC q 2) :
    ¬ HgwResJ8H_V11_CHN F q ε C1 C2 Ctime Ctime₀ T₀ Qt Cb Rn ζ δ₀ m₀ a₀ :=
  fun h => hbad h.1

private instance instIsManifoldStageZeroCarrier_VAC
    {P : OrientedThreeStage.{u}} {g : P.Metric} (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (n : ℕ) :
    IsManifold ThreeModel 1 ((F.tower.history n).stage 0).Carrier :=
  by infer_instance

theorem v11_hresJ_refuted_of_badTower_VAC (P : OrientedThreeStage.{u}) (g : P.Metric)
    (_hresJ :
      ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
      (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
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
      pB.modelAccuracy ≤ εSel_W9S.{u} Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = C1P6_C11GT6.{u} p6X1HN_CHN.{u} Γ →
      C2 = C2P6_C11GT6.{u} p6X2HN_CHN.{u} Γ →
      Ctime = p6CtimeHN_CHN.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      HgwResE6_V11 F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀)
    {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants} (hfine : FineOf_C11G2.{u} Γf Γ)
    (he1 : Γ.epsilon ≤ εStrong_C12X.{u}) (he2 : Γ.epsilon ≤ epsW_CXOU2.{u})
    (Cdist : ℝ≥0) (εR : ℝ)
    (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εR)
    (hbud : ∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j
      (T.block j) (T.lookahead j) (T.request j))
    (hS : SameConstructionRetentionSupplyPlus_C11GT6 T)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hFT : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ εSel_W9S.{u} Γ Γf)
    (hrad : capWindowRadius_C11E + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hbad : ¬ SurgeryParamCompat_P6PC (chainDiagonal_C11A T.toChain) 2) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := tuple_premises_VAC
  obtain ⟨Θ, hΘ⟩ := _hresJ tupCb_VAC tupRn_VAC tupDelta_VAC tupDelta_VAC tupM0_VAC h1 h2 h2 h3 h4
    hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord ha₀ hHI
  have hpc := (hΘ (T₀ := Θ) rfl rfl rfl rfl rfl (fun _ => le_rfl)).1
  exact hbad (paramCompat_of_eqOn_P6SS hpc fun t ht => ⟨(hq t ht).1.symm, (hq t ht).2.symm⟩)

theorem v11_hresJ8_refuted_of_badTower_VAC (P : OrientedThreeStage.{u}) (g : P.Metric)
    (_hresJ8 :
      ∀ (Cb Rn ζ δ₀ : ℝ≥0 → ℕ → ℝ) (m₀ : ℝ≥0 → ℕ → ℕ),
      (∀ (C : ℝ≥0) (n : ℕ), 0 < Cb C n ∧ Cb C n ≤ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < ζ C n ∧ ζ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), 0 < δ₀ C n ∧ δ₀ C n ≤ 1 / ((n : ℝ) + 1)) →
      (∀ (C : ℝ≥0) (n : ℕ), (n : ℝ) + 1 ≤ Rn C n) → (∀ (C : ℝ≥0) (n : ℕ), n + 2 ≤ m₀ C n) →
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
      pB.modelAccuracy ≤ εSel_W9S.{u} Γ Γf → capWindowRadius_C11E + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∀ {a₀ : ℝ}, 0 < a₀ →
      (∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
        -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x) →
      ∃ Θ : ℕ → ℝ,
      ∀ {ε C1 C2 : ℝ} {Ctime Ctime₀ : ℝ≥0} {T₀ : ℕ → ℝ}, ε = Γ.epsilon →
      C1 = C1P6_C11GT6.{u} p6X1HN_CHN.{u} Γ →
      C2 = C2P6_C11GT6.{u} p6X2HN_CHN.{u} Γ →
      Ctime = p6CtimeHN_CHN.{u} Γ → Ctime₀ = Γf.Ctime → (∀ n, Θ n ≤ T₀ n) →
      HgwResJ8H_V11_CHN F q ε C1 C2 Ctime Ctime₀ T₀ (fun _ => (0 : ℝ)) Cb Rn ζ δ₀ m₀ a₀)
    {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants} (hfine : FineOf_C11G2.{u} Γf Γ)
    (he1 : Γ.epsilon ≤ εStrong_C12X.{u}) (he2 : Γ.epsilon ≤ epsW_CXOU2.{u})
    (Cdist : ℝ≥0) (εR : ℝ)
    (T : BlockTower_C11W pB Γf P g Cdist 1 (capWindowRadius_C11E + 1) εR)
    (hbud : ∀ j, BudgetCertificate_C11GT2 pB.recenterConstant Γf.Ctime j
      (T.block j) (T.lookahead j) (T.request j))
    (hS : SameConstructionRetentionSupplyPlus_C11GT6 T)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (hFT : F.tower = T.toChain.tower)
    (hq : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal_C11A T.toChain).delta t ∧
      q.neckRadius t = (chainDiagonal_C11A T.toChain).neckRadius t)
    (hacc : pB.modelAccuracy ≤ εSel_W9S.{u} Γ Γf)
    (hrad : capWindowRadius_C11E + 1 ≤ pB.modelRadius)
    (hord : 2 ≤ pB.modelOrder) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hHI : ∀ n x, InFixedHamiltonIveyRegion ((F.tower.history n).initialMetric 0) a₀ x ∧
      -3 / a₀ ≤ metricScalarAt ((F.tower.history n).initialMetric 0) x)
    (hbad : ¬ SurgeryParamCompat_P6PC (chainDiagonal_C11A T.toChain) 2) : False := by
  obtain ⟨h1, h2, h3, h4⟩ := tuple_premises_VAC
  obtain ⟨Θ, hΘ⟩ := _hresJ8 tupCb_VAC tupRn_VAC tupDelta_VAC tupDelta_VAC tupM0_VAC h1 h2 h2 h3 h4
    hfine he1 he2 Cdist εR T hbud hS F q hFT hq hacc hrad hord ha₀ hHI
  have hpc := (hΘ (T₀ := Θ) rfl rfl rfl rfl rfl (fun _ => le_rfl)).1
  exact hbad (paramCompat_of_eqOn_P6SS hpc fun t ht => ⟨(hq t ht).1.symm, (hq t ht).2.symm⟩)

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
