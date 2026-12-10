module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalSupplyCoarsening
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CanonicalLateTimeCoreDefinition
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TwoLevelOuterGates

@[expose] public section


set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry MeasureTheory
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ContDiff Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem enhanced_surgery_full_existence_of_two_level_gaps_general (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (X1 X2 : ClosedBirthConstants → ℝ) (Ct : ClosedBirthConstants → ℝ≥0)
    (hspine : ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ,
      (∀ Γ Γf, 0 < εsp Γ Γf) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ → ∀
      (S : History.PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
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
        CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
          (secondClosedTermCeiling.{u} X2 Γ) (Ct Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ,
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
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
        (secondClosedTermCeiling.{u} X2 Γ) (Ct Γ)) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨Cdist, Γ, Γf, hfine, hΓs, hΓW, -, -, hmake⟩ := hpbaseTwoLevel.{u} P g
  obtain ⟨εκ, hεκ, hKp⟩ := exists_localKappaWideScaledSupply P g
  obtain ⟨εsp, hεsp, hspinep⟩ := hspine
  obtain ⟨εP6, hεP6, hP6p⟩ := hP6b
  obtain ⟨εfull, hεfull, hfullp⟩ := hfull_ceiling P g
  have hε₀ := epsilon0_pos.{u} Γf.epsilon (max Γf.C1s Γf.Cbirth)
    (max Γf.C2s (max Γf.Cbirth (Γf.Cgrad : ℝ))) P
  have hεT : 0 < minAccuracyThreshold (fun _ => εκ Γf) (fun _ => εsp Γ Γf) (fun _ => εP6 Γ Γf)
      (fun _ => εfull Γf) Γ :=
    minAccuracyThreshold_pos (fun _ => hεκ Γf) (fun _ => hεsp Γ Γf) (fun _ => hεP6 Γ Γf)
      (fun _ => hεfull Γf) Γ
  have hεR : 0 < min εProf.{u} (min (minAccuracyThreshold (fun _ => εκ Γf)
      (fun _ => εsp Γ Γf) (fun _ => εP6 Γ Γf) (fun _ => εfull Γf) Γ)
      (epsilon0.{u} Γf.epsilon (max Γf.C1s Γf.Cbirth)
        (max Γf.C2s (max Γf.Cbirth (Γf.Cgrad : ℝ))) P)) :=
    lt_min εProf_pos (lt_min hεT hε₀)
  obtain ⟨pB, prepared, hbase, hdist, hres, hcollar, hstep⟩ := hmake _ hεR
  obtain ⟨hacc, hradB, hordB⟩ := pBase_bounds_of_reserve hbase hres
  have haccProf : pB.modelAccuracy ≤ εProf.{u} := hacc.trans (min_le_left _ _)
  have haccT : pB.modelAccuracy ≤ minAccuracyThreshold (fun _ => εκ Γf) (fun _ => εsp Γ Γf)
      (fun _ => εP6 Γ Γf) (fun _ => εfull Γf) Γ :=
    hacc.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨haccκ, haccsp, haccP6, haccfull⟩ := minAccuracyThreshold_le _ _ _ _ Γ haccT
  have hacc₀ : pB.modelAccuracy ≤ epsilon0.{u} Γf.epsilon (max Γf.C1s Γf.Cbirth)
      (max Γf.C2s (max Γf.Cbirth (Γf.Cgrad : ℝ))) P :=
    hacc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP3 : CollarWindowSupply.{u} pB := ⟨hcollar, hradB⟩
  have hprof : ModelConstraintsSupply pB εProf.{u} := by
    refine ⟨haccProf, hordB, ?_⟩
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius at hradB
    linarith
  obtain ⟨X₀, hX₀, hhist, hrad₀⟩ := exists_inv_base Cdist 1 (capWindowRadius + 1) _
    one_pos prepared hbase hdist hres
  have hΛ : 0 < pB.recenterConstant := lt_of_lt_of_le (by norm_num) pB.recenterConstant_ge_four
  obtain ⟨T, hQ⟩ := exists_budget_tower hΛ Γf.Ctime (1 / 8646) (by norm_num) hstep X₀ hX₀
    hhist hrad₀
  obtain ⟨a₀, hctrl⟩ := exists_initialControl P g
  have hS : ∀ n, (T.toChain.state n).DistanceData Cdist := fun n => (T.inv n).distance
  obtain ⟨W⟩ : Nonempty (∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (T.toChain.state m)
      (T.toChain.state (m + 1)) (T.toChain.accuracy m) (1 / ((m : ℝ) + 2))
      (T.request m).epsCut (T.request m).Dcut (T.request m).mcut) :=
    ⟨fun m => Classical.choice (T.extension m).retention⟩
  have hshift : ∀ m, (T.toChain.state (m + 1)).shift =
      (T.toChain.state m).history.time (Fin.last (T.toChain.state m).history.eventCount) :=
    fun m => (T.extension m).shift_eq
  have hoffset : ∀ m, (T.toChain.state (m + 1)).offset = (T.toChain.state m).history.eventCount :=
    fun m => (T.extension m).offset_eq
  obtain ⟨F, q, κ, records, hOld, hRaw⟩ := T.toChain.exists_surgery_with_retained_raw_caps hS
    (fun m => (T.request m).epsCut) (fun m => (T.request m).Dcut) (fun m => (T.request m).mcut)
    W hshift hoffset (fun n => T.toChain_accuracy_le_quarter n) a₀ hctrl
  obtain ⟨⟨hTower, -, ⟨hfixed, hradq, hordq, haccq, hrc⟩, hκ, hκanti, hδanti, hρanti, hpref,
    hrecHEq, hcan, hwin, hnc, -, hδlim, hrecent⟩, hdiag, -, -, hmi, -⟩ := hOld
  have hconst := canonicalConstantsSupply_mono
    (canonicalConstantsSupply_of_closedBirthConstants Γ) (oldC1_le.{u} X1 Γ)
    (oldC2_le.{u} X2 Γ)
  have hdelta : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t :=
    fun t ht => (hdiag t ht).1
  have hlinkS : LinkedWindowsSupply records :=
    (hlinkfine_of_chain T.toChain).linked_windows_supply F q records hTower
      ⟨hfixed, hradq, hordq, haccq, hrc⟩ (fun n i j hij => hrecHEq n i j hij)
  have hguard : ∀ (m : ℕ) (i : Fin (T.toChain.state (m + 1)).native.eventCount) (A : ℝ), 0 < A →
      q.delta ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) <
        diagonalAccuracy q.delta A
          ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) →
      A < 12 * (3 : ℝ) ^ m := by
    intro m i A hA hlt
    obtain ⟨-, -, -, -, hAg, -⟩ := hmi m i
    exact lt_of_accuracyGuard T.toChain q (fun t ht => (hdiag t ht).1) hA hAg hlt
  have hwide : LocalKappaWideScaledSupply F q.delta (diagonalAccuracy q.delta)
      q.neckRadius :=
    hKp Cdist _ T (fun j => (hQ j).1) F q hTower hdiag hguard haccκ hradB hordB
  have hwideF : LocalKappaWideFwdSupply F q.delta (diagonalAccuracy q.delta)
      q.neckRadius :=
    localKappaWideFwd_of_certifiedTower T (fun j => (hQ j).1) F q hTower hdiag
  have hTD := timeDerivativeSupply_of_astra T.toChain _ _ _ W hshift hoffset F hTower q
    hρanti (diagonal_neckRadius_of_prefix T.toChain q (fun n t ht => (hpref n t ht).2.1))
  have hcof : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder := by
    intro D ζ m hζ
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
      (tower_fine_request_eventually T (fun j => (hQ j).2.1) hζ D m)
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hk₀ k hk (W k)
    exact ⟨h2, h1, h3⟩
  have hlate := lateLinkedRecordsSupply_of_outer T.toChain W F q records hfixed hrc hmi hRaw
    hcof ((hlinkfine_of_chain T.toChain).eventually_linked_canonical_window W)
  have hnom := lateLinkedRecordsSupplyNom_of_outer T.toChain W F q records hfixed hrc hmi
    hRaw hcof ((hlinkfine_of_chain T.toChain).eventually_linked_canonical_window W)
  have hSCRS : SameConstructionRetentionSupplyPlus T :=
    ⟨F, q, κ, records, ⟨hTower, hdiag, hfixed, hradq, hordq, haccq, hrc⟩, ⟨hκ, hκanti, hnc⟩,
      hwide, ⟨hδanti, hρanti, hδlim⟩, ⟨hwin, hrecent, hlinkS, hlate⟩, hcan, hTD, hwideF,
      fun n => eventSlabsDerivative_qcanSup T.toChain _ _ _ W hshift hoffset F hTower n,
      hnom⟩
  have hP6T : CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
      (secondClosedTermCeiling.{u} X2 Γ) (Ct Γ) :=
    hP6p hfine hΓs hΓW Cdist _ T (fun j => (hQ j).1) hSCRS F q hTower hdiag haccP6 hradB hordB
  have hP6 : LargerBallCanonicalLateSupply F Γ.epsilon (firstClosedTermCeiling.{u} X1 Γ)
      (secondClosedTermCeiling.{u} X2 Γ) :=
    largerBallCanonicalLateSupply_of_core (canonicalLateCore_of_timeCore hP6T)
  have hΓ11 : Γ.epsilon < 1 / 11 := by
    have := Γ.epsilon_small
    linarith
  have hC1 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgeryFirstCeiling.{u} Γf ≤ firstClosedTermCeiling.{u} X1 Γ :=
    hfine.2.1.trans (first_ceiling_le_first_closed_term_ceiling.{u} X1 Γ)
  have hC2 : DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.surgerySecondCeiling.{u} Γf ≤ secondClosedTermCeiling.{u} X2 Γ :=
    hfine.2.2.1.trans (second_ceiling_le_second_closed_term_ceiling.{u} X2 Γ)
  have hcanP6 := historyCanonicalSupply_mono_all hcan hfine.epsilon_le hΓ11
    ((DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.oldC1_le.{u} Γf).trans hC1) ((DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongCeilingStar.oldC2_le.{u} Γf).trans hC2)
  have hS8 : LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) :=
    s8_of_smallVolFwd.{u} Γf.epsilon (max Γf.C1s Γf.Cbirth)
      (max Γf.C2s (max Γf.Cbirth (Γf.Cgrad : ℝ))) P hP3 hprof hfixed hradq hordq haccq hacc₀
      records hlinkS hδanti hρanti hcan hwide hwideF
      (fun A hA hw => hspinep hfine T.toChain F q hTower hdiag haccsp hradB hordB A hA hw hP6T)
  have hStrong := strongCanonicalSupply_monoEps_and_constants (strongCanonicalSupply_of_pointwise_full
    (hfullp T.toChain F q hTower hdiag haccfull hradB hordB)) hfine.epsilon_le hΓ11 hC1 hC2
  obtain ⟨hκ', hκ'anti, hnc'⟩ := noncollapsed_coarsen_a3 hfine hκ hκanti hnc
  have hacc17 : ∀ n, T.toChain.accuracy n ≤ 1 / 8646 :=
    fun n => ((T.extension n).accuracy_le_cap).trans (hQ n).2.2
  have hS17 := compatibleCapsSupply_of_eventDelta records
    (eventDelta_of_accuracy T.toChain (1 / 8646) hacc17 F q hdelta)
  exact enhanced_surgery_full_existence_of_chain_and_cone hP3 hprof ⟨T.toChain, F, q,
    fun t => κ t * (Γf.epsilon / Γ.epsilon) ^ 3, records, Γ.epsilon,
    firstClosedTermCeiling.{u} X1 Γ, secondClosedTermCeiling.{u} X2 Γ, hTower, Γ.epsilon_cone,
    ⟨hfixed, hradq, hordq, haccq⟩, hconst, hκ', hκ'anti, hδanti, hρanti, hcanP6, hnc', hδlim,
    hrecent, hS8, hlinkS, hTD, hlate, hP6, hStrong, hS17, frontierCollarSupplyFull F q⟩

theorem enhanced_surgery_full_existence_of_two_level_gaps (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hspine : ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ,
      (∀ Γ Γf, 0 < εsp Γ Γf) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ → ∀
      (S : History.PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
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
        CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
          (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ClosedBirthConstants → ℝ,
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
      pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
        (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ)) :
    enhancedSurgeryFullExistence P g :=
  enhanced_surgery_full_existence_of_two_level_gaps_general P g firstStandardAdditionalCeiling.{u} secondStandardAdditionalCeiling.{u}
    p6Ctime.{u} hspine hP6b

def HSpineTwoLevelTime (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
  ∃ εsp : ClosedBirthConstants → ClosedBirthConstants → ℝ,
    (∀ Γ Γf, 0 < εsp Γ Γf) ∧
    ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ → ∀
    (S : History.PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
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
      CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
        (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ) →
      LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A

def CanonicalLateCoreTwoLevelTime (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) : Prop :=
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
    pB.modelAccuracy ≤ εP6 Γ Γf → capWindowRadius + 1 ≤ pB.modelRadius →
    2 ≤ pB.modelOrder →
    CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
      (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ)

theorem enhanced_surgery_full_existence_of_two_level_gap_contracts (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hs : HSpineTwoLevelTime.{u} P g) (hp : CanonicalLateCoreTwoLevelTime.{u} P g) :
    enhancedSurgeryFullExistence P g :=
  enhanced_surgery_full_existence_of_two_level_gaps P g hs hp

theorem hspineTime_of_hspineTwoLevel (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (h : HSpineTwoLevel.{u} P g) : HSpineTwoLevelTime.{u} P g := by
  obtain ⟨εsp, hεsp, hs⟩ := h
  exact ⟨εsp, hεsp, fun hfine S F q hF hq hacc hrad hord A hA hw hT =>
    hs hfine S F q hF hq hacc hrad hord A hA hw
      (largerBallCanonicalLateSupply_of_core (canonicalLateCore_of_timeCore hT))⟩

theorem canonicalLateCoreTwoLevel_of_time (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (h : CanonicalLateCoreTwoLevelTime.{u} P g) : hasTwoLevelCanonicalLateCore.{u} P g := by
  obtain ⟨εP6, hεP6, hp⟩ := h
  exact ⟨εP6, hεP6, fun hfine hs hW Cdist εReserve T hB hS F q hF hq hacc hrad hord =>
    canonicalLateCore_of_timeCore
      (hp hfine hs hW Cdist εReserve T hB hS F q hF hq hacc hrad hord)⟩

theorem enhanced_surgery_full_existence_of_two_level_gaps_five (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hspine : ∃ εsp : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εsp Γ) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ → ∀
      (S : History.PreparedSpatialChain pB Γf P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ → capWindowRadius + 1 ≤ pB.modelRadius →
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
        CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
          (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εP6 Γ) ∧
      ∀ {pB : CutoffParameters} {Γ Γf : ClosedBirthConstants}, FineOf.{u} Γf Γ →
      Γ.epsilon ≤ εStrong.{u} → Γ.epsilon ≤ epsW.{u} → ∀ (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γf P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γf.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      SameConstructionRetentionSupplyPlus T →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      CanonicalLateTimeCore F Γ.epsilon (firstClosedTermCeiling.{u} firstStandardAdditionalCeiling.{u} Γ)
        (secondClosedTermCeiling.{u} secondStandardAdditionalCeiling.{u} Γ) (p6Ctime.{u} Γ)) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨εsp, hεsp, hs⟩ := hspine
  obtain ⟨εP6, hεP6, hp⟩ := hP6b
  exact enhanced_surgery_full_existence_of_two_level_gaps P g ⟨fun Γ _ => εsp Γ, fun Γ _ => hεsp Γ, hs⟩
    ⟨fun Γ _ => εP6 Γ, fun Γ _ => hεP6 Γ, hp⟩

end DifferentialGeometry.RicciFlow.LongTime
