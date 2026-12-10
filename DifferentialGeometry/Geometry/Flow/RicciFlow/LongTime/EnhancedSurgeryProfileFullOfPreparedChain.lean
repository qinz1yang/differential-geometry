module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopAdapter
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopBudget
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTop
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopLinked
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopPBase
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedCanonicalWindows

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_enhancedSurgeryProfileFull_of_prepared_chain (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hpbase : ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), ∀ εReserve : ℝ, 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γ P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j)
    (hK : ∃ εκ : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εκ Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      (∀ (m : ℕ) (i : Fin (T.toChain.state (m + 1)).native.eventCount) (A : ℝ), 0 < A →
        q.delta ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) <
          diagonalAccuracy q.delta A
            ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) →
        A < 12 * (3 : ℝ) ^ m) →
      pB.modelAccuracy ≤ εκ Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius)
    (hspine : ∃ εsp : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εsp Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A → (∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'') →
        LargerBallCanonicalLateSupply F Γ.epsilon (max Γ.C1s Γ.Cbirth)
          (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εP6 Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      CanonicalLateCore F Γ.epsilon (max Γ.C1s Γ.Cbirth)
        (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))))
    (hlinkfine : ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g), LinkedAndFine S)
    (hfull : ∃ εfull : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εfull Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εfull Γ → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
        ∀ x : s.stage.Carrier, (q.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Γ.epsilon (max Γ.C1s Γ.Cbirth)
            (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) x,
          W.capTubeHasNeckChart Γ.epsilon ∧
          ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
            ∃ (s' : ℝ)
              (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
              (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
                G.flow.metric τ = s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
              s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G Γ.epsilon x
                s.time) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨Cdist, Γ, hmake⟩ := hpbase
  obtain ⟨εκ, hεκ, hKp⟩ := hK
  obtain ⟨εsp, hεsp, hspinep⟩ := hspine
  obtain ⟨εP6, hεP6, hP6p⟩ := hP6b
  obtain ⟨εfull, hεfull, hfullp⟩ := hfull
  obtain ⟨ε₀, hε₀, hS8wire⟩ := s8_of_smallVol.{u} Γ.epsilon (max Γ.C1s Γ.Cbirth)
    (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) P
  have hεR : 0 < min εProf.{u} (min (minAccuracyThreshold εκ εsp εP6 εfull Γ) ε₀) :=
    lt_min εProf_pos (lt_min (minAccuracyThreshold_pos hεκ hεsp hεP6 hεfull Γ) hε₀)
  obtain ⟨pB, prepared, hbase, hdist, hres, hcollar, hstep⟩ := hmake _ hεR
  obtain ⟨hacc, hradB, hordB⟩ := pBase_bounds_of_reserve hbase hres
  have haccProf : pB.modelAccuracy ≤ εProf.{u} := hacc.trans (min_le_left _ _)
  have haccT : pB.modelAccuracy ≤ minAccuracyThreshold εκ εsp εP6 εfull Γ :=
    hacc.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨haccκ, haccsp, haccP6, haccfull⟩ := minAccuracyThreshold_le εκ εsp εP6 εfull Γ haccT
  have hacc₀ : pB.modelAccuracy ≤ ε₀ := hacc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP3 : CollarWindowSupply.{u} pB := ⟨hcollar, hradB⟩
  have hprof : ModelConstraintsSupply pB εProf.{u} := by
    refine ⟨haccProf, hordB, ?_⟩
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius at hradB
    linarith
  obtain ⟨X₀, hX₀, hhist, hrad₀⟩ := exists_inv_base Cdist 1 (capWindowRadius + 1) _
    one_pos prepared hbase hdist hres
  have hΛ : 0 < pB.recenterConstant := lt_of_lt_of_le (by norm_num) pB.recenterConstant_ge_four
  obtain ⟨T, hQ⟩ := exists_budget_tower hΛ Γ.Ctime (1 / 8646) (by norm_num) hstep X₀ hX₀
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
    hrecHEq, hcan, -, hnc, -, hδlim, hrecent⟩, hdiag, -, -, hmi, -⟩ := hOld
  have hconst := canonicalConstantsSupply_of_closedBirthConstants Γ
  have hdelta : ∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t :=
    fun t ht => (hdiag t ht).1
  have hlinkS : LinkedWindowsSupply records :=
    (hlinkfine T.toChain).linked_windows_supply F q records hTower ⟨hfixed, hradq, hordq, haccq, hrc⟩
      (fun n i j hij => hrecHEq n i j hij)
  have hP6 : LargerBallCanonicalLateSupply F Γ.epsilon (max Γ.C1s Γ.Cbirth)
      (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) :=
    largerBallCanonicalLateSupply_of_core
      (hP6p T.toChain F q hTower hdiag haccP6 hradB hordB)
  have hguard : ∀ (m : ℕ) (i : Fin (T.toChain.state (m + 1)).native.eventCount) (A : ℝ), 0 < A →
      q.delta ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) <
        diagonalAccuracy q.delta A
          ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) →
      A < 12 * (3 : ℝ) ^ m := by
    intro m i A hA hlt
    obtain ⟨-, -, -, -, hAg, -⟩ := hmi m i
    exact lt_of_accuracyGuard T.toChain q (fun t ht => (hdiag t ht).1) hA hAg hlt
  have hS8 : LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) :=
    hS8wire hP3 hprof hradq hordq haccq hacc₀ records hlinkS hδanti hρanti hcan
      (hKp Cdist _ T (fun j => (hQ j).1) F q hTower hdiag hguard haccκ hradB hordB) hP6
      (fun A hA hw hb => hspinep T.toChain F q hTower hdiag haccsp hradB hordB A hA hw hb)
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
    hcof ((hlinkfine T.toChain).eventually_linked_canonical_window W)
  have hStrong := strongCanonicalSupply_of_pointwise_full
    (hfullp T.toChain F q hTower hdiag haccfull hradB hordB)
  have hacc17 : ∀ n, T.toChain.accuracy n ≤ 1 / 8646 :=
    fun n => ((T.extension n).accuracy_le_cap).trans (hQ n).2.2
  have hS17 := compatibleCapsSupply_of_eventDelta records
    (eventDelta_of_accuracy T.toChain (1 / 8646) hacc17 F q hdelta)
  exact enhanced_surgery_full_existence_of_chain hP3 hprof ⟨T.toChain, F, q, κ, records, Γ.epsilon,
    max Γ.C1s Γ.Cbirth, max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ)), hTower, rfl,
    ⟨hfixed, hradq, hordq, haccq⟩, hconst, hκ, hκanti, hδanti, hρanti, hcan, hnc, hδlim,
    hrecent, hS8, hlinkS, hTD, hlate, hP6, hStrong, hS17,
    frontierCollarSupplyFull F q⟩

theorem exists_enhancedSurgeryProfileFull_of_spine_and_full_neck (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (hK : ∃ εκ : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εκ Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants} (Cdist : ℝ≥0) (εReserve : ℝ)
        (T : BlockTower pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve),
      (∀ j, BudgetCertificate pB.recenterConstant Γ.Ctime j (T.block j) (T.lookahead j)
        (T.request j)) →
      ∀ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters), F.tower = T.toChain.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal T.toChain).delta t ∧
        q.neckRadius t = (chainDiagonal T.toChain).neckRadius t) →
      (∀ (m : ℕ) (i : Fin (T.toChain.state (m + 1)).native.eventCount) (A : ℝ), 0 < A →
        q.delta ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) <
          diagonalAccuracy q.delta A
            ((T.toChain.state (m + 1)).native.time i.succ + (T.toChain.state (m + 1)).shift) →
        A < 12 * (3 : ℝ) ^ m) →
      pB.modelAccuracy ≤ εκ Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius)
    (hspine : ∃ εsp : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εsp Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εsp Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A → (∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'') →
        LargerBallCanonicalLateSupply F Γ.epsilon (max Γ.C1s Γ.Cbirth)
          (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∃ εP6 : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εP6 Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εP6 Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      CanonicalLateCore F Γ.epsilon (max Γ.C1s Γ.Cbirth)
        (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))))
    (hfull : ∃ εfull : ClosedBirthConstants → ℝ, (∀ Γ, 0 < εfull Γ) ∧
      ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εfull Γ → capWindowRadius + 1 ≤ pB.modelRadius →
      2 ≤ pB.modelOrder →
      ∃ T : ℝ, ∀ s : RegularSlice F.observation, T ≤ s.time →
        ∀ x : s.stage.Carrier, (q.neckRadius s.time ^ 2)⁻¹ < metricScalarAt s.metric x →
        ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness s.metric Γ.epsilon (max Γ.C1s Γ.Cbirth)
            (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) x,
          W.capTubeHasNeckChart Γ.epsilon ∧
          ∀ nk, W.alternative = DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalAlternative.neck nk →
            ∃ (s' : ℝ)
              (G : s.stage.IncomingSlab (s.history.time (Fin.last s.history.eventCount)) s'),
              (∀ τ ∈ Icc (s.history.time (Fin.last s.history.eventCount)) s.time,
                G.flow.metric τ = s.history.stageMetric (Fin.last s.history.eventCount) τ) ∧
              s.history.HistoryStrongNeckFull (Fin.last s.history.eventCount) G Γ.epsilon x
                s.time) :
    enhancedSurgeryFullExistence P g :=
  exists_enhancedSurgeryProfileFull_of_prepared_chain P g (hpbase_of_provider P g) hK hspine hP6b
    (fun S => hlinkfine_of_chain S) hfull

end DifferentialGeometry.RicciFlow.LongTime
