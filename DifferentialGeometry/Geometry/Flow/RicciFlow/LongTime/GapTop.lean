module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CompatibleCaps
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.DeltaKnob
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.FrontierCollarFull
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedWindows
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedRecordSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.StrongSupplyPackMain
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.TimeDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RequestCofinal
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.SmallVol.ProfileAlign
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RecordsCoarsen
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatial.BirthVolumeOrReserve

public section

section

set_option autoImplicit false

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem s8_of_smallVol (ε C1 C2 : ℝ) (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ {g : P.Metric} {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {pBase q : CutoffParameters},
      CollarWindowSupply.{u} pBase → ModelConstraintsSupply pBase εProf.{u} →
      q.modelRadius = pBase.modelRadius → q.modelOrder = pBase.modelOrder →
      q.modelAccuracy = pBase.modelAccuracy → pBase.modelAccuracy ≤ ε₀ →
      ∀ records : CutoffRecords F q, LinkedWindowsSupply records →
      AntitoneOn q.delta (Ici 0) → AntitoneOn q.neckRadius (Ici 0) →
      HistoryCanonicalSupply F q.neckRadius ε C1 C2 →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius →
      LargerBallCanonicalLateSupply F ε C1 C2 →
      (∀ A : ℝ, 1 < A → (∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'') →
        LargerBallCanonicalLateSupply F ε C1 C2 →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A) →
      LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) := by
  obtain ⟨N, hN, hdeg⟩ := DifferentialGeometry.RicciFlow.LongTime.exists_uniform_stageDegreeBound.{u} P
  obtain ⟨ε₀, hε₀, hE⟩ := smallVolWindow_of_hext.{u} ε C1 C2 N hN
  refine ⟨ε₀, hε₀, ?_⟩
  intro g F pBase q hP3 hprof hrad hord hacc hacc₀ records hlink hδanti hρanti hcanon hwide hb
    hspine A hA
  exact hspine A hA (hE (zero_lt_one.trans hA) hP3 hprof hrad hord hacc hacc₀ records hlink hδanti
    hρanti hcanon (hdeg F) hwide) hb

end DifferentialGeometry.RicciFlow.LongTime

end
end

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal Topology ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}

theorem budgetChoice_cofinal_capped (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (δ₀ : ℝ)
    (hδ₀ : 0 < δ₀) (j : ℕ) :
    ∀ X : BlockState pBase C P g j, Inv Cdist cMax Dstar εReserve X →
      ∀ ℓ : BlockLookahead X, LookaheadReady Cdist cMax Dstar εReserve X ℓ →
        ∃ req : BlockRequest, RequestReady X req ∧ RequestCofinal j req ∧
          req.accuracyCap ≤ δ₀ := by
  intro X _ _ _
  have hδ : 0 < X.parameters.delta (preparedSpatialHorizon j) :=
    X.parameters.delta_pos _ (blockActivation_mem j).1
  have hj2 : (0 : ℝ) < 1 / ((j : ℝ) + 2) := by positivity
  refine ⟨BlockRequest.cofinal j
    (min (min (1 / ((j : ℝ) + 2)) (X.parameters.delta (preparedSpatialHorizon j) / 4)) δ₀),
    ?_, requestCofinal_cofinal _ _, min_le_right _ _⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact lt_min (lt_min hj2 (by positivity)) hδ₀
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact hj2
  · change 0 < (j : ℝ) + 1
    positivity

theorem tower_of_blockSteps_pred {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (Q : ℕ → BlockRequest → Prop)
    (hW0 : ∀ j, ∀ X : BlockState pBase C P g j, Inv Cdist cMax Dstar εReserve X →
      ∀ ℓ : BlockLookahead X, LookaheadReady Cdist cMax Dstar εReserve X ℓ →
        ∃ req : BlockRequest, RequestReady X req ∧ Q j req)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1) :
    ∃ T : BlockTower pBase C P g Cdist cMax Dstar εReserve,
      T.block 0 = X₀ ∧ ∀ j, Q j (T.request j) := by
  classical
  let Certified (n : ℕ) :=
    {X : BlockState pBase C P g n // Inv Cdist cMax Dstar εReserve X}
  let look (n : ℕ) (X : Certified n) : BlockLookahead X.1 :=
    Classical.choose (hstep n X.1 X.2)
  have look_spec (n : ℕ) (X : Certified n) :=
    Classical.choose_spec (hstep n X.1 X.2)
  let req (n : ℕ) (X : Certified n) : BlockRequest :=
    Classical.choose (hW0 n X.1 X.2 (look n X) (look_spec n X).1)
  have req_spec (n : ℕ) (X : Certified n) :
      RequestReady X.1 (req n X) ∧ Q n (req n X) :=
    Classical.choose_spec (hW0 n X.1 X.2 (look n X) (look_spec n X).1)
  have ext (n : ℕ) (X : Certified n) := (look_spec n X).2 (req n X) (req_spec n X).1
  let next (n : ℕ) (X : Certified n) : Certified (n + 1) :=
    ⟨Classical.choose (ext n X), (Classical.choose_spec (Classical.choose_spec (ext n X))).2⟩
  let acc (n : ℕ) (X : Certified n) : ℝ := Classical.choose (Classical.choose_spec (ext n X))
  have next_spec (n : ℕ) (X : Certified n) :
      PhysicalExtension X.1 (next n X).1 (look n X) (req n X) (acc n X) :=
    (Classical.choose_spec (Classical.choose_spec (ext n X))).1
  let chain : ∀ n : ℕ, Certified n := fun n => Nat.rec ⟨X₀, hX₀⟩ (fun n X => next n X) n
  exact ⟨{ block := fun n => (chain n).1
           lookahead := fun n => look n (chain n)
           request := fun n => req n (chain n)
           accuracy := fun n => acc n (chain n)
           inv := fun n => (chain n).2
           ready := fun n => ⟨(look_spec n (chain n)).1, (req_spec n (chain n)).1⟩
           extension := fun n => next_spec n (chain n)
           initial_history := hhist
           initial_radius_le := hrad }, rfl, fun n => (req_spec n (chain n)).2⟩

theorem exists_initialControl (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric) :
    ∃ a₀ : ℝ, ∀ (H : EventData.ObservedHistory.{u}) (_ : InitialIdentification P g H),
      (∀ x, InFixedHamiltonIveyRegion (H.initialMetric 0) a₀ x) ∧
        ∀ x, -3 / a₀ ≤ metricScalarAt (H.initialMetric 0) x := by
  obtain ⟨_εcap, _cBG, -, -, _Cdist, -, _constants, makeInitial⟩ :=
    History.PreparedSpatial.exists_surgery_with_physical_requests_and_test_volume_or_reserve_at_closed_poles.{u}
      (DifferentialGeometry.Geometry.Neck.transitionEnd + 1) (by linarith)
  obtain ⟨a₀, -, hctrl, -⟩ := makeInitial P g
  exact ⟨a₀, hctrl⟩

theorem enhanced_surgery_full_existence_of_gaps (P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g : P.Metric)
    (εK : ClosedBirthConstants → ℝ) (hεK : ∀ Γ, 0 < εK Γ)
    (hpbase : ∃ (Cdist : ℝ≥0) (Γ : ClosedBirthConstants), ∀ εReserve : ℝ, 0 < εReserve →
      ∃ (pB : CutoffParameters) (prepared : History.ClosedBirthPreparedClass pB Γ P g 1),
        prepared.parameters = pB ∧ prepared.HasDistanceExtension Cdist ∧
        prepared.HasReserveQuality (capWindowRadius + 1) εReserve ∧
        collarAdmitsAllOrders.{u} pB.fixed.collarLength pB.fixed.collar_pos ∧
        ∀ j : ℕ, BlockStep pB Γ P g Cdist 1 (capWindowRadius + 1) εReserve j)
    (hK : ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εK Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      LocalKappaWideSupply F q.delta (diagonalAccuracy q.delta) q.neckRadius)
    (hspine : ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εK Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      ∀ A : ℝ, 1 < A → (∃ κ'' : ℝ, 0 < κ'' ∧ LocalKappaWindowAt F (fun _ => 0) A κ'') →
        LargerBallCanonicalLateSupply F Γ.epsilon (max Γ.C1s Γ.Cbirth)
          (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) →
        LargerBallScalarAt F q.delta (diagonalAccuracy q.delta) A)
    (hP6b : ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εK Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
      LargerBallCanonicalLateSupply F Γ.epsilon (max Γ.C1s Γ.Cbirth)
        (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))))
    (hlinkS10 : ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters)
      (records : CutoffRecords F q), F.tower = S.tower →
      (∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
        (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).static ((S.observation n).records j).static) →
      LinkedWindowsSupply records)
    (hfine : ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
      (W : ∀ n, History.PreparedSpatial.PreparedSpatialStepRetention (S.state n) (S.state (n + 1)) (S.accuracy n)
        (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n)),
      ∀ k (i : Fin (S.state (k + 1)).native.eventCount) b,
        (((W k).fineRecords i).static b).hasLinkedCanonicalWindow)
    (hfull : ∀ {pB : CutoffParameters} {Γ : ClosedBirthConstants}
      (S : History.PreparedSpatialChain pB Γ P g) (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters),
      F.tower = S.tower →
      (∀ t : ℝ, 0 ≤ t → q.delta t = (chainDiagonal S).delta t ∧
        q.neckRadius t = (chainDiagonal S).neckRadius t) →
      pB.modelAccuracy ≤ εK Γ → capWindowRadius + 1 ≤ pB.modelRadius → 2 ≤ pB.modelOrder →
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
  obtain ⟨ε₀, hε₀, hS8wire⟩ := s8_of_smallVol.{u} Γ.epsilon (max Γ.C1s Γ.Cbirth)
    (max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ))) P
  have hεR : 0 < min εProf.{u} (min (εK Γ) ε₀) :=
    lt_min εProf_pos (lt_min (hεK Γ) hε₀)
  obtain ⟨pB, prepared, hbase, hdist, hres, hcollar, hstep⟩ := hmake _ hεR
  obtain ⟨hacc, hradB, hordB⟩ := pBase_bounds_of_reserve hbase hres
  have haccProf : pB.modelAccuracy ≤ εProf.{u} := hacc.trans (min_le_left _ _)
  have haccK : pB.modelAccuracy ≤ εK Γ := hacc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hacc₀ : pB.modelAccuracy ≤ ε₀ := hacc.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hP3 : CollarWindowSupply.{u} pB := ⟨hcollar, hradB⟩
  have hprof : ModelConstraintsSupply pB εProf.{u} := by
    refine ⟨haccProf, hordB, ?_⟩
    have hte := DifferentialGeometry.Geometry.Neck.transitionEnd_pos
    unfold capWindowRadius at hradB
    linarith
  obtain ⟨X₀, hX₀, hhist, hrad₀⟩ := exists_inv_base Cdist 1 (capWindowRadius + 1) _
    one_pos prepared hbase hdist hres
  obtain ⟨T, -, hQ⟩ := tower_of_blockSteps_pred
    (fun j req => RequestCofinal j req ∧ req.accuracyCap ≤ 1 / 8646)
    (fun j X hX ℓ hℓ => by
      obtain ⟨req, h1, h2, h3⟩ := budgetChoice_cofinal_capped Cdist 1
        (capWindowRadius + 1) _ (1 / 8646) (by norm_num) j X hX ℓ hℓ
      exact ⟨req, h1, h2, h3⟩) hstep X₀ hX₀ hhist hrad₀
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
    hlinkS10 T.toChain F q records hTower (fun n i j hij => (hrecHEq n i j hij).2.2.2.2)
  have hP6 := hP6b T.toChain F q hTower hdiag haccK hradB hordB
  have hS8 : LargerBallScalarLargeSupply F q.delta (diagonalAccuracy q.delta) :=
    hS8wire hP3 hprof hradq hordq haccq hacc₀ records hlinkS hδanti hρanti hcan
      (hK T.toChain F q hTower hdiag haccK hradB hordB) hP6
      (fun A hA hw hb => hspine T.toChain F q hTower hdiag haccK hradB hordB A hA hw hb)
  have hTD := timeDerivativeSupply_of_astra T.toChain _ _ _ W hshift hoffset F hTower q
    hρanti (diagonal_neckRadius_of_prefix T.toChain q (fun n t ht => (hpref n t ht).2.1))
  have hcof : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder := by
    intro D ζ m hζ
    obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
      (tower_fine_request_eventually T (fun j => (hQ j).1) hζ D m)
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hk₀ k hk (W k)
    exact ⟨h2, h1, h3⟩
  have hlate := lateLinkedRecordsSupply_of_outer T.toChain W F q records hfixed hrc hmi hRaw
    hcof (lateLinkedHlink_of_fineLinked T.toChain W (hfine T.toChain W))
  have hStrong := strongCanonicalSupply_of_pointwise_full
    (hfull T.toChain F q hTower hdiag haccK hradB hordB)
  have hacc17 : ∀ n, T.toChain.accuracy n ≤ 1 / 8646 :=
    fun n => ((T.extension n).accuracy_le_cap).trans (hQ n).2
  have hS17 := compatibleCapsSupply_of_eventDelta records
    (eventDelta_of_accuracy T.toChain (1 / 8646) hacc17 F q hdelta)
  exact enhanced_surgery_full_existence_of_chain hP3 hprof ⟨T.toChain, F, q, κ, records, Γ.epsilon,
    max Γ.C1s Γ.Cbirth, max Γ.C2s (max Γ.Cbirth (Γ.Cgrad : ℝ)), hTower, rfl,
    ⟨hfixed, hradq, hordq, haccq⟩, hconst, hκ, hκanti, hδanti, hρanti, hcan, hnc, hδlim,
    hrecent, hS8, hlinkS, hTD, hlate, hP6, hStrong, hS17,
    frontierCollarSupplyFull F q⟩

end DifferentialGeometry.RicciFlow.LongTime
