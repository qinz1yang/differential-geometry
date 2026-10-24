import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialDistanceBase
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialReserveQualityData
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.PreparedSpatialStepRetention
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialChain
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.History.PreparedSpatialStatePort
import DifferentialGeometry.Topology.ThreeManifold.EventData

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

abbrev BlockState (pBase : CutoffParameters) (C : ClosedBirthConstants)
    (P : OrientedThreeStage.{u}) (g : P.Metric) (j : ℕ) : Type _ :=
  PreparedSpatialState pBase C P g (preparedSpatialHorizon j) ((3 : ℝ) ^ j)

variable {pBase : CutoffParameters} {C : ClosedBirthConstants}
  {P : OrientedThreeStage.{u}} {g : P.Metric}

structure BlockLookahead {j : ℕ} (X : BlockState pBase C P g j) where
  nextClass : ClosedBirthPreparedClass pBase C (X.native.stage (Fin.last X.native.eventCount))
    (X.native.initialMetric (Fin.last X.native.eventCount))
    ((3 : ℝ) ^ (j + 1) - X.history.time (Fin.last X.history.eventCount))
  rNext : ℝ

structure BlockRequest where
  epsCut : ℝ
  Dcut : ℝ
  mcut : ℕ
  accuracyCap : ℝ

def BlockRequest.unit : BlockRequest := ⟨1, 1, 0, 1⟩

def TimeDerivativeControl {j : ℕ} (X : BlockState pBase C P g j) : Prop :=
  ∀ (k : Fin (X.history.eventCount + 1)) (y : (X.history.stage k).Carrier) (s : ℝ),
    s ∈ Ioo (X.history.time k) (X.history.toHistory.stageEndTime k) →
    (X.radius ^ 2)⁻¹ < metricScalarAt (X.history.toHistory.stageMetric k s) y →
    |derivWithin (fun v => metricScalarAt (X.history.toHistory.stageMetric k v) y)
      (Iic s) s| ≤ C.Ctime * metricScalarAt (X.history.toHistory.stageMetric k s) y ^ 2

structure Inv (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) {j : ℕ}
    (X : BlockState pBase C P g j) : Prop where
  fit : X.radius * Real.sqrt X.prepared.Qall ≤ 100 * cMax
  reserve : X.prepared.HasReserveQuality Dstar εReserve
  distance : X.DistanceData Cdist
  timeDerivative : TimeDerivativeControl X

structure LookaheadReady (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) {j : ℕ}
    (X : BlockState pBase C P g j) (ℓ : BlockLookahead X) : Prop where
  rNext_pos : 0 < ℓ.rNext
  rNext_le : ℓ.rNext ≤ X.radius
  threshold : ℓ.nextClass.Qall ≤ (ℓ.rNext ^ 2)⁻¹
  fit : ℓ.rNext * Real.sqrt ℓ.nextClass.Qall ≤ 100 * cMax
  next_reserve : ℓ.nextClass.HasReserveQuality Dstar εReserve
  next_distance : ℓ.nextClass.HasDistanceExtension Cdist
  overlap_noncollapsed : X.native.NoncollapsedBefore X.prepared.kappa C.epsilon X.native.horizon
  overlap_estimates : NativeEstimates X.native C.epsilon C.C1 C.C2 C.C1s C.C2s
    X.prepared.qcan X.prepared.qs C.tauMin C.Ctime C.Cgrad

structure RequestReady {j : ℕ} (X : BlockState pBase C P g j)
    (req : BlockRequest) : Prop where
  cap_pos : 0 < req.accuracyCap
  cap_le_level : req.accuracyCap ≤ 1 / ((j : ℝ) + 2)
  cap_le_quarter : req.accuracyCap ≤ X.parameters.delta (preparedSpatialHorizon j) / 4
  epsCut_pos : 0 < req.epsCut
  Dcut_pos : 0 < req.Dcut

structure ReadyForNextBlock (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) {j : ℕ}
    (X : BlockState pBase C P g j) (ℓ : BlockLookahead X)
    (req : BlockRequest) : Prop where
  lookahead : LookaheadReady Cdist cMax Dstar εReserve X ℓ
  request : RequestReady X req

structure PhysicalExtension {j : ℕ} (X : BlockState pBase C P g j)
    (Y : BlockState pBase C P g (j + 1)) (ℓ : BlockLookahead X)
    (req : BlockRequest) (d : ℝ) : Prop where
  successor : PreparedSpatialSuccessor X Y ((5 / 6 : ℝ) * 3 ^ j) (1 / ((j : ℝ) + 2)) d
  accuracy_pos : 0 < d
  accuracy_lt_one : d < 1
  accuracy_le_cap : d ≤ req.accuracyCap
  shift_eq : Y.shift = X.history.time (Fin.last X.history.eventCount)
  offset_eq : Y.offset = X.history.eventCount
  nativeStage_eq : Y.nativeStage = X.native.stage (Fin.last X.native.eventCount)
  nativeMetric_heq : HEq Y.nativeMetric (X.native.initialMetric (Fin.last X.native.eventCount))
  radius_eq : Y.radius = ℓ.rNext
  prepared_heq : HEq Y.prepared ℓ.nextClass
  retention : Nonempty (PreparedSpatialStepRetention X Y d (1 / ((j : ℝ) + 2))
    req.epsCut req.Dcut req.mcut)

variable (pBase C P g)

def BudgetChoice (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (j : ℕ) : Prop :=
  ∀ X : BlockState pBase C P g j, Inv Cdist cMax Dstar εReserve X →
    ∀ ℓ : BlockLookahead X, LookaheadReady Cdist cMax Dstar εReserve X ℓ →
      ∃ req : BlockRequest, RequestReady X req

def BlockStep (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (j : ℕ) : Prop :=
  ∀ X : BlockState pBase C P g j, Inv Cdist cMax Dstar εReserve X →
    ∃ ℓ : BlockLookahead X, LookaheadReady Cdist cMax Dstar εReserve X ℓ ∧
      ∀ req : BlockRequest, RequestReady X req →
        ∃ (Y : BlockState pBase C P g (j + 1)) (d : ℝ),
          PhysicalExtension X Y ℓ req d ∧ Inv Cdist cMax Dstar εReserve Y

structure BlockTower (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) where
  block : ∀ n : ℕ, BlockState pBase C P g n
  lookahead : ∀ n : ℕ, BlockLookahead (block n)
  request : ℕ → BlockRequest
  accuracy : ℕ → ℝ
  inv : ∀ n : ℕ, Inv Cdist cMax Dstar εReserve (block n)
  ready : ∀ n : ℕ,
    ReadyForNextBlock Cdist cMax Dstar εReserve (block n) (lookahead n) (request n)
  extension : ∀ n : ℕ,
    PhysicalExtension (block n) (block (n + 1)) (lookahead n) (request n) (accuracy n)
  initial_history : (block 0).history = RetainedCoreHistory.atZero P g
  initial_radius_le : (block 0).radius ≤ 1

variable {pBase C P g}

theorem preparedClass_heq_transport {P Q : OrientedThreeStage.{u}} {g : P.Metric}
    {g' : Q.Metric} {B B' : ℝ} {K : ClosedBirthPreparedClass pBase C P g B}
    {K' : ClosedBirthPreparedClass pBase C Q g' B'} (hP : P = Q) (hg : HEq g g') (hB : B = B')
    (hK : HEq K K') (Dstar εReserve : ℝ) :
    K.Qall = K'.Qall ∧
      (K.HasReserveQuality Dstar εReserve ↔ K'.HasReserveQuality Dstar εReserve) := by
  cases hP
  cases eq_of_heq hg
  cases hB
  cases eq_of_heq hK
  exact ⟨rfl, Iff.rfl⟩

theorem overlap_of_state {j : ℕ} (X : BlockState pBase C P g j) :
    X.native.NoncollapsedBefore X.prepared.kappa C.epsilon X.native.horizon ∧
      NativeEstimates X.native C.epsilon C.C1 C.C2 C.C1s C.C2s
        X.prepared.qcan X.prepared.qs C.tauMin C.Ctime C.Cgrad := by
  obtain ⟨hnc, hest, -⟩ := X.prepared.control X.native X.nativeInitial X.nativeParameters
    X.nativeRecords X.native_lt_capacity.le X.nativeClass
  exact ⟨hnc, hest⟩

theorem lookaheadReady_of_class {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ} {j : ℕ}
    {X : BlockState pBase C P g j} (ℓ : BlockLookahead X)
    (hr : 0 < ℓ.rNext) (hrle : ℓ.rNext ≤ X.radius)
    (hQ : ℓ.nextClass.Qall ≤ (ℓ.rNext ^ 2)⁻¹)
    (hfit : ℓ.rNext * Real.sqrt ℓ.nextClass.Qall ≤ 100 * cMax)
    (hres : ℓ.nextClass.HasReserveQuality Dstar εReserve)
    (hdist : ℓ.nextClass.HasDistanceExtension Cdist) :
    LookaheadReady Cdist cMax Dstar εReserve X ℓ :=
  ⟨hr, hrle, hQ, hfit, hres, hdist, (overlap_of_state X).1, (overlap_of_state X).2⟩

theorem blockActivation_mem (j : ℕ) :
    0 ≤ preparedSpatialHorizon j ∧ preparedSpatialHorizon j ≤ (5 / 6 : ℝ) * 3 ^ j ∧
      (5 / 6 : ℝ) * 3 ^ j < (3 : ℝ) ^ j := by
  have hp : (0 : ℝ) < 3 ^ j := pow_pos (by norm_num) j
  refine ⟨?_, ?_, by linarith⟩
  · cases j with
    | zero => exact le_rfl
    | succ n => exact (pow_pos (by norm_num : (0 : ℝ) < 3) n).le
  · cases j with
    | zero => norm_num [preparedSpatialHorizon]
    | succ n =>
      change (3 : ℝ) ^ n ≤ (5 / 6 : ℝ) * 3 ^ (n + 1)
      have hq : (0 : ℝ) < 3 ^ n := pow_pos (by norm_num) n
      rw [pow_succ]
      nlinarith

theorem budgetChoice (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (j : ℕ) :
    BudgetChoice pBase C P g Cdist cMax Dstar εReserve j := by
  intro X _ _ _
  have hδ : 0 < X.parameters.delta (preparedSpatialHorizon j) :=
    X.parameters.delta_pos _ (blockActivation_mem j).1
  refine ⟨⟨1, 1, 0, min (1 / ((j : ℝ) + 2)) (X.parameters.delta (preparedSpatialHorizon j) / 4)⟩,
    ⟨lt_min (by positivity) (by positivity), min_le_left _ _, min_le_right _ _, one_pos,
      one_pos⟩⟩

namespace BlockTower

variable {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}

def toChain (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) :
    PreparedSpatialChain pBase C P g where
  state := T.block
  accuracy := T.accuracy
  accuracy_pos n := (T.extension n).accuracy_pos
  accuracy_lt_one n := (T.extension n).accuracy_lt_one
  accuracy_le n := (T.extension n).accuracy_le_cap.trans (T.ready n).request.cap_le_level
  successor n := (T.extension n).successor
  initial_history := T.initial_history
  initial_radius_le := T.initial_radius_le

theorem toChain_state (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (n : ℕ) :
    T.toChain.state n = T.block n := rfl

theorem toChain_accuracy_le_quarter
    (T : BlockTower pBase C P g Cdist cMax Dstar εReserve) (n : ℕ) :
    T.toChain.accuracy n ≤ (T.block n).parameters.delta (preparedSpatialHorizon n) / 4 :=
  (T.extension n).accuracy_le_cap.trans (T.ready n).request.cap_le_quarter

end BlockTower

theorem tower_of_blockSteps {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (hW0 : ∀ j, BudgetChoice pBase C P g Cdist cMax Dstar εReserve j)
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1) :
    ∃ T : BlockTower pBase C P g Cdist cMax Dstar εReserve, T.block 0 = X₀ := by
  classical
  let Certified (n : ℕ) :=
    {X : BlockState pBase C P g n // Inv Cdist cMax Dstar εReserve X}
  let look (n : ℕ) (X : Certified n) : BlockLookahead X.1 :=
    Classical.choose (hstep n X.1 X.2)
  have look_spec (n : ℕ) (X : Certified n) :=
    Classical.choose_spec (hstep n X.1 X.2)
  let req (n : ℕ) (X : Certified n) : BlockRequest :=
    Classical.choose (hW0 n X.1 X.2 (look n X) (look_spec n X).1)
  have req_spec (n : ℕ) (X : Certified n) : RequestReady X.1 (req n X) :=
    Classical.choose_spec (hW0 n X.1 X.2 (look n X) (look_spec n X).1)
  have ext (n : ℕ) (X : Certified n) := (look_spec n X).2 (req n X) (req_spec n X)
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
           ready := fun n => ⟨(look_spec n (chain n)).1, req_spec n (chain n)⟩
           extension := fun n => next_spec n (chain n)
           initial_history := hhist
           initial_radius_le := hrad }, rfl⟩

theorem exists_chain_of_blockSteps {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (hstep : ∀ j, BlockStep pBase C P g Cdist cMax Dstar εReserve j)
    (X₀ : BlockState pBase C P g 0) (hX₀ : Inv Cdist cMax Dstar εReserve X₀)
    (hhist : X₀.history = RetainedCoreHistory.atZero P g) (hrad : X₀.radius ≤ 1) :
    ∃ T : BlockTower pBase C P g Cdist cMax Dstar εReserve,
      T.block 0 = X₀ ∧ T.toChain.state 0 = X₀ := by
  obtain ⟨T, hT⟩ := tower_of_blockSteps
    (budgetChoice Cdist cMax Dstar εReserve) hstep X₀ hX₀ hhist hrad
  exact ⟨T, hT, hT⟩

theorem exists_blockState_base (Cdist : ℝ≥0) (cMax : ℝ) (hcMax : 0 < cMax)
    (prepared : ClosedBirthPreparedClass pBase C P g 1) (hbase : prepared.parameters = pBase)
    (hprepared : prepared.HasDistanceExtension Cdist) :
    ∃ X : BlockState pBase C P g 0, X.DistanceData Cdist ∧
      X.history = RetainedCoreHistory.atZero P g ∧ X.radius ≤ 1 ∧
      X.radius * Real.sqrt X.prepared.Qall ≤ 100 * cMax ∧ HEq X.prepared prepared := by
  obtain ⟨S, hdist, hhist, -, -, -, -, -, -, hprep, -, -, hrad, hfit, -, -⟩ :=
    exists_prepared_spatial_base_with_distance_scalars_and_small_test_margin Cdist cMax hcMax
      pBase C P g prepared hbase hprepared
  exact ⟨S, hdist, hhist, hrad, hfit, hprep⟩

theorem timeDerivativeControl_zero (X : BlockState pBase C P g 0) :
    TimeDerivativeControl X := by
  intro k y s hs
  exfalso
  have hs' : s ∈ Ioo (X.history.toHistory.time k) (X.history.toHistory.stageEndTime k) := hs
  have h0 : 0 ≤ X.history.toHistory.time k := X.history.toHistory.time_nonneg k
  have h1 : X.history.toHistory.stageEndTime k ≤ X.history.toHistory.horizon :=
    X.history.toHistory.stageEndTime_le_horizon k
  have h2 : X.history.toHistory.horizon = 0 := X.horizon_eq
  linarith [hs'.1, hs'.2]

theorem exists_inv_base (Cdist : ℝ≥0) (cMax Dstar εReserve : ℝ) (hcMax : 0 < cMax)
    (prepared : ClosedBirthPreparedClass pBase C P g 1) (hbase : prepared.parameters = pBase)
    (hprepared : prepared.HasDistanceExtension Cdist)
    (hres : prepared.HasReserveQuality Dstar εReserve) :
    ∃ X : BlockState pBase C P g 0, Inv Cdist cMax Dstar εReserve X ∧
      X.history = RetainedCoreHistory.atZero P g ∧ X.radius ≤ 1 := by
  obtain ⟨S, hdist, hhist, -, hstage, hmetric, -, -, -, hprep, hshift, -, hrad, hfit, -, -⟩ :=
    exists_prepared_spatial_base_with_distance_scalars_and_small_test_margin Cdist cMax hcMax
      pBase C P g prepared hbase hprepared
  obtain ⟨-, hR⟩ := preparedClass_heq_transport hstage hmetric
    (by rw [hshift, sub_zero]) hprep Dstar εReserve
  exact ⟨S, ⟨hfit, hR.mpr hres, hdist, timeDerivativeControl_zero S⟩, hhist, hrad⟩

end DifferentialGeometry.RicciFlow.LongTime
