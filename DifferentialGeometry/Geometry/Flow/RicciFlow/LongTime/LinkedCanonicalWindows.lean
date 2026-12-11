module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.GapTopLinked
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.HcofWire
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedWindowsWire
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.LinkedRecordSupply
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.RequestCofinal

public section

set_option autoImplicit false

noncomputable section

open Set Filter DifferentialGeometry DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery
open scoped NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem hlinkfine_of_chain {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pB Γ P g) :
    LinkedAndFine S :=
  ⟨fun F q records hTower hstatic hbridge =>
      linkedWindowsSupply_of_chain S F q records hTower hstatic hbridge,
    fun W => lateLinkedHlink_of_chain S W⟩

theorem hcof_of_tower {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {Cdist : ℝ≥0} {cMax Dstar εReserve : ℝ}
    (T : BlockTower pB Γ P g Cdist cMax Dstar εReserve)
    (hcofT : ∀ j, RequestCofinal j (T.request j))
    (W : ∀ m, History.PreparedSpatial.PreparedSpatialStepRetention (T.toChain.state m) (T.toChain.state (m + 1))
      (T.toChain.accuracy m) (1 / ((m : ℝ) + 2)) (T.request m).epsCut (T.request m).Dcut
      (T.request m).mcut) :
    ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder := by
  intro D ζ m hζ
  obtain ⟨k₀, hk₀⟩ := Filter.eventually_atTop.1
    (tower_fine_request_eventually T hcofT hζ D m)
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hk₀ k hk (W k)
  exact ⟨h2, h1, h3⟩

theorem linkedPackage_of_chain {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pB Γ P g)
    {εcut Dcut : ℕ → ℝ} {mcut : ℕ → ℕ}
    (W : ∀ n, History.PreparedSpatial.PreparedSpatialStepRetention (S.state n) (S.state (n + 1)) (S.accuracy n)
      (1 / ((n : ℝ) + 2)) (εcut n) (Dcut n) (mcut n))
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (hTower : F.tower = S.tower)
    (hstatic : q.fixed = pB.fixed ∧ q.modelRadius = pB.modelRadius ∧ q.modelOrder = pB.modelOrder ∧
      q.modelAccuracy = pB.modelAccuracy ∧ q.recenterConstant = pB.recenterConstant)
    (hbridge : ∀ (n : ℕ) (i : Fin (F.tower.history n).eventCount)
      (j : Fin (S.observation n).history.eventCount), i.val = j.val →
        HEq (records n i).nominalRadius ((S.observation n).records j).nominalRadius ∧
        HEq (records n i).delta ((S.observation n).records j).delta ∧
        HEq (records n i).order ((S.observation n).records j).order ∧
        HEq (records n i).neck ((S.observation n).records j).neck ∧
        HEq (records n i).static ((S.observation n).records j).static)
    (hfixed : q.fixed = pB.fixed) (hrc : q.recenterConstant = pB.recenterConstant)
    (hmi : ∀ (m : ℕ) (i : Fin (S.state (m + 1)).native.eventCount) (n : ℕ),
      (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ≤ (n : ℝ) →
      ∃ j : Fin (F.tower.history n).eventCount,
        j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
        HEq (records n j).delta ((W m).fineRecords i).delta ∧
        HEq (records n j).order ((W m).fineRecords i).order ∧
        HEq (records n j).neck ((W m).fineRecords i).neck)
    (hblock : ∀ (n : ℕ) (j : Fin (F.tower.history n).eventCount),
      ∃ m : ℕ, ∃ i : Fin (S.state (m + 1)).native.eventCount,
        j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
        (F.tower.history n).time j.succ =
          (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ∧
        (F.tower.history n).time j.succ ≤ (3 : ℝ) ^ m ∧
        EventData.MetricCutCapEvent.SamePresentation
          (translateRetainedCoreEvent ((S.state (m + 1)).native.coreEvent i)
            (S.state (m + 1)).shift).toMetricCutCapEvent
          ((F.tower.history n).toHistory.event j) ∧
        ∀ b' : ((F.tower.history n).toHistory.event j).RetainedBoundaryIndex,
          ∃ (b : ((S.state (m + 1)).native.toHistory.event i).RetainedBoundaryIndex)
            (raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap q.fixed
              (W m).fineParameters.modelRadius (W m).fineParameters.modelOrder
              (W m).fineParameters.modelAccuracy b'),
            HEq b b' ∧ raw.hasCanonicalWindow ∧
            raw.delta = (((W m).fineRecords i).static b).delta ∧
            raw.order = (((W m).fineRecords i).static b).order ∧
            HEq raw.neck (((W m).fineRecords i).static b).neck ∧
            raw.witness.windowMetric = (((W m).fineRecords i).static b).witness.windowMetric)
    (hcof : ∀ (D ζ : ℝ) (m : ℕ), 0 < ζ → ∃ k₀ : ℕ, ∀ k, k₀ ≤ k →
      D ≤ (W k).fineParameters.modelRadius ∧ (W k).fineParameters.modelAccuracy ≤ ζ ∧
        m ≤ (W k).fineParameters.modelOrder) :
    LinkedWindowsSupply records ∧ LateLinkedRecordsSupply F q :=
  ⟨linkedWindowsSupply_of_chain S F q records hTower hstatic hbridge,
    lateLinkedRecordsSupply_of_astra S W F q records hfixed hrc hmi hblock hcof
      (lateLinkedHlink_of_chain S W)⟩

theorem lateLinked_of_cofinal_request {pB : CutoffParameters} {Γ : ClosedBirthConstants}
    {P : ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} (S : History.PreparedSpatialChain pB Γ P g)
    (request : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ × ℕ × ℝ) (rNext : ℕ → ℝ)
    (hCof : ∀ (Aact E rTerm qDeriv ρ : ℝ), 0 ≤ E → 0 < rTerm → 0 < qDeriv → 0 < ρ →
      let req := request Aact E rTerm qDeriv ρ
      req.1 ≤ (E + 1)⁻¹ ∧ E ≤ req.2.1 ∧ E ≤ (req.2.2.1 : ℝ))
    (hrNext : ∀ n, 0 < rNext n)
    (W : ∀ n, History.PreparedSpatial.PreparedSpatialStepRetention (S.state n) (S.state (n + 1)) (S.accuracy n)
      (1 / ((n : ℝ) + 2)) (preparedSpatialPhysicalQualityRequest request n (rNext n)).1
      (preparedSpatialPhysicalQualityRequest request n (rNext n)).2.1
      (preparedSpatialPhysicalQualityRequest request n (rNext n)).2.2.1)
    (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (records : CutoffRecords F q)
    (hfixed : q.fixed = pB.fixed) (hrc : q.recenterConstant = pB.recenterConstant)
    (hmi : ∀ (m : ℕ) (i : Fin (S.state (m + 1)).native.eventCount) (n : ℕ),
      (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ≤ (n : ℝ) →
      ∃ j : Fin (F.tower.history n).eventCount,
        j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
        HEq (records n j).delta ((W m).fineRecords i).delta ∧
        HEq (records n j).order ((W m).fineRecords i).order ∧
        HEq (records n j).neck ((W m).fineRecords i).neck)
    (hblock : ∀ (n : ℕ) (j : Fin (F.tower.history n).eventCount),
      ∃ m : ℕ, ∃ i : Fin (S.state (m + 1)).native.eventCount,
        j.val = ((S.state (m + 1)).affine.eventIndex i).val ∧
        (F.tower.history n).time j.succ =
          (S.state (m + 1)).native.time i.succ + (S.state (m + 1)).shift ∧
        (F.tower.history n).time j.succ ≤ (3 : ℝ) ^ m ∧
        EventData.MetricCutCapEvent.SamePresentation
          (translateRetainedCoreEvent ((S.state (m + 1)).native.coreEvent i)
            (S.state (m + 1)).shift).toMetricCutCapEvent
          ((F.tower.history n).toHistory.event j) ∧
        ∀ b' : ((F.tower.history n).toHistory.event j).RetainedBoundaryIndex,
          ∃ (b : ((S.state (m + 1)).native.toHistory.event i).RetainedBoundaryIndex)
            (raw : ((F.tower.history n).toHistory.event j).PresentedStaticCap q.fixed
              (W m).fineParameters.modelRadius (W m).fineParameters.modelOrder
              (W m).fineParameters.modelAccuracy b'),
            HEq b b' ∧ raw.hasCanonicalWindow ∧
            raw.delta = (((W m).fineRecords i).static b).delta ∧
            raw.order = (((W m).fineRecords i).static b).order ∧
            HEq raw.neck (((W m).fineRecords i).static b).neck ∧
            raw.witness.windowMetric = (((W m).fineRecords i).static b).witness.windowMetric) :
    LateLinkedRecordsSupply F q :=
  lateLinkedRecordsSupply_of_astra S W F q records hfixed hrc hmi hblock
    (hcof_of_cofinal_request S request rNext hCof hrNext W)
    (lateLinkedHlink_of_chain S W)

end DifferentialGeometry.RicciFlow.LongTime
