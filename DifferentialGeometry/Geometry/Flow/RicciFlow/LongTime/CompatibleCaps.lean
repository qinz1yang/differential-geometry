module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.EnhancedSurgeryProfileFromChain
public import DifferentialGeometry.Geometry.Neck.NeckBandEstimates

public section

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.RicciFlow.Surgery.Topology
open Set Filter TopologicalSpace
open scoped Topology NNReal ContDiff Manifold

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

section SameCap

variable {H : EventData.ObservedHistory.{u}} {i : Fin H.eventCount} {p q : CutoffParameters}

theorem sign_mem_Icc (c : Bool) : (if c then (1 : ℝ) else -1) ∈ Icc (-2 : ℝ) 2 := by
  cases c <;> norm_num

theorem static_neck_center_eq (R : GeometricCutoffRecord H i p)
    (Q : GeometricCutoffRecord H i q) (b : (H.event i).RetainedBoundaryIndex) :
    (R.static b).neck.center = (Q.neck b.1.1).chart
      ⟨((R.static b).neck.sphereMark, if b.1.2 then (1 : ℝ) else -1),
        Q.tube_in_buffer b.1.1 ((R.static b).neck.sphereMark, ⟨_, sign_mem_Icc b.1.2⟩)⟩ := by
  have hR := R.tube_eq b.1.1 ((R.static b).neck.sphereMark, ⟨_, sign_mem_Icc b.1.2⟩)
    (R.tube_in_buffer _ _)
  have hQ := Q.tube_eq b.1.1 ((R.static b).neck.sphereMark, ⟨_, sign_mem_Icc b.1.2⟩)
    (Q.tube_in_buffer _ _)
  calc (R.static b).neck.center
      = (R.static b).neck.chart ⟨((R.static b).neck.sphereMark, 0), _⟩ :=
        (R.static b).neck.marked.symm
    _ = (R.neck b.1.1).chart ⟨((R.static b).neck.sphereMark,
          (if b.1.2 then (1 : ℝ) else -1) * (1 + 0)), _⟩ :=
        R.recenter_chart b _ (R.recenter_in_buffer b _)
    _ = (R.neck b.1.1).chart ⟨((R.static b).neck.sphereMark, if b.1.2 then (1 : ℝ) else -1),
          R.tube_in_buffer b.1.1 ((R.static b).neck.sphereMark, ⟨_, sign_mem_Icc b.1.2⟩)⟩ :=
        congrArg _ (Subtype.ext (by simp))
    _ = _ := Subtype.ext (hR.symm.trans hQ)

theorem neck_scale_le_two_mul_static (R : GeometricCutoffRecord H i p)
    (Q : GeometricCutoffRecord H i q) (b : (H.event i).RetainedBoundaryIndex)
    (hδ : Q.delta b.1.1 ≤ 1 / 8646) :
    (Q.neck b.1.1).scale ≤ 2 * (R.static b).neck.scale := by
  have hk : 2 ≤ Q.order b.1.1 :=
    le_trans (by omega) ((le_max_left _ _).trans (Q.order_lower b.1.1))
  have hδpos := Q.delta_pos b.1.1
  have hinv : 1 ≤ (Q.delta b.1.1)⁻¹ := (one_le_inv₀ hδpos).2 (by linarith)
  have hx : (⟨((R.static b).neck.sphereMark, if b.1.2 then (1 : ℝ) else -1),
      Q.tube_in_buffer b.1.1 ((R.static b).neck.sphereMark, ⟨_, sign_mem_Icc b.1.2⟩)⟩ :
        Neck.StaticCap.neckBuffer (Q.delta b.1.1)) ∈ Neck.StaticCap.neckClosedTest (Q.delta b.1.1) := by
    change -(Q.delta b.1.1)⁻¹ ≤ (if b.1.2 then (1 : ℝ) else -1) ∧
      (if b.1.2 then (1 : ℝ) else -1) ≤ (Q.delta b.1.1)⁻¹
    cases b.1.2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith
  have hlow := (Q.neck b.1.1).scalar_lower hk hδ hx
  have hchart := (Q.neck b.1.1).metricScalarAt_chart
    ⟨((R.static b).neck.sphereMark, if b.1.2 then (1 : ℝ) else -1),
      Q.tube_in_buffer b.1.1 ((R.static b).neck.sphereMark, ⟨_, sign_mem_Icc b.1.2⟩)⟩
  rw [metricScalarAt_scaleMetric, ← static_neck_center_eq R Q b,
    ← (R.static b).neck.scale_scalar] at hchart
  have hpos := (Q.neck b.1.1).scale_pos
  have hS : (R.static b).neck.scale =
      (Q.neck b.1.1).scale * ((Q.neck b.1.1).scale⁻¹ * (R.static b).neck.scale) := by
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  rw [hchart] at hS
  nlinarith

end SameCap

theorem compatibleCapsSupply_of_eventDelta {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} (records : CutoffRecords F q)
    (hδ : ∀ n (i : Fin (F.tower.history n).eventCount),
      q.delta ((F.tower.history n).time i.succ) ≤ 1 / 8646) :
    CompatibleCapsSupply F q records := by
  refine ⟨2, two_pos, fun s p j R b _ _ _ _ _ => ?_⟩
  let k := sliceStageR F s
  let i : Fin (F.tower.history (sliceIndexR F s)).eventCount :=
    Fin.castLE (Nat.le_of_lt_succ k.isLt) j
  refine ⟨sliceIndexR F s, i, b, rfl, ?_⟩
  have hQ := neck_scale_le_two_mul_static R
    ((F.tower.history (sliceIndexR F s)).geometricCutoffRecordOfPrefix k (i := j)
      (records _ i)) b (((records _ i).delta_le b.1.1).trans (hδ _ i))
  exact ((records _ i).scale_eq b.1.1).symm.trans_le hQ

theorem compatibleCapsSupply_of_astra {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters} (records : CutoffRecords F q)
    (hδanti : AntitoneOn q.delta (Ici 0)) (hδ0 : q.delta 0 ≤ 1 / 8646) :
    CompatibleCapsSupply F q records :=
  compatibleCapsSupply_of_eventDelta records fun n i =>
    (hδanti (Set.mem_Ici.2 le_rfl) ((F.tower.history n).toHistory.time_nonneg i.succ)
      ((F.tower.history n).toHistory.time_nonneg i.succ)).trans hδ0

theorem enhancedConclusion_of_chain_compatible {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε = C.epsilon ∧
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
        q.delta 0 ≤ 1 / 8646 ∧ FrontierCollarSupply F q) :
    enhancedSurgeryExistence P g := by
  obtain ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, hδ0, h20⟩ := hext
  exact a12Enhanced_of_chain hP3 hprof ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4,
    h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    compatibleCapsSupply_of_astra records h7 hδ0, h20⟩

theorem enhanced_surgery_full_existence_of_chain_with_delta_le {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    (hP3 : CollarWindowSupply.{u} pBase)
    (hprof : ModelConstraintsSupply pBase εProf.{u})
    (hext : ∃ S : DifferentialGeometry.RicciFlow.LongTime.History.PreparedSpatialChain pBase C P g,
      ∃ (F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g) (q : CutoffParameters) (κ : ℝ → ℝ)
        (records : CutoffRecords F q) (ε C1 C2 : ℝ),
        F.tower = S.tower ∧ ε = C.epsilon ∧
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
        q.delta 0 ≤ 1 / 8646 ∧ FrontierCollarSupplyFull F q) :
    enhancedSurgeryFullExistence P g := by
  obtain ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h13, h14, h15, h16, h17, h18, hδ0, h20⟩ := hext
  exact enhanced_surgery_full_existence_of_chain hP3 hprof ⟨S, F, q, κ, records, ε, C1, C2, h1, h2, h3,
    h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    compatibleCapsSupply_of_astra records h7 hδ0, h20⟩

end DifferentialGeometry.RicciFlow.LongTime
