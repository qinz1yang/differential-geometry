module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Outer.BlockState

public section

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.LongTime
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.nonempty_initialIdentification_prefixAt {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}}
    {g₀ : P₀.Metric} (H : Surgery.Topology.RetainedCoreHistory.{u}) (k : Fin (H.eventCount + 1))
    (h : Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory)) :
    Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ (H.prefixAt k).toHistory) := by
  obtain ⟨A⟩ := h
  have hc : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) (0 : Fin (k.val + 1)) = 0 :=
    Fin.ext (by simp)
  exact ⟨Surgery.Topology.InitialIdentification.ofStageZero A (congrArg H.stage hc)
    (_root_.congr_arg_heq H.initialMetric hc)⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.exists_recordsK_of_hasCanonicalCutoffRecords {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}}
    {p₀ : ℕ → Surgery.Topology.CutoffParameters} {δb ρb : ℕ → ℝ}
    (h : ∀ n, (K n).hasCanonicalCutoffRecords (p₀ n) (δb n) (ρb n)) :
    ∃ (p : ℕ → Surgery.Topology.CutoffParameters)
      (recordsK : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)),
      ∀ n, (K n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (recordsK n) := by
  choose p recs hfam using fun n =>
    ((K n).hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily (p₀ n) (δb n)
      (ρb n)).mp (h n)
  exact ⟨p, recs, hfam⟩

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.hscaleK_of_family {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} {p₀ p : ℕ → Surgery.Topology.CutoffParameters}
    {δb ρb qcan : ℕ → ℝ} {recordsK : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)}
    (hrecK : ∀ n, (K n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (recordsK n))
    (hΛδ : ∀ n, (p₀ n).recenterConstant * δb n ≤ 1 / 2)
    (hρ : ∀ n : ℕ, 0 < ρb n ∧ ((n : ℝ) + 1) * qcan n * (2 * ρb n ^ 2) ≤ 1) :
    ∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((recordsK n i).static b).neck.scale := by
  intro n i b
  have h := (hrecK n).inv_two_mul_sq_lt_static_scale (hΛδ n) i b
  have hx : 0 < 2 * ρb n ^ 2 := by have := (hρ n).1; positivity
  have h1 : ((n : ℝ) + 1) * qcan n ≤ (2 * ρb n ^ 2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hx]
    exact (hρ n).2
  exact h1.trans h.le

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.eventSlabsDerivative_of_stage (H : Surgery.Topology.RetainedCoreHistory.{u}) {Ctime : ℝ≥0} {q : ℝ}
    (hstage : ∀ (i : Fin H.eventCount) (y : (H.stage i.castSucc).Carrier) (τ : ℝ),
      τ ∈ Ioo (H.time i.castSucc) (H.time i.succ) →
      q < metricScalarAt (H.toHistory.stageMetric i.castSucc τ) y →
      |derivWithin (fun v => metricScalarAt (H.toHistory.stageMetric i.castSucc v) y) (Iic τ) τ| ≤
        Ctime * metricScalarAt (H.toHistory.stageMetric i.castSucc τ) y ^ 2) :
    H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) := by
  intro j _ y t ht hR
  have h := hstage j y t ht (by
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    exact hR)
  simp only [EventData.ObservedHistory.stageMetric_castSucc_apply] at h
  exact h

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.eventSlabsDerivative_of_timeDerivativeControl {pBase : Surgery.Topology.CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {m : ℕ}
    (X : DifferentialGeometry.RicciFlow.LongTime.BlockState pBase C P g m)
    (hX : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeControl X) {q : ℝ} (hq : (X.radius ^ 2)⁻¹ ≤ q) :
    X.history.EventSlabsDerivative C.Ctime q (Fin.last X.history.eventCount) := by
  refine Surgery.Topology.RetainedCoreHistory.eventSlabsDerivative_of_stage X.history fun i y τ hτ hR => ?_
  have hend : X.history.toHistory.stageEndTime i.castSucc = X.history.time i.succ := by
    rw [EventData.ObservedHistory.stageEndTime_castSucc]
  have hτ' : τ ∈ Ioo (X.history.time i.castSucc) (X.history.toHistory.stageEndTime i.castSucc) := by
    rw [hend]
    exact hτ
  exact hX i.castSucc y τ hτ' (hq.trans_lt hR)

theorem _root_.DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.isCanonicalCutoffRecordFamily_of_chain {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : Surgery.Topology.CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords F q)
    (hwin : DifferentialGeometry.RicciFlow.LongTime.CanonicalWindowsSupply records)
    (hδ : AntitoneOn q.delta (Ici 0)) (hρ : AntitoneOn q.neckRadius (Ici 0)) (n : ℕ) :
    (F.tower.history n).IsCanonicalCutoffRecordFamily q (q.delta 0) (q.neckRadius 0)
      (records n) := by
  have h0 : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, hwin n, fun i => ?_, fun i => ?_⟩
  · exact hδ h0 (mem_Ici.mpr ((F.tower.history n).toHistory.time_nonneg i.succ))
      ((F.tower.history n).toHistory.time_nonneg i.succ)
  · exact hρ h0 (mem_Ici.mpr ((F.tower.history n).toHistory.time_nonneg i.succ))
      ((F.tower.history n).toHistory.time_nonneg i.succ)

end RetainedCoreHistory

theorem exists_params (Q : ℕ → ℝ) :
    ∃ qcan θcap D : ℕ → ℝ, (∀ n, qcan n = max ((n : ℝ) + 1) (Q n)) ∧
      (∀ n, θcap n = 1 - 1 / ((n : ℝ) + 2)) ∧ (∀ n, D n = (n : ℝ) + 1) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n) ∧ (∀ n, Q n ≤ qcan n) ∧
      (∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ D n) :=
  ⟨fun n => max ((n : ℝ) + 1) (Q n), fun n => 1 - 1 / ((n : ℝ) + 2), fun n => (n : ℝ) + 1,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_max_left _ _, fun _ => le_max_right _ _,
    fun _ => le_rfl, fun _ => le_rfl⟩

theorem exists_phi_eventSlabsPinched (P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ phi : ℝ → ℝ, DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi ∧
      ∀ (H : Surgery.Topology.RetainedCoreHistory.{u}), Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ H.toHistory) →
      ∀ (p : Surgery.Topology.CutoffParameters), (∀ i, Surgery.Topology.GeometricCutoffRecord H.toHistory i p) →
      H.EventSlabsPinched phi := by
  obtain ⟨phi, hphi, h⟩ := Surgery.Topology.exists_admissiblePinchingFunction_for_identified_incomingSlabs
    P₀ g₀
  refine ⟨phi, hphi, fun H hA p records j => ?_⟩
  obtain ⟨A⟩ := hA
  exact h H.toHistory A p records j.castSucc (H.time j.succ) (H.toHistory.event j).incoming
    (H.event_initial j)

theorem exists_Kdata {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {K : ℕ → Surgery.Topology.RetainedCoreHistory.{u}} (j : ∀ n, Fin (K n).eventCount)
    {p₀ : ℕ → Surgery.Topology.CutoffParameters} {δb ρb qcan : ℕ → ℝ}
    (hinitK : ∀ n, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ (K n).toHistory))
    (hcanon : ∀ n, (K n).hasCanonicalCutoffRecords (p₀ n) (δb n) (ρb n))
    (hΛδ : ∀ n, (p₀ n).recenterConstant * δb n ≤ 1 / 2)
    (hρ : ∀ n : ℕ, 0 < ρb n ∧ ((n : ℝ) + 1) * qcan n * (2 * ρb n ^ 2) ≤ 1) :
    ∃ (phi : ℝ → ℝ) (_ : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi) (p : ℕ → Surgery.Topology.CutoffParameters)
      (recordsK : ∀ n i, Surgery.Topology.GeometricCutoffRecord (K n).toHistory i (p n)),
      (∀ n, Nonempty (Surgery.Topology.InitialIdentification P₀ g₀ ((K n).prefixAt (j n).castSucc).toHistory)) ∧
      (∀ n, (K n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (recordsK n)) ∧
      (∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((recordsK n i).static b).neck.scale) ∧
      (∀ n, (K n).EventSlabsPinched phi) := by
  obtain ⟨p, recordsK, hrecK⟩ :=
    Surgery.Topology.RetainedCoreHistory.exists_recordsK_of_hasCanonicalCutoffRecords hcanon
  obtain ⟨phi, hphi, hP⟩ := exists_phi_eventSlabsPinched P₀ g₀
  exact ⟨phi, hphi, p, recordsK,
    fun n => Surgery.Topology.RetainedCoreHistory.nonempty_initialIdentification_prefixAt (K n) _ (hinitK n),
    hrecK, Surgery.Topology.RetainedCoreHistory.hscaleK_of_family hrecK hΛδ hρ,
    fun n => hP (K n) (hinitK n) (p n) (recordsK n)⟩

end DifferentialGeometry.RicciFlow.LongTime
