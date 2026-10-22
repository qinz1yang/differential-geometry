import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerBookkeeping
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HamiltonIveyPinching
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.SurgerySuppliesC11S
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Ch11.Outer.BlockStepDefsC11W

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem nonempty_initialIdentification_prefixAt_P6D {P₀ : OrientedThreeStage.{u}}
    {g₀ : P₀.Metric} (H : RetainedCoreHistory.{u}) (k : Fin (H.eventCount + 1))
    (h : Nonempty (InitialIdentification P₀ g₀ H.toHistory)) :
    Nonempty (InitialIdentification P₀ g₀ (H.prefixAt k).toHistory) := by
  obtain ⟨A⟩ := h
  have hc : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) (0 : Fin (k.val + 1)) = 0 :=
    Fin.ext (by simp)
  exact ⟨InitialIdentification.ofStageZero A (congrArg H.stage hc)
    (congr_arg_heq H.initialMetric hc)⟩

theorem exists_recordsK_of_hasCanonicalCutoffRecords_P6D {K : ℕ → RetainedCoreHistory.{u}}
    {p₀ : ℕ → CutoffParameters} {δb ρb : ℕ → ℝ}
    (h : ∀ n, (K n).hasCanonicalCutoffRecords (p₀ n) (δb n) (ρb n)) :
    ∃ (p : ℕ → CutoffParameters)
      (recordsK : ∀ n i, GeometricCutoffRecord (K n).toHistory i (p n)),
      ∀ n, (K n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (recordsK n) := by
  choose p recs hfam using fun n =>
    ((K n).hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily (p₀ n) (δb n)
      (ρb n)).mp (h n)
  exact ⟨p, recs, hfam⟩

theorem hscaleK_of_family_P6D {K : ℕ → RetainedCoreHistory.{u}} {p₀ p : ℕ → CutoffParameters}
    {δb ρb qcan : ℕ → ℝ} {recordsK : ∀ n i, GeometricCutoffRecord (K n).toHistory i (p n)}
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

theorem eventSlabsDerivative_mono_P6D {H : RetainedCoreHistory.{u}} {Ctime : ℝ≥0} {q q' : ℝ}
    {k : Fin (H.eventCount + 1)} (h : H.EventSlabsDerivative Ctime q k) (hq : q ≤ q') :
    H.EventSlabsDerivative Ctime q' k :=
  fun j hj y t ht hR => h j hj y t ht (hq.trans_lt hR)

theorem eventSlabsDerivative_of_stage_P6D (H : RetainedCoreHistory.{u}) {Ctime : ℝ≥0} {q : ℝ}
    (hstage : ∀ (i : Fin H.eventCount) (y : (H.stage i.castSucc).Carrier) (τ : ℝ),
      τ ∈ Ioo (H.time i.castSucc) (H.time i.succ) →
      q < metricScalarAt (H.toHistory.stageMetric i.castSucc τ) y →
      |derivWithin (fun v => metricScalarAt (H.toHistory.stageMetric i.castSucc v) y) (Iic τ) τ| ≤
        Ctime * metricScalarAt (H.toHistory.stageMetric i.castSucc τ) y ^ 2) :
    H.EventSlabsDerivative Ctime q (Fin.last H.eventCount) := by
  intro j _ y t ht hR
  have h := hstage j y t ht (by
    rw [ObservedHistory.stageMetric_castSucc_apply]
    exact hR)
  simp only [ObservedHistory.stageMetric_castSucc_apply] at h
  exact h

theorem eventSlabsDerivative_of_timeDerivativeControl_P6D {pBase : CutoffParameters}
    {C : DifferentialGeometry.RicciFlow.Surgery.ClosedBirthConstants} {P : OrientedThreeStage.{u}} {g : P.Metric} {m : ℕ}
    (X : DifferentialGeometry.RicciFlow.LongTime.BlockState_C11W pBase C P g m)
    (hX : DifferentialGeometry.RicciFlow.LongTime.TimeDerivativeControl_C11W X) {q : ℝ} (hq : (X.radius ^ 2)⁻¹ ≤ q) :
    X.history.EventSlabsDerivative C.Ctime q (Fin.last X.history.eventCount) := by
  refine eventSlabsDerivative_of_stage_P6D X.history fun i y τ hτ hR => ?_
  have hend : X.history.toHistory.stageEndTime i.castSucc = X.history.time i.succ := by
    rw [ObservedHistory.stageEndTime_castSucc]
  have hτ' : τ ∈ Ioo (X.history.time i.castSucc) (X.history.toHistory.stageEndTime i.castSucc) := by
    rw [hend]
    exact hτ
  exact hX i.castSucc y τ hτ' (hq.trans_lt hR)

theorem isCanonicalCutoffRecordFamily_of_chain_P6D {P : OrientedThreeStage.{u}} {g : P.Metric}
    {F : DifferentialGeometry.RicciFlow.Surgery.RawSurgery P g} {q : CutoffParameters}
    (records : DifferentialGeometry.RicciFlow.LongTime.CutoffRecords_C11S F q)
    (hwin : DifferentialGeometry.RicciFlow.LongTime.CanonicalWindowsSupply_C11S records)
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

theorem exists_params_P6D (Q : ℕ → ℝ) :
    ∃ qcan θcap D : ℕ → ℝ, (∀ n, qcan n = max ((n : ℝ) + 1) (Q n)) ∧
      (∀ n, θcap n = 1 - 1 / ((n : ℝ) + 2)) ∧ (∀ n, D n = (n : ℝ) + 1) ∧
      (∀ n : ℕ, (n : ℝ) + 1 ≤ qcan n) ∧ (∀ n, Q n ≤ qcan n) ∧
      (∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) ≤ θcap n) ∧ (∀ n : ℕ, (n : ℝ) + 1 ≤ D n) :=
  ⟨fun n => max ((n : ℝ) + 1) (Q n), fun n => 1 - 1 / ((n : ℝ) + 2), fun n => (n : ℝ) + 1,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => le_max_left _ _, fun _ => le_max_right _ _,
    fun _ => le_rfl, fun _ => le_rfl⟩

theorem exists_phi_eventSlabsPinched_P6D (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    ∃ phi : ℝ → ℝ, Perelman.AdmissiblePinchingFunction phi ∧
      ∀ (H : RetainedCoreHistory.{u}), Nonempty (InitialIdentification P₀ g₀ H.toHistory) →
      ∀ (p : CutoffParameters), (∀ i, GeometricCutoffRecord H.toHistory i p) →
      H.EventSlabsPinched phi := by
  obtain ⟨phi, hphi, h⟩ := Perelman.exists_admissiblePinchingFunction_for_identified_incomingSlabs
    P₀ g₀
  refine ⟨phi, hphi, fun H hA p records j => ?_⟩
  obtain ⟨A⟩ := hA
  exact h H.toHistory A p records j.castSucc (H.time j.succ) (H.toHistory.event j).incoming
    (H.event_initial j)

theorem exists_Kdata_P6D {P₀ : OrientedThreeStage.{u}} {g₀ : P₀.Metric}
    {K : ℕ → RetainedCoreHistory.{u}} (j : ∀ n, Fin (K n).eventCount)
    {p₀ : ℕ → CutoffParameters} {δb ρb qcan : ℕ → ℝ}
    (hinitK : ∀ n, Nonempty (InitialIdentification P₀ g₀ (K n).toHistory))
    (hcanon : ∀ n, (K n).hasCanonicalCutoffRecords (p₀ n) (δb n) (ρb n))
    (hΛδ : ∀ n, (p₀ n).recenterConstant * δb n ≤ 1 / 2)
    (hρ : ∀ n : ℕ, 0 < ρb n ∧ ((n : ℝ) + 1) * qcan n * (2 * ρb n ^ 2) ≤ 1) :
    ∃ (phi : ℝ → ℝ) (_ : Perelman.AdmissiblePinchingFunction phi) (p : ℕ → CutoffParameters)
      (recordsK : ∀ n i, GeometricCutoffRecord (K n).toHistory i (p n)),
      (∀ n, Nonempty (InitialIdentification P₀ g₀ ((K n).prefixAt (j n).castSucc).toHistory)) ∧
      (∀ n, (K n).IsCanonicalCutoffRecordFamily (p₀ n) (δb n) (ρb n) (recordsK n)) ∧
      (∀ (n : ℕ) i b, ((n : ℝ) + 1) * qcan n ≤ ((recordsK n i).static b).neck.scale) ∧
      (∀ n, (K n).EventSlabsPinched phi) := by
  obtain ⟨p, recordsK, hrecK⟩ :=
    RetainedCoreHistory.exists_recordsK_of_hasCanonicalCutoffRecords_P6D hcanon
  obtain ⟨phi, hphi, hP⟩ := exists_phi_eventSlabsPinched_P6D P₀ g₀
  exact ⟨phi, hphi, p, recordsK,
    fun n => RetainedCoreHistory.nonempty_initialIdentification_prefixAt_P6D (K n) _ (hinitK n),
    hrecK, RetainedCoreHistory.hscaleK_of_family_P6D hrecK hΛδ hρ,
    fun n => hP (K n) (hinitK n) (p n) (recordsK n)⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology
