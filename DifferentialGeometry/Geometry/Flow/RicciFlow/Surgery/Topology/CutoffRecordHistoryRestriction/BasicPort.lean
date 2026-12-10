module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.SurgeryEventControl
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CanonicalNeighborhoodInduction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingRoom
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefixTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreTowerInduction

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric DifferentialGeometry.Analysis.Integration.Measure.Riemannian
open scoped Manifold ENNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

namespace RetainedCoreHistory
variable (H : RetainedCoreHistory.{u})

def restrictIncomingBackwardNeck
    (a : Icc (0 : ℝ) H.horizon) {i : Fin (H.restrict a).eventCount}
    {δ r : ℝ} {m : ℕ}
    {neck : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck ((H.restrict a).toHistory.event i).terminal.metric δ m}
    (N : IncomingBackwardNeck (H.prefixAt (H.toHistory.activeStage a)).toHistory i neck r) :
    IncomingBackwardNeck (H.restrict a).toHistory i neck r := by
  cases N
  constructor <;> assumption

def restrictRecords (a : Icc (0 : ℝ) H.horizon) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p) :
    ∀ i : Fin (H.restrict a).eventCount, GeometricCutoffRecord (H.restrict a).toHistory i p :=
  fun i => { H.prefixRecords (H.toHistory.activeStage a) records i with
    backward := fun α => H.restrictIncomingBackwardNeck a
      ((H.prefixRecords (H.toHistory.activeStage a) records i).backward α) }

theorem restrictRecords_preserves (a : Icc (0 : ℝ) H.horizon) {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (i : Fin (H.restrict a).eventCount) :
    let j := Fin.castLE (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt) i
    HEq (H.restrictRecords a records i).nominalRadius (records j).nominalRadius ∧
      HEq (H.restrictRecords a records i).delta (records j).delta ∧
      HEq (H.restrictRecords a records i).order (records j).order ∧
      HEq (H.restrictRecords a records i).neck (records j).neck ∧
      HEq (H.restrictRecords a records i).static (records j).static :=
  ⟨HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

theorem canonicalWindows_restrictRecords (a : Icc (0 : ℝ) H.horizon)
    {p : CutoffParameters}
    (records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p)
    (hwin : ∀ i b, ((records i).static b).hasCanonicalWindow) :
    ∀ i b, ((H.restrictRecords a records i).static b).hasCanonicalWindow :=
  fun i b => hwin (Fin.castLE (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt) i) b

theorem isCanonicalCutoffRecordFamily_restrict (a : Icc (0 : ℝ) H.horizon)
    {p₀ p : CutoffParameters} {δ₀ ρ₀ : ℝ}
    {records : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i p}
    (hrec : H.IsCanonicalCutoffRecordFamily p₀ δ₀ ρ₀ records) :
    (H.restrict a).IsCanonicalCutoffRecordFamily p₀ δ₀ ρ₀ (H.restrictRecords a records) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hrec
  exact ⟨h1, h2, h3, h4, h5, H.canonicalWindows_restrictRecords a records h6,
    fun i => h7 (Fin.castLE (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt) i),
    fun i => h8 (Fin.castLE (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt) i)⟩

private theorem volume_ball_ge_of_noncollapsedBefore {κ ρ t₀ : ℝ} (hH : H.NoncollapsedBefore κ ρ t₀)
    (τ : Icc (0 : ℝ) H.toHistory.horizon) (hτ : (τ : ℝ) ≤ t₀)
    (last : Fin (H.eventCount + 1)) (hlast : H.toHistory.activeStage τ = last)
    (p : (H.stage last).Carrier) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (a : Icc (0 : ℝ) H.toHistory.horizon) (hat : a ≤ τ) (ha : (a : ℝ) = (τ : ℝ) - r ^ 2)
    (first : Fin (H.eventCount + 1)) (hfirst : first ≤ H.toHistory.activeStage a)
    (hf : first ≤ last)
    (htrace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric last τ) p r,
      ∃ B : BackwardPointTrace H.toHistory first last hf x,
        (∀ (v : Icc (0 : ℝ) H.toHistory.horizon) (hav : a ≤ v) (hvt : v ≤ τ),
          r ^ 4 * normSq0S (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
            (B.point (H.toHistory.activeStage v) (hfirst.trans (H.toHistory.activeStage_mono hav))
              ((H.toHistory.activeStage_mono hvt).trans hlast.le)) 4
            (metricRm04At (H.toHistory.stageMetric (H.toHistory.activeStage v) v)
              (B.point (H.toHistory.activeStage v)
                (hfirst.trans (H.toHistory.activeStage_mono hav))
                ((H.toHistory.activeStage_mono hvt).trans hlast.le))) ≤ 1) ∧
        ∀ (i : Fin H.eventCount) (hi : H.toHistory.activeStage a ≤ i.castSucc)
          (hil : i.succ ≤ last),
          let y : (H.toHistory.event i).incoming.terminalRegularOpen :=
            ⟨B.point i.castSucc (hfirst.trans hi) (i.castSucc_lt_succ.le.trans hil),
              (B.crossing i (hfirst.trans hi) hil).mem_terminalRegularRegion
                (H.toHistory.event i)⟩;
          r ^ 4 * normSq0S (H.toHistory.event i).terminal.metric y 4
            (metricRm04At (H.toHistory.event i).terminal.metric y) ≤ 1) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
      riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.stage last).Carrier
        (H.toHistory.stageMetric last τ)
        (riemannianBallOf (H.toHistory.stageMetric last τ) p r) := by
  subst hlast
  refine hH τ p r hτ hrρ ⟨hr, a, hat, ha, fun x hx => ?_⟩
  obtain ⟨B, hobs, hseam⟩ := htrace x hx
  exact ⟨B.restrictFirst hfirst (H.toHistory.activeStage_mono hat), hobs,
    fun i hi hil => hseam i hi hil⟩

theorem noncollapsedBefore_restrict (a : Icc (0 : ℝ) H.horizon) {κ ρ t₀ : ℝ}
    (hH : H.NoncollapsedBefore κ ρ t₀) (ha : (a : ℝ) ≤ t₀) :
    (H.restrict a).NoncollapsedBefore κ ρ a := by
  let L := H.restrict a
  let cast : Fin (L.eventCount + 1) → Fin (H.eventCount + 1) :=
    Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt))
  have hmetric (v : Icc (0 : ℝ) L.horizon) :
      L.toHistory.stageMetric (L.toHistory.activeStage v) v =
        H.toHistory.stageMetric (cast (L.toHistory.activeStage v)) v :=
    eq_of_heq (H.toHistory.restrict_stageMetric a _ v (L.toHistory.activeStage_mem v))
  intro τ p r hτ hr hball
  obtain ⟨hr0, b, hbt, hb, htr⟩ := hball
  let τ' : Icc (0 : ℝ) H.horizon := ⟨τ, τ.2.1, τ.2.2.trans a.2.2⟩
  let b' : Icc (0 : ℝ) H.horizon := ⟨b, b.2.1, b.2.2.trans a.2.2⟩
  have hAτ : cast (L.toHistory.activeStage τ) = H.toHistory.activeStage τ' :=
    H.toHistory.restrict_activeStage a τ
  have hAb : cast (L.toHistory.activeStage b) = H.toHistory.activeStage b' :=
    H.toHistory.restrict_activeStage a b
  have hkb := L.toHistory.activeStage_mono hbt
  rw [hmetric]
  refine DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory.volume_ball_ge_of_noncollapsedBefore H hH τ' (hτ.trans ha)
    (cast (L.toHistory.activeStage τ)) hAτ.symm p hr0 hr b'
    hbt hb (cast (L.toHistory.activeStage b)) hAb.le
    (Fin.le_def.mpr (Fin.le_def.mp hkb)) ?_
  intro x hx
  have hx' : x ∈ riemannianBallOf
      (L.toHistory.stageMetric (L.toHistory.activeStage τ) τ) p r := by
    rw [hmetric]
    exact hx
  obtain ⟨A, hA1, hA2⟩ := htr x hx'
  refine ⟨H.backwardPointTraceOfPrefix (H.toHistory.activeStage a)
    ⟨A.point, A.endpoint_eq, A.crossing⟩, ?_, ?_⟩
  · intro v hbv hvt
    have hva : (v : ℝ) ≤ (a : ℝ) := (show (v : ℝ) ≤ τ from hvt).trans τ.2.2
    let vL : Icc (0 : ℝ) L.horizon := ⟨v, v.2.1, hva⟩
    have hAv : cast (L.toHistory.activeStage vL) = H.toHistory.activeStage v :=
      H.toHistory.restrict_activeStage a vL
    have hbv' : b ≤ vL := show (b : ℝ) ≤ v from hbv
    have hvt' : vL ≤ τ := show (v : ℝ) ≤ τ from hvt
    have h := hA1 vL hbv' hvt'
    rw [hmetric] at h
    rw [← BackwardPointTrace.rmNormSq_eq_of_stage_eq
      (H.backwardPointTraceOfPrefix (H.toHistory.activeStage a)
        ⟨A.point, A.endpoint_eq, A.crossing⟩)
      (j := cast (L.toHistory.activeStage vL))
      (k := H.toHistory.activeStage v) hAv
      (Fin.le_def.mpr (Fin.le_def.mp (L.toHistory.activeStage_mono hbv')))
      (Fin.le_def.mpr (Fin.le_def.mp (L.toHistory.activeStage_mono hvt'))) _ _ v]
    exact h
  · intro i hi hil
    have hil' : i.val + 1 ≤ (L.toHistory.activeStage τ).val := Fin.le_def.mp hil
    have hk : (L.toHistory.activeStage τ).val < L.eventCount + 1 :=
      (L.toHistory.activeStage τ).isLt
    have hi' : (L.toHistory.activeStage b).val ≤ i.val :=
      (Fin.le_def.mp hAb.le).trans (Fin.le_def.mp hi)
    have hindex : i.val < L.eventCount :=
      Nat.lt_of_succ_le (hil'.trans (Nat.le_of_lt_succ hk))
    have h := hA2 ⟨i.val, hindex⟩ (Fin.le_def.mpr hi') (Fin.le_def.mpr hil')
    exact h

end RetainedCoreHistory

theorem InitialIdentification.IsPrefixOf.restrict_right
    {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {g : P.Metric} {H J : EventData.ObservedHistory.{u}}
    {IH : InitialIdentification P g H} {IJ : InitialIdentification P g J}
    (h : IH.IsPrefixOf IJ) (a : Icc (0 : ℝ) J.horizon) (ha : H.horizon ≤ (a : ℝ)) :
    IH.IsPrefixOf (IJ.restrict a) :=
  ⟨EventData.ObservedHistory.IsPrefixOf.restrict_prefix h.1 (t := a) ha, h.2⟩

theorem RetainedCoreHistory.restrictRecords_preserves_old
    {H J : RetainedCoreHistory.{u}} {pH pJ : CutoffParameters}
    (old : ∀ i : Fin H.eventCount, GeometricCutoffRecord H.toHistory i pH)
    (records : ∀ i : Fin J.eventCount, GeometricCutoffRecord J.toHistory i pJ)
    (hp : H.toHistory.IsPrefixOf J.toHistory) (hn : H.eventCount ≤ J.eventCount)
    (hOld : ∀ i : Fin H.eventCount,
      HEq (records (i.castLE hn)).nominalRadius (old i).nominalRadius ∧
      HEq (records (i.castLE hn)).delta (old i).delta ∧
      HEq (records (i.castLE hn)).order (old i).order ∧
      HEq (records (i.castLE hn)).neck (old i).neck ∧
      HEq (records (i.castLE hn)).static (old i).static)
    (a : Icc (0 : ℝ) J.horizon) (ha : H.horizon ≤ (a : ℝ)) :
    ∃ hn' : H.eventCount ≤ (J.restrict a).eventCount,
      ∀ i : Fin H.eventCount,
        HEq (J.restrictRecords a records (i.castLE hn')).nominalRadius (old i).nominalRadius ∧
        HEq (J.restrictRecords a records (i.castLE hn')).delta (old i).delta ∧
        HEq (J.restrictRecords a records (i.castLE hn')).order (old i).order ∧
        HEq (J.restrictRecords a records (i.castLE hn')).neck (old i).neck ∧
        HEq (J.restrictRecords a records (i.castLE hn')).static (old i).static := by
  let L := (J.restrict a).toHistory
  have hpL : H.toHistory.IsPrefixOf L := EventData.ObservedHistory.IsPrefixOf.restrict_prefix hp (t := a) ha
  have hn' : H.eventCount ≤ L.eventCount := by
    calc
      H.eventCount = (L.restrict ⟨H.horizon, H.horizon_nonneg, hpL.horizon_le⟩).eventCount :=
        hpL.presentation.count_eq.symm
      _ ≤ L.eventCount := Nat.le_of_lt_succ
        (L.activeStage ⟨H.horizon, H.horizon_nonneg, hpL.horizon_le⟩).isLt
  refine ⟨hn', ?_⟩
  intro i
  have hr := J.restrictRecords_preserves a records (i.castLE hn')
  have ho := hOld i
  exact ⟨hr.1.trans ho.1, hr.2.1.trans ho.2.1, hr.2.2.1.trans ho.2.2.1,
    hr.2.2.2.1.trans ho.2.2.2.1, hr.2.2.2.2.trans ho.2.2.2.2⟩

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery
open DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

theorem history_control_restrict {H : RetainedCoreHistory.{u}}
    (hH : HistoryEventControl H) (a : Icc (0 : ℝ) H.horizon) :
    HistoryEventControl (H.restrict a) := by
  intro i
  exact event_control_transport
    (EventData.ObservedHistory.restrict_stage_apply H.toHistory a i.castSucc).symm
    (EventData.ObservedHistory.restrict_stage_apply H.toHistory a i.succ).symm
    (EventData.ObservedHistory.restrict_time_apply H.toHistory a i.castSucc).symm
    (EventData.ObservedHistory.restrict_time_apply H.toHistory a i.succ).symm
    (H.coreEvent (Fin.castLE (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt) i))
    (hH (Fin.castLE (Nat.le_of_lt_succ (H.toHistory.activeStage a).isLt) i))

end DifferentialGeometry.RicciFlow.Surgery
