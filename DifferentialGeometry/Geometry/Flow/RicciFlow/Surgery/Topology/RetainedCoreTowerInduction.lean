module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryHorizonExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.MasterFlowCompatibility
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryExtendAt
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefixTransport
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.RetainedCoreHistoryPrefixTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TowerInductionStep

@[expose] public section

section RetainedCoreHistoryExtendAtBeforeSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

theorem stageMetric_activeStage_extendHorizon_eq (H : RetainedCoreHistory.{u}) {T₁ T₂ : ℝ}
    (hT₁ : H.horizon ≤ T₁) (hT₂ : H.horizon ≤ T₂)
    (S₁ : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T₁)
    (S₂ : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T₂)
    (hS₁ : S₁.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hS₂ : S₂.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hagree : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) (min T₁ T₂),
      S₁.flow.metric τ = S₂.flow.metric τ)
    (v : Icc (0 : ℝ) (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.horizon) (hv : (v : ℝ) ≤ T₂) :
    (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.stageMetric
        ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage v) v =
      (H.extendHorizon T₂ hT₂ S₂ hS₂).toHistory.stageMetric
        ((H.extendHorizon T₂ hT₂ S₂ hS₂).toHistory.activeStage ⟨v, v.2.1, hv⟩) v := by
  have hlow := (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage_time_le v
  change (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.stageMetric
      ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage v) v =
    (H.extendHorizon T₂ hT₂ S₂ hS₂).toHistory.stageMetric
      ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage v) v
  generalize (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage v = k at hlow ⊢
  cases k using Fin.lastCases with
  | last =>
    exact (H.stageMetric_extendHorizon_last_of_mem_Icc hT₁ S₁ hS₁ ⟨hlow, v.2.2⟩).trans
      ((hagree v ⟨hlow, le_min v.2.2 hv⟩).trans
        (H.stageMetric_extendHorizon_last_of_mem_Icc hT₂ S₂ hS₂ ⟨hlow, hv⟩).symm)
  | cast i =>
    unfold EventData.ObservedHistory.stageMetric
    erw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    rfl

theorem isParabolicallyRmControlledBall_extendHorizon_of_agree (H : RetainedCoreHistory.{u})
    {T₁ T₂ : ℝ} (hT₁ : H.horizon ≤ T₁) (hT₂ : H.horizon ≤ T₂)
    (S₁ : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T₁)
    (S₂ : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T₂)
    (hS₁ : S₁.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hS₂ : S₂.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hagree : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) (min T₁ T₂),
      S₁.flow.metric τ = S₂.flow.metric τ)
    (v : Icc (0 : ℝ) (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.horizon) (hv : (v : ℝ) ≤ T₂)
    (p : ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.stageAt v).Carrier) (r : ℝ)
    (hball : (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.isParabolicallyRmControlledBall v p r) :
    (H.extendHorizon T₂ hT₂ S₂ hS₂).toHistory.isParabolicallyRmControlledBall ⟨v, v.2.1, hv⟩ p
      r := by
  obtain ⟨hr, a, hat, ha, htrace⟩ := hball
  have hav : (a : ℝ) ≤ T₂ := (show (a : ℝ) ≤ v from hat).trans hv
  refine ⟨hr, ⟨a, a.2.1, hav⟩, hat, ha, fun x hx => ?_⟩
  have hx' : x ∈ riemannianBallOf ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.stageMetric
      ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage v) v) p r := by
    rw [stageMetric_activeStage_extendHorizon_eq H hT₁ hT₂ S₁ S₂ hS₁ hS₂ hagree v hv]
    exact hx
  obtain ⟨A, hA1, hA2⟩ := htrace x hx'
  refine ⟨⟨A.point, A.endpoint_eq, A.crossing⟩, fun s has hst => ?_, hA2⟩
  have hsT : (s : ℝ) ≤ T₁ := (show (s : ℝ) ≤ v from hst).trans v.2.2
  have e := stageMetric_activeStage_extendHorizon_eq H hT₁ hT₂ S₁ S₂ hS₁ hS₂ hagree
    ⟨s, s.2.1, hsT⟩ s.2.2
  have h2 : r ^ 4 * normSq0S ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.stageMetric
      ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage ⟨s, s.2.1, hsT⟩)
        ((⟨s, s.2.1, hsT⟩ : Icc (0 : ℝ) (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.horizon) : ℝ))
      (A.point ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage ⟨s, s.2.1, hsT⟩)
        ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage_mono has)
        ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage_mono hst)) 4
      (metricRm04At ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.stageMetric
        ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage ⟨s, s.2.1, hsT⟩)
          ((⟨s, s.2.1, hsT⟩ : Icc (0 : ℝ) (H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.horizon) : ℝ))
        (A.point ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage ⟨s, s.2.1, hsT⟩)
          ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage_mono has)
          ((H.extendHorizon T₁ hT₁ S₁ hS₁).toHistory.activeStage_mono hst))) ≤ 1 :=
    hA1 ⟨s, s.2.1, hsT⟩ has hst
  rw [e] at h2
  exact h2

theorem isParabolicallyRmControlledBall_of_extendHorizon (H : RetainedCoreHistory.{u})
    {T' : ℝ} (hT' : H.horizon ≤ T')
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T')
    (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
      S.flow.metric τ = H.toHistory.stageMetric (Fin.last H.eventCount) τ)
    (t : Icc (0 : ℝ) H.horizon) (p : (H.toHistory.stageAt t).Carrier) (r : ℝ)
    (hball : (H.extendHorizon T' hT' S hS).toHistory.isParabolicallyRmControlledBall
      ⟨t.1, t.2.1, t.2.2.trans hT'⟩ p r) :
    H.toHistory.isParabolicallyRmControlledBall t p r := by
  obtain ⟨hr, a, hat, ha, htrace⟩ := hball
  refine ⟨hr, ⟨a.1, a.2.1, (show (a : ℝ) ≤ t from hat).trans t.2.2⟩, hat, ha, fun x hx => ?_⟩
  have hx' : x ∈ riemannianBallOf ((H.extendHorizon T' hT' S hS).toHistory.stageMetric
      (H.toHistory.activeStage t) t) p r := by
    rw [H.stageMetric_extendHorizon hT' S hS hagree _ (H.toHistory.activeStage_mem t)]
    exact hx
  obtain ⟨A, hA1, hA2⟩ := htrace x hx'
  refine ⟨⟨A.point, A.endpoint_eq, A.crossing⟩, fun s has hst => ?_, hA2⟩
  have h1 := hA1 ⟨s.1, s.2.1, s.2.2.trans hT'⟩ has hst
  have e := H.stageMetric_extendHorizon hT' S hS hagree _ (H.toHistory.activeStage_mem s)
  have h2 : r ^ 4 * normSq0S ((H.extendHorizon T' hT' S hS).toHistory.stageMetric
      (H.toHistory.activeStage s) s)
      (A.point (H.toHistory.activeStage s) (H.toHistory.activeStage_mono has)
        (H.toHistory.activeStage_mono hst)) 4
      (metricRm04At ((H.extendHorizon T' hT' S hS).toHistory.stageMetric
        (H.toHistory.activeStage s) s)
        (A.point (H.toHistory.activeStage s) (H.toHistory.activeStage_mono has)
          (H.toHistory.activeStage_mono hst))) ≤ 1 := h1
  rw [e] at h2
  exact h2

theorem volume_ge_extendAt_of_terminalNoncollapsedBefore (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s) {κ ρ t₀ : ℝ}
    (hH : H.NoncollapsedBefore κ ρ (H.time (Fin.last H.eventCount)))
    (hnc : H.TerminalNoncollapsedBefore hend G hG κ ρ t₀)
    (v : Icc (0 : ℝ) (H.extendAt hend G hG hat hts).toHistory.horizon)
    (p : ((H.extendAt hend G hG hat hts).toHistory.stageAt v).Carrier) (r : ℝ)
    (hv : (v : ℝ) < t₀) (hr : r ≤ ρ)
    (hball : (H.extendAt hend G hG hat hts).toHistory.isParabolicallyRmControlledBall v p r) :
    ENNReal.ofReal κ * ENNReal.ofReal r ^ 3 ≤
      Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H.extendAt hend G hG hat hts).toHistory.stageAt v).Carrier
        ((H.extendAt hend G hG hat hts).toHistory.stageMetric
          ((H.extendAt hend G hG hat hts).toHistory.activeStage v) v)
        (riemannianBallOf ((H.extendAt hend G hG hat hts).toHistory.stageMetric
          ((H.extendAt hend G hG hat hts).toHistory.activeStage v) v) p r) := by
  have hT : H.horizon ≤ t := hend.ge.trans hat.le
  by_cases hva : (v : ℝ) ≤ H.horizon
  · have hagree : ∀ τ ∈ H.toHistory.stageDomain (Fin.last H.eventCount),
        (G.closedPrefix t hat hts).flow.metric τ =
          H.toHistory.stageMetric (Fin.last H.eventCount) τ := by
      intro τ hτ
      simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last, mem_Icc] at hτ
      have hτa : τ = H.time (Fin.last H.eventCount) := le_antisymm (hτ.2.trans hend.ge) hτ.1
      subst hτa
      exact hG.trans (EventData.ObservedHistory.stageMetric_last_of_le (H := H.toHistory)
        (h := le_of_eq hend.symm) (H.time (Fin.last H.eventCount))).symm
    let w : Icc (0 : ℝ) H.horizon := ⟨v, v.2.1, hva⟩
    have hballH := H.isParabolicallyRmControlledBall_of_extendHorizon hT
      (G.closedPrefix t hat hts) hG hagree w p r hball
    have h1 := hH w p r (hva.trans hend.ge) hr hballH
    have hmet := H.stageMetric_extendHorizon hT (G.closedPrefix t hat hts) hG hagree _
      (H.toHistory.activeStage_mem w)
    have hvol := congrArg (fun g => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((H.extendAt hend G hG hat hts).toHistory.stageAt v).Carrier g
      (riemannianBallOf g p r)) hmet
    exact le_of_le_of_eq h1 hvol.symm
  · have hva' : H.time (Fin.last H.eventCount) < v := by rw [hend]; exact lt_of_not_ge hva
    have hV : H.horizon ≤ (v : ℝ) := hend.ge.trans hva'.le
    have hvs : (v : ℝ) < s := v.2.2.trans_lt hts
    have hagree : ∀ τ ∈ Icc (H.time (Fin.last H.eventCount)) (min t v),
        (G.closedPrefix t hat hts).flow.metric τ =
          (G.closedPrefix v hva' hvs).flow.metric τ := fun _ _ => rfl
    have hball' := H.isParabolicallyRmControlledBall_extendHorizon_of_agree hT
      hV (G.closedPrefix t hat hts) (G.closedPrefix v hva' hvs) hG hG hagree v
      le_rfl p r hball
    have h1 := hnc v hva' hvs hv.le ⟨v, v.2.1, le_rfl⟩ p r le_rfl hr hball'
    have hmet := stageMetric_activeStage_extendHorizon_eq H hT hV
      (G.closedPrefix t hat hts) (G.closedPrefix v hva' hvs) hG hG hagree v le_rfl
    have hvol := congrArg (fun g => Analysis.Integration.Measure.Riemannian.riemannianVolumeMeasure DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((H.extendAt hend G hG hat hts).toHistory.stageAt v).Carrier g
      (riemannianBallOf g p r)) hmet
    exact le_of_le_of_eq h1 hvol.symm

theorem exists_spatialCanonicalWitness_extendAt_of_before (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s) {ε C1 C2 q t₀ : ℝ}
    (hslab : H.EventSlabsSpatiallyCanonical ε C1 C2 q (Fin.last H.eventCount))
    (hbefore : G.SpatiallyCanonicalBefore ε C1 C2 q t₀)
    (v : Icc (0 : ℝ) (H.extendAt hend G hG hat hts).toHistory.horizon) (hv : (v : ℝ) < t₀)
    (hvk : (H.extendAt hend G hG hat hts).toHistory.time
      ((H.extendAt hend G hG hat hts).toHistory.activeStage v) < v)
    (p : ((H.extendAt hend G hG hat hts).toHistory.stage
      ((H.extendAt hend G hG hat hts).toHistory.activeStage v)).Carrier)
    (hq : q < metricScalarAt ((H.extendAt hend G hG hat hts).toHistory.stageMetric
      ((H.extendAt hend G hG hat hts).toHistory.activeStage v) v) p) :
    ∃ W : DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.SpatialCanonicalWitness ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage v) v) ε C1 C2 p,
      W.capTubeHasNeckChart ε := by
  have hmem := (H.extendAt hend G hG hat hts).toHistory.activeStage_mem v
  revert p hq
  generalize (H.extendAt hend G hG hat hts).toHistory.activeStage v = k at hvk hmem ⊢
  intro p hq
  cases k using Fin.lastCases with
  | last =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] at hmem
    have hmet : (H.extendAt hend G hG hat hts).toHistory.stageMetric
        (Fin.last (H.extendAt hend G hG hat hts).toHistory.eventCount) v =
          G.flow.metric v :=
      H.stageMetric_extendHorizon_last_of_mem_Icc (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
        hmem
    rw [hmet] at hq ⊢
    exact hbefore p v ⟨hvk, hv⟩ hq
  | cast j =>
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply] at hq ⊢
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc, mem_Ico] at hmem
    exact hslab j (Fin.castSucc_lt_last j) p v ⟨hvk, hmem.2⟩ hq

theorem curvatureOperatorLowerBoundAt_extendAt_of_pinched (H : RetainedCoreHistory.{u})
    (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) {t : ℝ}
    (hat : H.time (Fin.last H.eventCount) < t) (hts : t < s) {phi : ℝ → ℝ}
    (hpinch : H.EventSlabsPinched phi)
    (hpG : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi)
    (v : Icc (0 : ℝ) (H.extendAt hend G hG hat hts).toHistory.horizon)
    (x : ((H.extendAt hend G hG hat hts).toHistory.stage
      ((H.extendAt hend G hG hat hts).toHistory.activeStage v)).Carrier) :
    curvatureOperatorLowerBoundAt ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage v) v) x
      (metricAlgebraicCurvatureTensorAt ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage v) v) x)
      (phi (metricScalarAt ((H.extendAt hend G hG hat hts).toHistory.stageMetric
        ((H.extendAt hend G hG hat hts).toHistory.activeStage v) v) x)) := by
  have hmem := (H.extendAt hend G hG hat hts).toHistory.activeStage_mem v
  revert x
  generalize (H.extendAt hend G hG hat hts).toHistory.activeStage v = k at hmem ⊢
  intro x
  cases k using Fin.lastCases with
  | last =>
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_last] at hmem
    have hmet : (H.extendAt hend G hG hat hts).toHistory.stageMetric
        (Fin.last (H.extendAt hend G hG hat hts).toHistory.eventCount) v =
          G.flow.metric v :=
      H.stageMetric_extendHorizon_last_of_mem_Icc (hend ▸ hat.le) (G.closedPrefix t hat hts) hG
        hmem
    rw [hmet]
    exact hpG v ⟨hmem.1, hmem.2.trans_lt hts⟩ x
  | cast j =>
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    simp only [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hmem
    exact hpinch j v hmem x

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end RetainedCoreHistoryExtendAtBeforeSource

section RetainedCoreHistoryPrefixInvariantsSource

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open scoped ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace RetainedCoreHistory

variable {P₀ : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} (H : RetainedCoreHistory.{u})

theorem inCutoffClass_prefixAt {g₀ : P₀.Metric} {B : ℝ} {p₀ : CutoffParameters}
    {δbound ρbound : ℝ} (hH : H.InCutoffClass g₀ B p₀ δbound ρbound)
    (k : Fin (H.eventCount + 1)) : (H.prefixAt k).InCutoffClass g₀ B p₀ δbound ρbound := by
  obtain ⟨⟨A⟩, -, hB, hrec, hΛ⟩ := hH
  have hc : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) (0 : Fin (k.val + 1)) = 0 :=
    Fin.ext (by simp)
  refine ⟨⟨InitialIdentification.ofStageZero A (congrArg H.stage hc)
    (congr_arg_heq H.initialMetric hc)⟩, rfl, ?_, ?_, hΛ⟩
  · exact ((H.time_strictMono.monotone (Fin.le_last k)).trans H.time_le_horizon).trans_lt hB
  · obtain ⟨p, records, hfam⟩ :=
      (H.hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀ δbound
        ρbound).mp hrec
    exact ((H.prefixAt k).hasCanonicalCutoffRecords_iff_exists_isCanonicalCutoffRecordFamily p₀
      δbound ρbound).mpr ⟨p, H.prefixRecords k records,
        H.isCanonicalCutoffRecordFamily_prefixAt k hfam⟩

theorem eventSlabsCanonical_prefixAt (k : Fin (H.eventCount + 1)) {ε C1 C2 q τmin : ℝ}
    (h : H.EventSlabsCanonical ε C1 C2 q τmin k) :
    (H.prefixAt k).EventSlabsCanonical ε C1 C2 q τmin (Fin.last _) :=
  fun i _ => h (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) (Fin.lt_def.mpr i.isLt)

theorem eventSlabsGradient_prefixAt (k : Fin (H.eventCount + 1)) {Cgrad : ℝ≥0} {q : ℝ}
    (h : H.EventSlabsGradient Cgrad q k) :
    (H.prefixAt k).EventSlabsGradient Cgrad q (Fin.last _) :=
  fun i _ => h (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) (Fin.lt_def.mpr i.isLt)

theorem eventSlabsSpatiallyCanonical_prefixAt (k : Fin (H.eventCount + 1)) {ε C1 C2 q : ℝ}
    (h : H.EventSlabsSpatiallyCanonical ε C1 C2 q k) :
    (H.prefixAt k).EventSlabsSpatiallyCanonical ε C1 C2 q (Fin.last _) :=
  fun i _ => h (Fin.castLE (Nat.le_of_lt_succ k.isLt) i) (Fin.lt_def.mpr i.isLt)

theorem prefixAt_activeStage_val (k : Fin (H.eventCount + 1))
    (τ : Icc (0 : ℝ) (H.prefixAt k).toHistory.horizon) (τ' : Icc (0 : ℝ) H.toHistory.horizon)
    (hττ : (τ : ℝ) = τ') :
    ((H.prefixAt k).toHistory.activeStage τ).val = (H.toHistory.activeStage τ').val := by
  have hk := (H.prefixAt k).toHistory.activeStage_time_le τ
  have h1 : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))
      ((H.prefixAt k).toHistory.activeStage τ) ≤ H.toHistory.activeStage τ' :=
    H.toHistory.le_activeStage τ' _ (by rw [← hττ]; exact hk)
  have hk'τ := H.toHistory.activeStage_time_le τ'
  have hτk : (τ : ℝ) ≤ H.time k := τ.2.2
  have hk'k : H.toHistory.activeStage τ' ≤ k := by
    refine H.time_strictMono.le_iff_le.mp ?_
    change H.time (H.toHistory.activeStage τ') ≤ H.time k
    have : (τ' : ℝ) ≤ H.time k := hττ ▸ hτk
    linarith
  have hk'v : (H.toHistory.activeStage τ').val ≤ k.val := Fin.le_def.mp hk'k
  have h2 : (⟨(H.toHistory.activeStage τ').val, by
      change (H.toHistory.activeStage τ').val < k.val + 1
      omega⟩ :
      Fin ((H.prefixAt k).toHistory.eventCount + 1)) ≤ (H.prefixAt k).toHistory.activeStage τ :=
    (H.prefixAt k).toHistory.le_activeStage τ _ (by
      change H.time (H.toHistory.activeStage τ') ≤ (τ : ℝ)
      rw [hττ]
      exact hk'τ)
  exact le_antisymm (Fin.le_def.mp h1) (Fin.le_def.mp h2)

theorem prefixAt_stageMetric_activeStage (k : Fin (H.eventCount + 1))
    (τ : Icc (0 : ℝ) (H.prefixAt k).toHistory.horizon) :
    (H.prefixAt k).toHistory.stageMetric ((H.prefixAt k).toHistory.activeStage τ) τ =
      H.toHistory.stageMetric (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))
        ((H.prefixAt k).toHistory.activeStage τ)) τ := by
  have hle := (H.prefixAt k).toHistory.activeStage_time_le τ
  generalize (H.prefixAt k).toHistory.activeStage τ = m at hle ⊢
  cases m using Fin.lastCases with
  | last =>
    have hτk : (τ : ℝ) ≤ H.time k := τ.2.2
    have heq : (τ : ℝ) = H.time (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt))
        (Fin.last (H.prefixAt k).toHistory.eventCount)) := le_antisymm hτk hle
    rw [EventData.ObservedHistory.stageMetric_last_of_le (H := (H.prefixAt k).toHistory) le_rfl, heq,
      _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.stageMetric_initial]
    rfl
  | cast i =>
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    change _ = H.toHistory.stageMetric (Fin.castLE (Nat.le_of_lt_succ k.isLt) i).castSucc τ
    rw [EventData.ObservedHistory.stageMetric_castSucc_apply]
    rfl

open DifferentialGeometry.RicciFlow.Surgery.Topology.RetainedCoreHistory (rm_bound_of_stage_eq volume_lower_bound_of_stage_index)

theorem noncollapsedBefore_prefixAt (k : Fin (H.eventCount + 1)) {κ ρ t : ℝ}
    (h : H.NoncollapsedBefore κ ρ t) (ht : H.time k ≤ t) :
    (H.prefixAt k).NoncollapsedBefore κ ρ (H.time k) := by
  have hTH : H.time k ≤ H.horizon :=
    (H.time_strictMono.monotone (Fin.le_last k)).trans H.time_le_horizon
  have hcast : k.val + 1 ≤ H.eventCount + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)
  intro τ p r hτ hr hball
  obtain ⟨hr0, a, hat, ha, htr⟩ := hball
  let τ' : Icc (0 : ℝ) H.toHistory.horizon := ⟨τ, τ.2.1, τ.2.2.trans hTH⟩
  let a' : Icc (0 : ℝ) H.toHistory.horizon := ⟨a, a.2.1, a.2.2.trans hTH⟩
  have hAτ := H.prefixAt_activeStage_val k τ τ' rfl
  have hAa := H.prefixAt_activeStage_val k a a' rfl
  have hka := (H.prefixAt k).toHistory.activeStage_mono hat
  rw [H.prefixAt_stageMetric_activeStage k τ]
  refine volume_lower_bound_of_stage_index H h τ' (hτ.trans ht)
    (Fin.castLE hcast ((H.prefixAt k).toHistory.activeStage τ)) (Fin.ext hAτ.symm) p hr0 hr a'
    hat ha (Fin.castLE hcast ((H.prefixAt k).toHistory.activeStage a))
    (Fin.le_def.mpr (le_of_eq hAa)) (Fin.le_def.mpr (Fin.le_def.mp hka)) ?_
  intro x hx
  have hx' : x ∈ riemannianBallOf ((H.prefixAt k).toHistory.stageMetric
      ((H.prefixAt k).toHistory.activeStage τ) τ) p r := by
    rw [H.prefixAt_stageMetric_activeStage k τ]
    exact hx
  obtain ⟨A, hA1, hA2⟩ := htr x hx'
  refine ⟨H.backwardPointTraceOfPrefix k A, ?_, ?_⟩
  · intro v hav hvt
    have hvT : (v : ℝ) ≤ H.time k := (show (v : ℝ) ≤ τ from hvt).trans τ.2.2
    let vK : Icc (0 : ℝ) (H.prefixAt k).toHistory.horizon := ⟨v, v.2.1, hvT⟩
    have hAv := H.prefixAt_activeStage_val k vK v rfl
    have hav' : a ≤ vK := show (a : ℝ) ≤ v from hav
    have hvt' : vK ≤ τ := show (v : ℝ) ≤ τ from hvt
    have hA := hA1 vK hav' hvt'
    rw [H.prefixAt_stageMetric_activeStage k vK] at hA
    refine rm_bound_of_stage_eq _ (m' := Fin.castLE hcast
        ((H.prefixAt k).toHistory.activeStage vK))
      (m := H.toHistory.activeStage v) (Fin.ext hAv) _ _
      (Fin.le_def.mpr (Fin.le_def.mp
        ((H.prefixAt k).toHistory.activeStage_mono hav')))
      (Fin.le_def.mpr (Fin.le_def.mp
        ((H.prefixAt k).toHistory.activeStage_mono hvt'))) v r ?_
    exact hA
  · intro i hi hil
    have hil' : i.val + 1 ≤ ((H.prefixAt k).toHistory.activeStage τ).val := Fin.le_def.mp hil
    have hkj : ((H.prefixAt k).toHistory.activeStage τ).val < k.val + 1 :=
      ((H.prefixAt k).toHistory.activeStage τ).isLt
    have hi' : ((H.prefixAt k).toHistory.activeStage a).val ≤ i.val := by
      rw [hAa]
      exact Fin.le_def.mp hi
    exact hA2 ⟨i.val, by
        change i.val < k.val
        omega⟩ (Fin.le_def.mpr hi') (Fin.le_def.mpr hil')

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end RetainedCoreHistoryPrefixInvariantsSource

section RetainedCoreHistoryRestrictionSource

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.RicciFlow.Surgery.Topology
universe u

namespace RetainedCoreHistory

def restrict (H : RetainedCoreHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) : RetainedCoreHistory.{u} := by
  let K := H.toHistory.restrict t
  let k := H.toHistory.activeStage t
  have hk : k.val ≤ H.eventCount := Nat.le_of_lt_succ k.isLt
  let cast : Fin (k.val + 1) → Fin (H.eventCount + 1) :=
    Fin.castLE (Nat.add_le_add_right hk 1)
  refine {
    horizon := K.horizon
    horizon_nonneg := K.horizon_nonneg
    eventCount := K.eventCount
    time := K.time
    time_strictMono := K.time_strictMono
    time_zero := K.time_zero
    time_le_horizon := K.time_le_horizon
    stage := K.stage
    initialMetric := K.initialMetric
    coreEvent := fun i => ?_
    event_initial := ?_
    event_output := ?_
    finalSlab := K.finalSlab
    horizon_slab_initial_metric := K.final_initial }
  · let j : Fin H.eventCount := Fin.castLE (Nat.le_of_lt_succ k.isLt) i
    exact RetainedCoreEvent.transport
      (EventData.ObservedHistory.restrict_stage_apply H.toHistory t i.castSucc).symm
      (EventData.ObservedHistory.restrict_stage_apply H.toHistory t i.succ).symm
      (EventData.ObservedHistory.restrict_time_apply H.toHistory t i.castSucc).symm
      (EventData.ObservedHistory.restrict_time_apply H.toHistory t i.succ).symm
      (H.coreEvent j)
  · intro i
    let j : Fin H.eventCount := Fin.castLE (Nat.le_of_lt_succ k.isLt) i
    have hE := RetainedCoreEvent.transport_incoming_metric_heq
      (EventData.ObservedHistory.restrict_stage_apply H.toHistory t i.castSucc).symm
      (EventData.ObservedHistory.restrict_stage_apply H.toHistory t i.succ).symm
      (EventData.ObservedHistory.restrict_time_apply H.toHistory t i.castSucc).symm
      (EventData.ObservedHistory.restrict_time_apply H.toHistory t i.succ).symm
      (H.coreEvent j) (K.time i.castSucc)
    have htime : K.time i.castSucc = H.time j.castSucc := by
      exact EventData.ObservedHistory.restrict_time_apply H.toHistory t i.castSucc
    have hinit : HEq (K.initialMetric i.castSucc) (H.initialMetric j.castSucc) :=
      HEq.rfl
    exact eq_of_heq (hE.trans ((heq_of_eq (congrArg
      (fun s : ℝ => (H.coreEvent j).toMetricCutCapEvent.incoming.flow.metric s)
      htime)).trans ((heq_of_eq (H.event_initial j)).trans hinit.symm)))
  · intro i
    let j : Fin H.eventCount := Fin.castLE (Nat.le_of_lt_succ k.isLt) i
    have hE := RetainedCoreEvent.transport_outputMetric_heq
      (EventData.ObservedHistory.restrict_stage_apply H.toHistory t i.castSucc).symm
      (EventData.ObservedHistory.restrict_stage_apply H.toHistory t i.succ).symm
      (EventData.ObservedHistory.restrict_time_apply H.toHistory t i.castSucc).symm
      (EventData.ObservedHistory.restrict_time_apply H.toHistory t i.succ).symm
      (H.coreEvent j)
    have hout := H.event_output j
    have hmetric : HEq (K.initialMetric i.succ) (H.initialMetric j.succ) :=
      HEq.rfl
    exact eq_of_heq (hE.trans ((heq_of_eq hout).trans hmetric.symm))

@[simp] theorem restrict_toHistory (H : RetainedCoreHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) :
    (H.restrict t).toHistory = H.toHistory.restrict t := rfl

end RetainedCoreHistory
end DifferentialGeometry.RicciFlow.Surgery.Topology

end
end RetainedCoreHistoryRestrictionSource
