module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.StrongNeckRestriction
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeck
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeckExtendHorizon
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeckPrefix
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoryStrongNeckPrefix
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set TopologicalSpace
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.RicciRestriction (metricScalarAt_restrictOpen)
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.HistoryStrongNeckFull (H : EventData.ObservedHistory.{u}) (k : Fin (H.eventCount + 1)) {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) (eps : ℝ) (y : (H.stage k).Carrier) (t : ℝ) :
    Prop :=
  ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ k) (hts : H.time first < s)
    (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first k hle)),
    H.time k ≤ t ∧ H.time first ≤ t - (G.flow.scalar t y)⁻¹ ∧
    (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ k),
      ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
        gflow τ = H.backwardSurvivorSlabMetric first k hle j hf hl τ) ∧
    (∀ τ ∈ Ico (H.time k) s,
      gflow τ = (G.flow.metric τ).restrictOpen (H.backwardSurvivorDomain first k hle)) ∧
    IsSolutionOn ({ metric := gflow } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s hts) ∧
    ∃ z : H.backwardSurvivorDomain first k hle, z.val = y ∧
      Nonempty (StrongNeck ({ metric := gflow } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s hts) eps z t)

variable {H : EventData.ObservedHistory.{u}} {k : Fin (H.eventCount + 1)} {s : ℝ}
  {G : (H.stage k).IncomingSlab (H.time k) s} {eps : ℝ} {y : (H.stage k).Carrier} {t : ℝ}

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.HistoryStrongNeckFull.mono_eps (h : H.HistoryStrongNeckFull k G eps y t)
    {eps' : ℝ} (heps : eps ≤ eps') (hsmall : eps' < 1 / 11) :
    H.HistoryStrongNeckFull k G eps' y t := by
  obtain ⟨first, hle, hts, gflow, htk, hfirst, hslab, hcur, hsol, z, hz, ⟨nk⟩⟩ := h
  exact ⟨first, hle, hts, gflow, htk, hfirst, hslab, hcur, hsol, z, hz,
    ⟨nk.mono heps hsmall⟩⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.HistoryStrongNeckFull.truncate (h : H.HistoryStrongNeckFull k G eps y t)
    {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ (first : Fin (H.eventCount + 1)) (hle : first ≤ k) (hts : H.time first < s)
      (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first k hle)),
      H.time first ≤ t - d * (G.flow.scalar t y)⁻¹ ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ k),
        ∀ τ ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow τ = H.backwardSurvivorSlabMetric first k hle j hf hl τ) ∧
      (∀ τ ∈ Ico (H.time k) s,
        gflow τ = (G.flow.metric τ).restrictOpen (H.backwardSurvivorDomain first k hle)) ∧
      IsSolutionOn ({ metric := gflow } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s hts) ∧
      ∃ z : H.backwardSurvivorDomain first k hle, z.val = y ∧
        Nonempty (TruncatedNeck ({ metric := gflow } :
          DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s hts) eps d z t) := by
  obtain ⟨first, hle, hts, gflow, htk, hfirst, hslab, hcur, hsol, z, hz, ⟨nk⟩⟩ := h
  have : SigmaCompactSpace (H.backwardSurvivorDomain first k hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorDomain first k hle).isOpen)
  have hR : 0 ≤ (({ metric := gflow } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)).scalar t z)⁻¹ :=
    inv_nonneg.mpr nk.Q_pos.le
  have hstart := nk.time_domain ⟨le_rfl, sub_le_self _ hR⟩
  have hend := nk.time_domain ⟨sub_le_self _ hR, le_rfl⟩
  have hreg : Ioo (t - (({ metric := gflow } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)).scalar t z)⁻¹) t ⊆
      (Analysis.TimeInterval.RealTimeInterval.closedOpen (H.time first) s hts).regular :=
    fun r hr => ⟨hstart.1.trans_lt hr.1, hr.2.trans hend.2⟩
  have hscal : (({ metric := gflow } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := H.backwardSurvivorDomain first k hle)).scalar t z) =
      G.flow.scalar t y := by
    change metricScalarAt (gflow t) z = metricScalarAt (G.flow.metric t) y
    rw [hcur t ⟨htk, hend.2⟩, metricScalarAt_restrictOpen, hz]
  have hRG : 0 ≤ (G.flow.scalar t y)⁻¹ := hscal ▸ hR
  refine ⟨first, hle, hts, gflow, hfirst.trans (sub_le_sub_left
      (mul_le_of_le_one_left hRG hd1.le) t), hslab, hcur, hsol, z, hz,
    ⟨TruncatedNeck.ofStrongNeck nk hd hd1.le fun b r hr w hw v =>
      nk.comparison_jet_differentiableWithinAt_of_lt_one hsol hd1 hreg b hr w hw v⟩⟩

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.HistoryStrongNeckFull.toHistoryStrongNeck
    (h : H.HistoryStrongNeckFull k G eps y t) : H.HistoryStrongNeck k G eps y t :=
  h.truncate (by norm_num) (by norm_num)

theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.historyStrongNeckFull_of_strongNeck (H : EventData.ObservedHistory.{u})
    (k : Fin (H.eventCount + 1)) {s : ℝ} (G : (H.stage k).IncomingSlab (H.time k) s)
    {eps : ℝ} {y : (H.stage k).Carrier} {t : ℝ} (nk : StrongNeck G.flow (DifferentialGeometry.Analysis.TimeInterval.RealTimeInterval.closedOpen _ _ G.lt) eps y t) :
    H.HistoryStrongNeckFull k G eps y t := by
  let U := H.backwardSurvivorDomain k k le_rfl
  have : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel U.isOpen)
  have hR : 0 ≤ (G.flow.scalar t y)⁻¹ := inv_nonneg.mpr nk.Q_pos.le
  have hstart := nk.time_domain ⟨le_rfl, sub_le_self _ hR⟩
  have hend := nk.time_domain ⟨sub_le_self _ hR, le_rfl⟩
  refine ⟨k, le_rfl, G.lt, fun τ => (G.flow.metric τ).restrictOpen U, hend.1, hstart.1,
    ?_, fun _ _ => rfl,
    DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.isSolutionOn_restrictOpen G.flow G.equation U,
    ⟨y, H.mem_backwardSurvivorDomain_self k y⟩, rfl,
    ⟨nk.restrictOpen (x := ⟨y, H.mem_backwardSurvivorDomain_self k y⟩) (fun _ => rfl)
      (fun p _ => H.mem_backwardSurvivorDomain_self k p)⟩⟩
  intro j hf hl
  exact absurd (hl.trans hf) (not_le.mpr j.castSucc_lt_succ)

private def _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.s16b_fullBody (K : EventData.ObservedHistory.{u}) (k : Fin (K.eventCount + 1)) {s : ℝ}
    (G : (K.stage k).IncomingSlab (K.time k) s) (eps : ℝ) (y : (K.stage k).Carrier) (t : ℝ)
    (first : Fin (K.eventCount + 1)) (O : Opens (K.stage k).Carrier)
    (f : ∀ (j : Fin K.eventCount), first ≤ j.castSucc → j.succ ≤ k →
      O → (K.event j).incoming.terminalRegularOpen)
    (hf : ∀ j hj hl, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j hj hl)) : Prop :=
  ∃ (hts : K.time first < s) (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel O),
    K.time k ≤ t ∧ K.time first ≤ t - (G.flow.scalar t y)⁻¹ ∧
    (∀ (j : Fin K.eventCount) (hj : first ≤ j.castSucc) (hl : j.succ ≤ k),
      ∀ τ ∈ Icc (K.time j.castSucc) (K.time j.succ),
        gflow τ = localPullMetric ((K.event j).terminal.extendedMetric τ) (f j hj hl)
          (hf j hj hl)) ∧
    (∀ τ ∈ Ico (K.time k) s, gflow τ = (G.flow.metric τ).restrictOpen O) ∧
    IsSolutionOn ({ metric := gflow } :
      DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (K.time first) s hts) ∧
    ∃ z : O, z.val = y ∧
      Nonempty (StrongNeck ({ metric := gflow } :
        DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := O)) (Analysis.TimeInterval.RealTimeInterval.closedOpen (K.time first) s hts) eps z t)

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.s16b_full_iff_exists_body {K : EventData.ObservedHistory.{u}}
    {k : Fin (K.eventCount + 1)} {s : ℝ} {G : (K.stage k).IncomingSlab (K.time k) s}
    {eps : ℝ} {y : (K.stage k).Carrier} {t : ℝ} :
    K.HistoryStrongNeckFull k G eps y t ↔ ∃ (first : Fin (K.eventCount + 1))
      (hle : first ≤ k),
      K.s16b_fullBody k G eps y t first (K.backwardSurvivorDomain first k hle)
        (K.backwardSurvivorTerminalMap first k hle)
        (K.backwardSurvivorTerminalMap_isLocalDiffeomorph first k hle) := by
  rfl

private theorem _root_.DifferentialGeometry.RicciFlow.EventData.ObservedHistory.s16b_fullBody_congr {K : EventData.ObservedHistory.{u}} {k : Fin (K.eventCount + 1)}
    {s : ℝ} {G : (K.stage k).IncomingSlab (K.time k) s} {eps : ℝ} {y : (K.stage k).Carrier}
    {t : ℝ} {first : Fin (K.eventCount + 1)} {O₁ O₂ : Opens (K.stage k).Carrier}
    (f₁ : ∀ (j : Fin K.eventCount), first ≤ j.castSucc → j.succ ≤ k →
      O₁ → (K.event j).incoming.terminalRegularOpen)
    (f₂ : ∀ (j : Fin K.eventCount), first ≤ j.castSucc → j.succ ≤ k →
      O₂ → (K.event j).incoming.terminalRegularOpen)
    (hf₁ : ∀ j hj hl, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f₁ j hj hl))
    (hf₂ : ∀ j hj hl, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f₂ j hj hl))
    (hO : O₁ = O₂)
    (hf : ∀ j hj hl (x : O₁), f₁ j hj hl x = f₂ j hj hl ⟨x.val, hO ▸ x.property⟩) :
    K.s16b_fullBody k G eps y t first O₁ f₁ hf₁ ↔
      K.s16b_fullBody k G eps y t first O₂ f₂ hf₂ := by
  subst hO
  have : f₁ = f₂ := funext fun j => funext fun hj => funext fun hl => funext fun x => hf j hj hl x
  subst this
  rfl

end ObservedHistory

namespace RetainedCoreHistory

section ExtendHorizon

variable {H : RetainedCoreHistory.{u}} (T : ℝ) (hT : H.horizon ≤ T)
  (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
  (hS : S.flow.metric (H.time (Fin.last H.eventCount)) =
    H.initialMetric (Fin.last H.eventCount))

theorem historyStrongNeckFull_extendHorizon_iff {k : Fin (H.eventCount + 1)} {s : ℝ}
    {G : (H.stage k).IncomingSlab (H.time k) s} {eps : ℝ} {y : (H.stage k).Carrier} {t : ℝ} :
    (H.extendHorizon T hT S hS).toHistory.HistoryStrongNeckFull k G eps y t ↔
      H.toHistory.HistoryStrongNeckFull k G eps y t := by
  refine (EventData.ObservedHistory.s16b_full_iff_exists_body
    (K := (H.extendHorizon T hT S hS).toHistory) (k := k) (G := G)).trans (Iff.trans ?_
      (EventData.ObservedHistory.s16b_full_iff_exists_body (K := H.toHistory) (k := k) (G := G)).symm)
  refine exists_congr fun first => exists_congr fun hle => ?_
  exact EventData.ObservedHistory.s16b_fullBody_congr (K := H.toHistory) (first := first) _ _ _ _
    (H.backwardSurvivorDomain_extendHorizon T hT S hS first k hle) fun j hj hl x => by
      apply Subtype.ext
      let A := Classical.choice x.property
      exact (H.toHistory.backwardSurvivorMap_eq_point first k hle j.castSucc hj
        (j.castSucc_lt_succ.le.trans hl) _ ⟨A.point, A.endpoint_eq, A.crossing⟩).symm

end ExtendHorizon

section Prefix

variable (H : RetainedCoreHistory.{u}) (k : Fin (H.eventCount + 1))

private theorem s16b_fullBody_prefix_transfer {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) (eps : ℝ) (y : (H.stage k).Carrier) (t : ℝ)
    (first : Fin ((H.prefixAt k).eventCount + 1))
    {O₁ O₂ : Opens (H.stage k).Carrier} (hO : O₁ = O₂)
    (f₁ : ∀ (j : Fin (H.prefixAt k).eventCount), first ≤ j.castSucc →
      j.succ ≤ Fin.last (H.prefixAt k).eventCount →
      O₁ → ((H.prefixAt k).toHistory.event j).incoming.terminalRegularOpen)
    (hf₁ : ∀ j hj hl, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f₁ j hj hl))
    (f₂ : ∀ (j : Fin H.eventCount),
      Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first ≤ j.castSucc → j.succ ≤ k →
      O₂ → (H.toHistory.event j).incoming.terminalRegularOpen)
    (hf₂ : ∀ j hj hl, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f₂ j hj hl))
    (hf : ∀ (j : Fin H.eventCount)
      (hj : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first ≤ j.castSucc)
      (hl : j.succ ≤ k) (x : O₁),
      f₂ j hj hl ⟨x.val, hO ▸ x.2⟩ = f₁ ⟨j.val, Nat.lt_of_succ_le hl⟩ hj hl x)
    (hb : (H.prefixAt k).toHistory.s16b_fullBody (Fin.last (H.prefixAt k).eventCount) G eps y t
      first O₁ f₁ hf₁) :
    H.toHistory.s16b_fullBody k G eps y t
      (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first) O₂ f₂ hf₂ := by
  subst hO
  obtain ⟨hts, gflow, htk, hwin, hslabs, hcur, hsol, z, hz, hnk⟩ := hb
  refine ⟨hts, gflow, htk, hwin, ?_, hcur, hsol, z, hz, hnk⟩
  intro j hj hl τ hτ
  rw [hslabs ⟨j.val, Nat.lt_of_succ_le hl⟩ hj hl τ hτ]
  have hfe : f₂ j hj hl = f₁ ⟨j.val, Nat.lt_of_succ_le hl⟩ hj hl := funext fun x => hf j hj hl x
  have key : ∀ (ψ : O₁ → (H.toHistory.event j).incoming.terminalRegularOpen)
      (hψ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ψ),
      ψ = f₁ ⟨j.val, Nat.lt_of_succ_le hl⟩ hj hl →
      localPullMetric ((H.toHistory.event j).terminal.extendedMetric τ)
        (f₁ ⟨j.val, Nat.lt_of_succ_le hl⟩ hj hl) (hf₁ ⟨j.val, Nat.lt_of_succ_le hl⟩ hj hl) =
        localPullMetric ((H.toHistory.event j).terminal.extendedMetric τ) ψ hψ := by
    intro ψ hψ h
    subst h
    rfl
  exact key _ _ hfe

theorem historyStrongNeckFull_of_prefixAt {s : ℝ}
    (G : (H.stage k).IncomingSlab (H.time k) s) {eps t : ℝ} {y : (H.stage k).Carrier}
    (h : (H.prefixAt k).toHistory.HistoryStrongNeckFull
      (Fin.last (H.prefixAt k).eventCount) G eps y t) :
    H.toHistory.HistoryStrongNeckFull k G eps y t := by
  obtain ⟨first, hle, hb⟩ := h
  have hleH : Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first ≤ k :=
    Fin.le_iff_val_le_val.mpr (Fin.le_iff_val_le_val.mp hle)
  have hO : (H.prefixAt k).toHistory.backwardSurvivorDomain first
      (Fin.last (H.prefixAt k).eventCount) hle =
      H.toHistory.backwardSurvivorDomain
        (Fin.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ k.isLt)) first) k hleH := by
    ext q
    exact ⟨fun ⟨A⟩ => ⟨H.backwardPointTraceOfPrefix k A⟩,
      fun ⟨A⟩ => ⟨RetainedCoreHistory.backwardPointTraceToPrefix H k hle A⟩⟩
  refine ⟨_, hleH, s16b_fullBody_prefix_transfer H k G eps y t first hO _ _ _ _ ?_ hb⟩
  intro j hj hl x
  apply Subtype.ext
  let A := Classical.choice x.property
  exact (H.toHistory.backwardSurvivorMap_eq_point _ k hleH j.castSucc hj
    (j.castSucc_lt_succ.le.trans hl) ⟨x.val, hO ▸ x.2⟩ (H.backwardPointTraceOfPrefix k A)).trans
    ((H.prefixAt k).toHistory.backwardSurvivorMap_eq_point first _ hle
      (⟨j.val, Nat.lt_of_succ_le hl⟩ : Fin (H.prefixAt k).eventCount).castSucc hj
      (Fin.castSucc_lt_succ.le.trans hl) x A).symm

end Prefix

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
