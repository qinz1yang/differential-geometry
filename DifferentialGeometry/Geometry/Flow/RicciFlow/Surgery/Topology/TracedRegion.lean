import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CrossingRoom
import DifferentialGeometry.Geometry.Metric.SolutionBasic
import DifferentialGeometry.Geometry.Neck.PinchingDatum
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.History.TracedRegion

set_option autoImplicit false

noncomputable section

open Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped ContDiff NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace BackwardPointTrace

variable {H : ObservedHistory.{u}} {a t : Icc (0 : ℝ) H.horizon} {hat : a ≤ t}
    {p : (H.stageAt t).Carrier}

end BackwardPointTrace

namespace ObservedHistory

variable (H : ObservedHistory.{u})

variable {H}

end ObservedHistory

namespace ObservedHistory

open TopologicalSpace in
theorem exists_common_flow_of_isTracedRegion
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) {ρ τ K : ℝ} (h : H.isTracedRegion t p ρ τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - τ ∧
      ∃ U : Opens (H.stageAt t).Carrier,
        (U : Set (H.stageAt t).Carrier) =
          riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U →
            (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ H.activeStage t), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U)
                (RealTimeInterval.closed a.val t.val hat),
              IsSolutionOn S ∧
              (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ K ^ 2) := by
  exact DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.exists_common_flow_of_backwardTraces H t p h

end ObservedHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

theorem isTracedRegion_of_forall_exists_boundedTrace
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (w : (H.stageAt t).Carrier) {ρ τ K : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ)
    (u : Icc (0 : ℝ) H.horizon) (hut : u ≤ t) (hu : (u : ℝ) = (t : ℝ) - τ)
    (h : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) w ρ,
      ∃ (v : Icc (0 : ℝ) H.horizon) (hvt : v ≤ t), v ≤ u ∧
        ∃ B : BackwardPointTrace H (H.activeStage v) (H.activeStage t)
          (H.activeStage_mono hvt) x, B.isRmBoundedBy (hat := hvt) K) :
    H.isTracedRegion t w ρ τ K := by
  refine ⟨hρ, hτ, u, hut, hu, fun x hx => ?_⟩
  obtain ⟨v, hvt, hvu, B, hB⟩ := h x hx
  exact ⟨B.restrictFirst (H.activeStage_mono hvu) (H.activeStage_mono hut),
    BackwardPointTrace.isRmBoundedBy.restrictFirst B hB hvu hut⟩

end ObservedHistory

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

namespace ObservedHistory

open TopologicalSpace in
theorem exists_common_flow_with_compact_neighborhood_of_isTracedRegion
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (p : (H.stageAt t).Carrier) {ρ τ K : ℝ} (h : H.isTracedRegion t p ρ τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - τ ∧
      ∃ U : Opens (H.stageAt t).Carrier,
        (U : Set (H.stageAt t).Carrier) =
          riemannianBallOf (H.stageMetric (H.activeStage t) t) p ρ ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) (H.activeStage t)) → U →
            (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ H.activeStage t), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U)
                (RealTimeInterval.closed a.val t.val hat),
              IsSolutionOn S ∧
              (∀ j : H.StageInterval (H.activeStage a) (H.activeStage t),
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ K ^ 2) ∧
              (∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain (H.activeStage t) →
                S.base.metric v = (H.stageMetric (H.activeStage t) v).restrictOpen U) ∧
              ∃ (pU : U) (C : Set U), pU.val = p ∧
                Subtype.val '' C =
                  riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (ρ / 2) ∧
                IsCompact C ∧ pU ∈ interior C ∧
                ∀ x ∈ frontier C,
                  ENNReal.ofReal (ρ / 2) ≤ riemannianEDistOf (S.base.metric t) pU x := by
  classical
  have hρ : 0 < ρ := h.1
  obtain ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm⟩ :=
    H.exists_common_flow_of_isTracedRegion t p h
  have hcurrent : ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain (H.activeStage t) →
      S.base.metric v = (H.stageMetric (H.activeStage t) v).restrictOpen U := by
    intro v hv hvd
    have h := hmetric ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ v hv hvd
    have heq : f ⟨H.activeStage t, H.activeStage_mono hat, le_rfl⟩ = Subtype.val :=
      funext hlast
    simpa only [heq, localPullMetric_subtype_val] using h
  have hterminal : S.base.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen U :=
    hcurrent t ⟨hat, le_rfl⟩ (H.activeStage_mem t)
  have hpU : p ∈ U := by
    change p ∈ (U : Set (H.stageAt t).Carrier)
    rw [hU]
    change riemannianEDistOf (H.stageMetric (H.activeStage t) t) p p < ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr hρ
  let pU : U := ⟨p, hpU⟩
  let C : Set U := Subtype.val ⁻¹'
    riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (ρ / 2)
  have hclosed :
      IsClosed (riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (ρ / 2)) :=
    Geometry.Metric.isClosed_riemannianClosedBallOf _ _ _
  have hsubset : riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (ρ / 2) ⊆
      range (Subtype.val : U → (H.stageAt t).Carrier) := by
    rw [Subtype.range_coe, hU]
    intro x hx
    exact hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr (by linarith))
  have hC : IsCompact C :=
    U.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hclosed.isCompact hsubset
  have himage : Subtype.val '' C =
      riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (ρ / 2) :=
    image_preimage_eq_of_subset hsubset
  have hpinterior : pU ∈ interior C := by
    have h := Geometry.Metric.mem_interior_riemannianClosedBallOf
      (H.stageMetric (H.activeStage t) t) p (by linarith : 0 < ρ / 2)
    rw [← himage,
      ← DifferentialGeometry.Topology.Embedding.image_interior_of_isOpenEmbedding
        U.isOpenEmbedding' C] at h
    obtain ⟨x, hx, hxp⟩ := h
    exact (show x = pU from Subtype.ext hxp) ▸ hx
  refine ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm,
    hcurrent, pU, C, rfl, himage, hC, hpinterior, ?_⟩
  intro x hx
  have hfrontier : x.val ∈ frontier
      (riemannianClosedBallOf (H.stageMetric (H.activeStage t) t) p (ρ / 2)) := by
    rw [← himage,
      ← DifferentialGeometry.Topology.Embedding.image_frontier_of_isOpenEmbedding_of_isCompact
        U.isOpenEmbedding' hC]
    exact ⟨x, hx, rfl⟩
  have hdist := Geometry.Metric.riemannianEDistOf_eq_of_mem_frontier_riemannianClosedBallOf
    (H.stageMetric (H.activeStage t) t) p hfrontier
  rw [hterminal, ← hdist]
  exact riemannianEDistOf_le_restrictOpen (H.stageMetric (H.activeStage t) t) U pU x

open TopologicalSpace in
theorem exists_stage_common_flow_with_compact_neighborhood_of_isTracedRegion
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (k : Fin (H.eventCount + 1))
    (hk : H.activeStage t = k) (p : (H.stage k).Carrier) (q : (H.stageAt t).Carrier)
    (hpq : HEq q p) {ρ τ K : ℝ} (h : H.isTracedRegion t q ρ τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - τ ∧
      ∃ U : Opens (H.stage k).Carrier,
        (U : Set (H.stage k).Carrier) = riemannianBallOf (H.stageMetric k t) p ρ ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) k) → U → (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ k), ∀ x : U,
              (H.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨k, hk ▸ H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U)
                (RealTimeInterval.closed a.val t.val hat),
              IsSolutionOn S ∧
              (∀ j : H.StageInterval (H.activeStage a) k,
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ K ^ 2) ∧
              (∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain k →
                S.base.metric v = (H.stageMetric k v).restrictOpen U) ∧
              ∃ (pU : U) (C : Set U), pU.val = p ∧
                Subtype.val '' C = riemannianClosedBallOf (H.stageMetric k t) p (ρ / 2) ∧
                IsCompact C ∧ pU ∈ interior C ∧
                ∀ x ∈ frontier C,
                  ENNReal.ofReal (ρ / 2) ≤ riemannianEDistOf (S.base.metric t) pU x := by
  subst hk
  obtain rfl := eq_of_heq hpq
  exact H.exists_common_flow_with_compact_neighborhood_of_isTracedRegion t q h

private theorem time_lt_succ_of_activeStage_eq_castSucc' (H : ObservedHistory.{u})
    (v : Icc (0 : ℝ) H.horizon) (i : Fin H.eventCount) (hi : H.activeStage v = i.castSucc) :
    (v : ℝ) < H.time i.succ := by
  have hval : (H.activeStage v).val < H.eventCount := by
    rw [hi]
    exact i.isLt
  have h := H.activeStage_before_next v hval
  have he : (⟨(H.activeStage v).val + 1, Nat.succ_lt_succ hval⟩ :
      Fin (H.eventCount + 1)) = i.succ := by
    ext
    simp [hi]
  rw [he] at h
  exact h

theorem mem_stageDomain_castSucc_of_activeStage_eq (H : ObservedHistory.{u})
    (t : Icc (0 : ℝ) H.horizon) (i : Fin H.eventCount) (hi : H.activeStage t = i.castSucc)
    {v : ℝ} (hv : H.time i.castSucc ≤ v) (hvt : v ≤ t) :
    v ∈ H.stageDomain i.castSucc := by
  simp only [ObservedHistory.stageDomain, Fin.lastCases_castSucc]
  exact ⟨hv, hvt.trans_lt (time_lt_succ_of_activeStage_eq_castSucc' H t i hi)⟩

open TopologicalSpace in
theorem exists_event_common_flow_with_compact_neighborhood_of_isTracedRegion
    (H : ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon) (i : Fin H.eventCount)
    (hi : H.activeStage t = i.castSucc) (p : (H.stage i.castSucc).Carrier)
    (q : (H.stageAt t).Carrier) (hpq : HEq q p) {ρ τ K : ℝ} (h : H.isTracedRegion t q ρ τ K) :
    ∃ (a : Icc (0 : ℝ) H.horizon) (hat : a ≤ t), a.val = t.val - τ ∧
      ∃ U : Opens (H.stage i.castSucc).Carrier,
        (U : Set (H.stage i.castSucc).Carrier) =
          riemannianBallOf ((H.event i).incoming.flow.base.metric t) p ρ ∧
        ∃ f : (j : H.StageInterval (H.activeStage a) i.castSucc) → U →
            (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i' : Fin H.eventCount) (hi' : H.activeStage a ≤ i'.castSucc)
                (hl : i'.succ ≤ i.castSucc), ∀ x : U,
              (H.event i').RegularCrossing
                (f ⟨i'.castSucc, hi', i'.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i'.succ, hi'.trans i'.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨i.castSucc, hi ▸ H.activeStage_mono hat, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U)
                (RealTimeInterval.closed a.val t.val hat),
              IsSolutionOn S ∧
              (∀ j : H.StageInterval (H.activeStage a) i.castSucc,
                ∀ v ∈ Icc a.val t.val, v ∈ H.stageDomain j.val →
                  S.base.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val t.val, ∀ x : U,
                normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ K ^ 2) ∧
              (∀ v ∈ Icc a.val t.val, H.time i.castSucc ≤ v →
                S.base.metric v = ((H.event i).incoming.flow.base.metric v).restrictOpen U) ∧
              ∃ (pU : U) (C : Set U), pU.val = p ∧
                Subtype.val '' C =
                  riemannianClosedBallOf ((H.event i).incoming.flow.base.metric t) p (ρ / 2) ∧
                IsCompact C ∧ pU ∈ interior C ∧
                ∀ x ∈ frontier C,
                  ENNReal.ofReal (ρ / 2) ≤ riemannianEDistOf (S.base.metric t) pU x := by
  obtain ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm, hcur, pU, C,
      hpU, himage, hC, hpC, hsep⟩ :=
    H.exists_stage_common_flow_with_compact_neighborhood_of_isTracedRegion t i.castSucc hi p q hpq h
  rw [ObservedHistory.stageMetric_castSucc_apply] at hU himage
  refine ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm, ?_, pU, C, hpU,
    himage, hC, hpC, hsep⟩
  intro v hv hvi
  rw [hcur v hv (H.mem_stageDomain_castSucc_of_activeStage_eq t i hi hvi hv.2),
    ObservedHistory.stageMetric_castSucc_apply]

end ObservedHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem activeStage_extendHorizon_eq_last {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (t : Icc (0 : ℝ) (H.extendHorizon T hT S hS).toHistory.horizon)
    (ht : H.time (Fin.last H.eventCount) ≤ t) :
    (H.extendHorizon T hT S hS).toHistory.activeStage t = Fin.last H.eventCount :=
  le_antisymm (Fin.le_last _) ((H.extendHorizon T hT S hS).toHistory.le_activeStage t _ ht)

theorem stageMetric_extendHorizon_last {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    (hlt : H.time (Fin.last H.eventCount) < T) (v : ℝ) :
    (H.extendHorizon T hT S hS).toHistory.stageMetric (Fin.last H.eventCount) v =
      S.flow.base.metric v :=
  ObservedHistory.stageMetric_last_of_lt (H := (H.extendHorizon T hT S hS).toHistory)
    (h := hlt) v

def isTerminalTracedRegion (hend : H.time (Fin.last H.eventCount) = H.horizon) {s : ℝ}
    (G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s)
    (hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount))
    {T : ℝ} (hT : H.time (Fin.last H.eventCount) < T) (hTs : T < s)
    (p : (H.stage (Fin.last H.eventCount)).Carrier) (ρ τ K : ℝ) : Prop :=
  (H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG).toHistory.isTracedRegion
    ⟨T, (H.toHistory.time_nonneg _).trans hT.le, le_rfl⟩
    (cast (congrArg
      (fun k => ((H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG).toHistory.stage
        k).Carrier)
      (H.activeStage_extendHorizon_eq_last (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG
        ⟨T, (H.toHistory.time_nonneg _).trans hT.le, le_rfl⟩ hT.le).symm) p) ρ τ K

variable {H} {hend : H.time (Fin.last H.eventCount) = H.horizon} {s : ℝ}
  {G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s}
  {hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
    H.initialMetric (Fin.last H.eventCount)}
  {T : ℝ} {hT : H.time (Fin.last H.eventCount) < T} {hTs : T < s}
  {p : (H.stage (Fin.last H.eventCount)).Carrier}

theorem isTerminalTracedRegion.radius_pos {ρ τ K : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) : 0 < ρ :=
  ObservedHistory.isTracedRegion.radius_pos h

theorem isTerminalTracedRegion.depth_pos {ρ τ K : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) : 0 < τ :=
  ObservedHistory.isTracedRegion.depth_pos h

theorem isTerminalTracedRegion.depth_le_time {ρ τ K : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) : τ ≤ T :=
  ObservedHistory.isTracedRegion.depth_le_time h

theorem isTerminalTracedRegion.mono {ρ τ K ρ' τ' K' : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ)
    (hτ' : 0 < τ') (hττ' : τ' ≤ τ) (hK : 0 ≤ K) (hKK' : K ≤ K') :
    H.isTerminalTracedRegion hend G hG hT hTs p ρ' τ' K' :=
  ObservedHistory.isTracedRegion.mono h hρ' hρρ' hτ' hττ' hK hKK'

theorem isTerminalTracedRegion.mono_radius {ρ τ K ρ' : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) (hρ' : 0 < ρ') (hρρ' : ρ' ≤ ρ) :
    H.isTerminalTracedRegion hend G hG hT hTs p ρ' τ K :=
  ObservedHistory.isTracedRegion.mono_radius h hρ' hρρ'

theorem isTerminalTracedRegion.mono_depth {ρ τ K τ' : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) (hτ' : 0 < τ') (hττ' : τ' ≤ τ) :
    H.isTerminalTracedRegion hend G hG hT hTs p ρ τ' K :=
  ObservedHistory.isTracedRegion.mono_depth h hτ' hττ'

theorem isTerminalTracedRegion.mono_bound {ρ τ K K' : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) (hK : 0 ≤ K) (hKK' : K ≤ K') :
    H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K' :=
  ObservedHistory.isTracedRegion.mono_bound h hK hKK'

open TopologicalSpace in
theorem exists_common_flow_with_compact_neighborhood_of_isTerminalTracedRegion {ρ τ K : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K) :
    let H' := H.extendHorizon T (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG
    let t : Icc (0 : ℝ) H'.toHistory.horizon :=
      ⟨T, (H.toHistory.time_nonneg _).trans hT.le, le_rfl⟩
    ∃ (a : Icc (0 : ℝ) H'.toHistory.horizon) (hat : a ≤ t), a.val = T - τ ∧
      ∃ U : Opens (H.stage (Fin.last H.eventCount)).Carrier,
        (U : Set (H.stage (Fin.last H.eventCount)).Carrier) =
          riemannianBallOf (G.flow.base.metric T) p ρ ∧
        ∃ f : (j : H'.toHistory.StageInterval (H'.toHistory.activeStage a)
            (Fin.last H.eventCount)) → U → (H.stage j.val).Carrier,
          ∃ hf : ∀ j, IsLocalDiffeomorph ThreeModel ThreeModel ∞ (f j),
            (∀ j, Function.Injective (f j)) ∧
            (∀ (i : Fin H.eventCount) (hi : H'.toHistory.activeStage a ≤ i.castSucc)
                (hl : i.succ ≤ Fin.last H.eventCount), ∀ x : U,
              (H.toHistory.event i).RegularCrossing
                (f ⟨i.castSucc, hi, i.castSucc_lt_succ.le.trans hl⟩ x)
                (f ⟨i.succ, hi.trans i.castSucc_lt_succ.le, hl⟩ x)) ∧
            (∀ x : U, f ⟨Fin.last H.eventCount, Fin.le_last _, le_rfl⟩ x = x.val) ∧
            ∃ S : SolutionOn (I := ThreeModel) (M := U)
                (RealTimeInterval.closed a.val T hat),
              IsSolutionOn S ∧
              (∀ j : H'.toHistory.StageInterval (H'.toHistory.activeStage a)
                  (Fin.last H.eventCount),
                ∀ v ∈ Icc a.val T, v ∈ H'.toHistory.stageDomain j.val →
                  S.base.metric v =
                    localPullMetric (H'.toHistory.stageMetric j.val v) (f j) (hf j)) ∧
              (∀ v ∈ Icc a.val T, ∀ x : U,
                normSq0S (S.base.metric v) x 4 (S.base.rm04 v x) ≤ K ^ 2) ∧
              (∀ v ∈ Icc a.val T, H.time (Fin.last H.eventCount) ≤ v →
                S.base.metric v = (G.flow.base.metric v).restrictOpen U) ∧
              ∃ (pU : U) (C : Set U), pU.val = p ∧
                Subtype.val '' C = riemannianClosedBallOf (G.flow.base.metric T) p (ρ / 2) ∧
                IsCompact C ∧ pU ∈ interior C ∧
                ∀ x ∈ frontier C,
                  ENNReal.ofReal (ρ / 2) ≤ riemannianEDistOf (S.base.metric T) pU x := by
  intro H' t
  have hk : H'.toHistory.activeStage t = Fin.last H.eventCount :=
    H.activeStage_extendHorizon_eq_last (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG t hT.le
  have hmet (v : ℝ) : H'.toHistory.stageMetric (Fin.last H.eventCount) v =
      G.flow.base.metric v :=
    H.stageMetric_extendHorizon_last (hend ▸ hT.le) (G.closedPrefix T hT hTs) hG hT v
  obtain ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm, hcur, pU, C,
      hpU, himage, hC, hpC, hsep⟩ :=
    H'.toHistory.exists_stage_common_flow_with_compact_neighborhood_of_isTracedRegion t
      (Fin.last H.eventCount) hk p _ (cast_heq _ _) h
  rw [hmet] at hU himage
  refine ⟨a, hat, ha, U, hU, f, hf, hinj, hcross, hlast, S, hS, hmetric, hRm, ?_, pU, C, hpU,
    himage, hC, hpC, hsep⟩
  intro v hv hvl
  have hdom : v ∈ H'.toHistory.stageDomain (Fin.last H.eventCount) := by
    change v ∈ H'.toHistory.stageDomain (Fin.last H'.toHistory.eventCount)
    simp only [ObservedHistory.stageDomain, Fin.lastCases_last]
    exact ⟨hvl, hv.2⟩
  rw [hcur v hv hdom, hmet]
  rfl

theorem isTerminalTracedRegion.normSq_le {ρ τ K : ℝ}
    (h : H.isTerminalTracedRegion hend G hG hT hTs p ρ τ K)
    (x : (H.stage (Fin.last H.eventCount)).Carrier)
    (hx : x ∈ riemannianBallOf (G.flow.base.metric T) p ρ) :
    normSq0S (G.flow.base.metric T) x 4 (metricRm04At (G.flow.base.metric T) x) ≤ K ^ 2 := by
  obtain ⟨a, hat, -, U, hU, -, -, -, -, -, S, -, -, hRm, hcur, -⟩ :=
    exists_common_flow_with_compact_neighborhood_of_isTerminalTracedRegion h
  have hxU : x ∈ U := by
    change x ∈ (U : Set (H.stage (Fin.last H.eventCount)).Carrier)
    rw [hU]
    exact hx
  have hb := hRm T ⟨hat, le_rfl⟩ ⟨x, hxU⟩
  change normSq0S (S.base.metric T) ⟨x, hxU⟩ 4 (metricRm04At (S.base.metric T) ⟨x, hxU⟩) ≤
    K ^ 2 at hb
  rw [hcur T ⟨hat, le_rfl⟩ hT.le, Perelman.CanonicalNeighborhood.rmNormSq_restrictOpen] at hb
  exact hb

end RetainedCoreHistory

namespace RetainedCoreHistory

variable (H : RetainedCoreHistory.{u})

theorem isRmBoundedBy_of_backwardPointTrace_of_derivative_bounds
    {Ctime : ℝ≥0} {qcan M : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    {p : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier}
    (A : BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
      (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) p)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hscalar : metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) p ≤ M)
    (htime : Ctime * M * ((t : ℝ) - u) ≤ 1 / 2) :
    A.isRmBoundedBy (hat := hut) (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) := by
  set K := 8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M with hKdef
  have hK : 0 < K := by
    have := hphi.pos 0
    have := hphi.pos 1
    have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    rw [hKdef]
    have : 0 < M := by linarith
    positivity
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.mpr hK
  have hr : 0 < 1 / Real.sqrt K := by positivity
  have hr2 : (1 / Real.sqrt K) ^ 2 = K⁻¹ := by rw [div_pow, Real.sq_sqrt hK.le, one_pow, one_div]
  have hrM : (1 / Real.sqrt K) ^ 4 * K ^ 2 ≤ 1 := by
    rw [show (1 / Real.sqrt K) ^ 4 = ((1 / Real.sqrt K) ^ 2) ^ 2 by ring, hr2, inv_pow,
      inv_mul_cancel₀ (by positivity)]
  have hctrl := H.isRmControlled_of_backwardPointTrace_of_derivative_bounds hphi hpinch hut
    hlast A hslabs hcurrent hfinal hM hqcan hscalar htime hrM
  have h := (A.isRmControlled_iff_isRmBoundedBy hr).1 hctrl
  rwa [hr2, inv_inv] at h

theorem isTracedRegion_of_forall_nonempty_backwardPointTrace
    {Ctime : ℝ≥0} {qcan M ρ τ : ℝ} {phi : ℝ → ℝ}
    (hphi : Perelman.AdmissiblePinchingFunction phi) (hpinch : H.EventSlabsPinched phi)
    {u t : Icc (0 : ℝ) H.toHistory.horizon} (hut : u ≤ t) (hρ : 0 < ρ) (hτ : 0 < τ)
    (hu : (u : ℝ) = t - τ)
    (hlast : H.toHistory.activeStage t = Fin.last H.eventCount →
      ∃ h : H.time (Fin.last H.eventCount) < H.horizon,
        Perelman.PhiAlmostNonnegative (H.finalSlab h).flow
          (Icc (H.time (Fin.last H.eventCount)) H.horizon) phi)
    (y : (H.toHistory.stage (H.toHistory.activeStage t)).Carrier)
    (hslabs : H.EventSlabsDerivative Ctime qcan (H.toHistory.activeStage t))
    (hcurrent : ∀ j : Fin H.eventCount, j.castSucc = H.toHistory.activeStage t →
      (H.toHistory.event j).incoming.DerivativeBoundBefore Ctime qcan t)
    (hfinal : ∀ h : H.time (Fin.last H.eventCount) < H.horizon,
      H.toHistory.activeStage t = Fin.last H.eventCount →
      ((H.finalSlab h).restrictIncoming le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t)
    (hM : 1 ≤ M) (hqcan : qcan ≤ M)
    (hspace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y ρ,
      metricScalarAt (H.toHistory.stageMetric (H.toHistory.activeStage t) t) x ≤ M)
    (htime : Ctime * M * τ ≤ 1 / 2)
    (htrace : ∀ x ∈ riemannianBallOf (H.toHistory.stageMetric (H.toHistory.activeStage t) t)
        y ρ,
      Nonempty (BackwardPointTrace H.toHistory (H.toHistory.activeStage u)
        (H.toHistory.activeStage t) (H.toHistory.activeStage_mono hut) x)) :
    H.toHistory.isTracedRegion t y ρ τ (8 * Real.sqrt 3 * (1 + phi 1 + phi 0) * M) := by
  refine ⟨hρ, hτ, u, hut, hu, fun x hx => ?_⟩
  obtain ⟨A⟩ := htrace x hx
  refine ⟨A, H.isRmBoundedBy_of_backwardPointTrace_of_derivative_bounds hphi hpinch
    hut hlast A hslabs hcurrent hfinal hM hqcan (hspace x hx) ?_⟩
  rw [hu, sub_sub_cancel]
  exact htime

theorem eventSlabsPinched_extendHorizon {phi : ℝ → ℝ} (hpinch : H.EventSlabsPinched phi)
    {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.extendHorizon T hT S hS).EventSlabsPinched phi :=
  hpinch

theorem eventSlabsDerivative_extendHorizon {Ctime : ℝ≥0} {qcan : ℝ}
    {k : Fin (H.eventCount + 1)} (hder : H.EventSlabsDerivative Ctime qcan k)
    {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.extendHorizon T hT S hS).EventSlabsDerivative Ctime qcan k :=
  hder

theorem eventSlabsGradient_extendHorizon {Cgrad : ℝ≥0} {qcan : ℝ}
    {k : Fin (H.eventCount + 1)} (hgrad : H.EventSlabsGradient Cgrad qcan k)
    {T : ℝ} (hT : H.horizon ≤ T)
    (S : (H.stage (Fin.last H.eventCount)).ClosedSlab (H.time (Fin.last H.eventCount)) T)
    (hS : S.flow.base.metric (H.time (Fin.last H.eventCount)) =
      H.initialMetric (Fin.last H.eventCount)) :
    (H.extendHorizon T hT S hS).EventSlabsGradient Cgrad qcan k :=
  hgrad

variable {H} {s : ℝ}
  {G : (H.stage (Fin.last H.eventCount)).IncomingSlab (H.time (Fin.last H.eventCount)) s}
  {hG : G.flow.base.metric (H.time (Fin.last H.eventCount)) =
    H.initialMetric (Fin.last H.eventCount)}
  {T : ℝ} {hHT : H.horizon ≤ T} {hT : H.time (Fin.last H.eventCount) < T} {hTs : T < s}

theorem extendHorizon_finalSlab_phiAlmostNonnegative {phi : ℝ → ℝ}
    (hp : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time (Fin.last H.eventCount)) s) phi) :
    ∃ h : H.time (Fin.last H.eventCount) <
        (H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG).horizon,
      Perelman.PhiAlmostNonnegative
        ((H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG).finalSlab h).flow
        (Icc (H.time (Fin.last H.eventCount))
          (H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG).horizon) phi :=
  ⟨hT, fun v hv x => hp v ⟨hv.1, hv.2.trans_lt hTs⟩ x⟩

theorem extendHorizon_finalSlab_derivativeBoundBefore {Ctime : ℝ≥0} {qcan t₀ : ℝ}
    (hder : G.DerivativeBoundBefore Ctime qcan t₀) {t : ℝ} (ht : t ≤ t₀)
    (h : H.time (Fin.last H.eventCount) <
      (H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG).horizon) :
    (((H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG).finalSlab h).restrictIncoming
      le_rfl h le_rfl).DerivativeBoundBefore Ctime qcan t :=
  fun y v hv hq => hder y v ⟨hv.1, hv.2.trans_le ht⟩ hq

theorem extendHorizon_finalSlab_gradientBoundBefore {Cgrad : ℝ≥0} {qcan t₀ : ℝ}
    (hgrad : G.GradientBoundBefore Cgrad qcan t₀) {t : ℝ} (ht : t ≤ t₀)
    (h : H.time (Fin.last H.eventCount) <
      (H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG).horizon) :
    (((H.extendHorizon T hHT (G.closedPrefix T hT hTs) hG).finalSlab h).restrictIncoming
      le_rfl h le_rfl).GradientBoundBefore Cgrad qcan t :=
  fun y v hv hq => hgrad y v ⟨hv.1, hv.2.trans_le ht⟩ hq

end RetainedCoreHistory

end DifferentialGeometry.RicciFlow.Surgery.Topology
