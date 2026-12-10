module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Bundle
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem exists_max_bornTime (H : EventData.ObservedHistory.{u}) {α : Type*} (X : Set α)
    (Ev : α → Fin H.eventCount → Prop) (hne : ∃ x ∈ X, ∃ e, Ev x e) :
    ∃ x ∈ X, ∃ e, Ev x e ∧ ∀ x' ∈ X, ∀ e', Ev x' e' → H.time e'.succ ≤ H.time e.succ := by
  classical
  let s : Finset (Fin H.eventCount) := Finset.univ.filter fun e => ∃ x ∈ X, Ev x e
  have hs : s.Nonempty := by
    obtain ⟨x, hx, e, he⟩ := hne
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, he⟩⟩
  obtain ⟨e, hes, hmax⟩ := s.exists_max_image (fun e => H.time e.succ) hs
  obtain ⟨-, x, hx, hex⟩ := Finset.mem_filter.mp hes
  refine ⟨x, hx, e, hex, fun x' hx' e' he' => hmax e' ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x', hx', he'⟩

theorem bornPatch_isTracedRegion (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (w : (H.stageAt t).Carrier) {ρ K : ℝ} (hρ : 0 < ρ)
    (a ustar : Icc (0 : ℝ) H.horizon) (hat : a ≤ t) (hau : a ≤ ustar) (hut : ustar ≤ t)
    (hlt : (ustar : ℝ) < t)
    (hall : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) w ρ,
      (∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) x,
          B.isRmBoundedBy (hat := hat) K) ∨
      ∃ (v : Icc (0 : ℝ) H.horizon) (hvt : v ≤ t), v ≤ ustar ∧
        ∃ B : BackwardPointTrace H (H.activeStage v) (H.activeStage t) (H.activeStage_mono hvt) x,
          B.isRmBoundedBy (hat := hvt) K) :
    H.isTracedRegion t w ρ ((t : ℝ) - ustar) K := by
  refine DifferentialGeometry.RicciFlow.EventData.ObservedHistory.isTracedRegion_of_forall_exists_boundedTrace
    H t w hρ (sub_pos.mpr hlt) ustar hut (by ring) ?_
  intro x hx
  rcases hall x hx with ⟨B, hB⟩ | ⟨v, hvt, hvu, B, hB⟩
  · exact ⟨ustar, hut, le_rfl, B.restrictFirst (H.activeStage_mono hau) (H.activeStage_mono hut),
      BackwardPointTrace.isRmBoundedBy.restrictFirst B hB hau hut⟩
  · exact ⟨v, hvt, hvu, B, hB⟩

theorem bornPatch_commonFlow (H : EventData.ObservedHistory.{u}) (t : Icc (0 : ℝ) H.horizon)
    (w : (H.stageAt t).Carrier) {ρ K : ℝ} (hρ : 0 < ρ)
    (a ustar : Icc (0 : ℝ) H.horizon) (hat : a ≤ t) (hau : a ≤ ustar) (hut : ustar ≤ t)
    (hlt : (ustar : ℝ) < t)
    (hall : ∀ x ∈ riemannianBallOf (H.stageMetric (H.activeStage t) t) w ρ,
      (∃ B : BackwardPointTrace H (H.activeStage a) (H.activeStage t) (H.activeStage_mono hat) x,
          B.isRmBoundedBy (hat := hat) K) ∨
      ∃ (v : Icc (0 : ℝ) H.horizon) (hvt : v ≤ t), v ≤ ustar ∧
        ∃ B : BackwardPointTrace H (H.activeStage v) (H.activeStage t) (H.activeStage_mono hvt) x,
          B.isRmBoundedBy (hat := hvt) K) :
    ∃ U : TopologicalSpace.Opens (H.stageAt t).Carrier,
      (U : Set (H.stageAt t).Carrier) =
        riemannianBallOf (H.stageMetric (H.activeStage t) t) w ρ ∧
      ∃ f : (j : H.StageInterval (H.activeStage ustar) (H.activeStage t)) → U →
          (H.stage j.val).Carrier,
        ∃ hf : ∀ j, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (f j),
          (∀ (x : U) (B : BackwardPointTrace H (H.activeStage ustar) (H.activeStage t)
              (H.activeStage_mono hut) x.val) (j : H.StageInterval (H.activeStage ustar)
                (H.activeStage t)), f j x = B.point j.val j.property.1 j.property.2) ∧
          ∃ S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := U),
            IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed ustar.val t.val hut) ∧
            (∀ j : H.StageInterval (H.activeStage ustar) (H.activeStage t),
              ∀ v ∈ Icc ustar.val t.val, v ∈ H.stageDomain j.val →
                S.metric v = localPullMetric (H.stageMetric j.val v) (f j) (hf j)) ∧
            (∀ v ∈ Icc ustar.val t.val, ∀ x : U,
              normSq0S (S.metric v) x 4 (S.rm04 v x) ≤ K ^ 2) ∧
            S.metric t = (H.stageMetric (H.activeStage t) t).restrictOpen U := by
  have htr := bornPatch_isTracedRegion H t w hρ a ustar hat hau hut hlt hall
  obtain ⟨a', hat', ha', U, hU, f, hf, -, hcross, hlast, S, hS, hmetric, hRm, hcurrent, -⟩ :=
    H.exists_common_flow_with_compact_neighborhood_of_isTracedRegion t w htr
  have hEq : a' = ustar := Subtype.ext (by rw [ha']; ring)
  subst hEq
  refine ⟨U, hU, f, hf, ?_, S, hS, hmetric, hRm, hcurrent t ⟨hat', le_rfl⟩ (H.activeStage_mem t)⟩
  intro x B j
  let T : BackwardPointTrace H (H.activeStage a') (H.activeStage t) (H.activeStage_mono hut)
      x.val :=
    { point := fun k hk1 hk2 => f ⟨k, hk1, hk2⟩ x
      endpoint_eq := hlast x
      crossing := fun i hi hl => hcross i hi hl x }
  exact BackwardPointTrace.point_unique T B j.val j.property.1 j.property.2

end DifferentialGeometry.RicciFlow.LongTime
