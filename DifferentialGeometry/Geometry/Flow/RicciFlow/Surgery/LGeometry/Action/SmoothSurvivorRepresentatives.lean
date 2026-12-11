module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.LGeometry.Geodesic.ClosedIntervalExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.IndexEstimate
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.Basic
import all DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.LGeometry.Action.IndexEstimate
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set Filter _root_.MeasureTheory
open DifferentialGeometry.RicciFlow.Perelman
open scoped _root_.Manifold ContDiff _root_.Topology BigOperators Interval

universe u v z uSmoothJoin uPositiveStages uStageSmooth

open DifferentialGeometry.RicciFlow.EventData.ObservedHistory (survivor_lift_weighted_action_on_shrunk_collar exists_smooth_survivor_piece)

theorem exists_smooth_prefix_survivor_representatives
    (H : ObservedHistory.{u}) (first last cut : Fin (H.eventCount + 1)) (hcl : cut ≤ last)
    (gamma : (x : H.StageInterval first last) → ℝ → (H.stage x.val).Carrier) (T : ℝ) :
    let E := {i : Fin H.eventCount // first ≤ i.castSucc ∧ i.succ ≤ cut};
    let jo (i : E) : H.StageInterval first last :=
      ⟨i.val.castSucc, i.property.1, i.val.castSucc_le_succ.trans (i.property.2.trans hcl)⟩;
    let jn (i : E) : H.StageInterval first last :=
      ⟨i.val.succ, i.property.1.trans i.val.castSucc_le_succ, i.property.2.trans hcl⟩;
    ∀ (C D : E → ℝ) (hCs : ∀ i, C i < H.time i.val.succ)
      (hsD : ∀ i, H.time i.val.succ < D i)
      (W : (i : E) → TopologicalSpace.Opens (H.event i.val).incoming.terminalRegularOpen)
      (F : (i : E) → PartialDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.event i.val).incoming.terminalRegularOpen (H.stage i.val.succ).Carrier ∞)
      (S : (i : E) → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel) (M := W i))
      (hlocalOld : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => z.val.val))
      (hlocalNew : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (fun z : W i => F i z.val))
      (c0 d0 c d : E → ℝ) (eta : (i : E) → ℝ → W i),
      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le)) →
      (∀ i, ∀ t ∈ Ico (C i) (H.time i.val.succ), (S i).metric t =
        localPullMetric (H.stageMetric i.val.castSucc t) (fun z : W i => z.val.val) (hlocalOld i)) →
      (∀ i, ∀ t ∈ Icc (H.time i.val.succ) (D i), (S i).metric t =
        localPullMetric (H.stageMetric i.val.succ t) (fun z : W i => F i z.val) (hlocalNew i)) →
      (∀ i, Manifold.absolutelyContinuousOnInterval DifferentialGeometry.Topology.Manifold.Background.ThreeModel (eta i) (c0 i) (d0 i)) →
      (∀ i, IntervalIntegrable (lRegularizedLagrangian (S i) T (eta i)) volume (c0 i) (d0 i)) →
      (∀ i, IsLRegularizedGeodesicOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) T (eta i) (Ioo (c0 i) (d0 i))) →
      (∀ i, EqOn ((fun z : W i => F i z.val) ∘ eta i) (gamma (jn i))
        (Icc (c0 i) (Real.sqrt (T - H.time i.val.succ)))) →
      (∀ i, EqOn ((fun z : W i => z.val.val) ∘ eta i) (gamma (jo i))
        (Icc (Real.sqrt (T - H.time i.val.succ)) (d0 i))) →
      (∀ i, 0 ≤ c i ∧ c i < Real.sqrt (T - H.time i.val.succ) ∧
        Real.sqrt (T - H.time i.val.succ) < d i ∧ Icc (c i) (d i) ⊆ Ioo (c0 i) (d0 i)) →
      (∀ i, ∀ r ∈ Icc (c0 i) (d0 i), T - r ^ 2 ∈ Ioo (C i) (D i)) →
    ∃ (low high : E → ℝ) (alpha : (i : E) → ℝ → W i),
      (∀ i, low i < c i ∧ d i < high i) ∧
      (∀ i, ∀ r ∈ Ioo (low i) (high i),
        T - r ^ 2 ∈ (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le).regular) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (alpha i)) ∧
      (∀ i, ∀ r ∈ Icc (c i) (d i), alpha i =ᶠ[𝓝 r] eta i) ∧
      (∀ i, IsLRegularizedGeodesicOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (C i) (D i) ((hCs i).trans (hsD i)).le) T (alpha i) (Icc (c i) (d i))) ∧
      (∀ i, EqOn ((fun z : W i => F i z.val) ∘ alpha i) (gamma (jn i))
        (Icc (c i) (Real.sqrt (T - H.time i.val.succ)))) ∧
      (∀ i, EqOn ((fun z : W i => z.val.val) ∘ alpha i) (gamma (jo i))
        (Icc (Real.sqrt (T - H.time i.val.succ)) (d i))) ∧
      (∀ i, ((fun z : W i => F i z.val) ∘ alpha i) =ᶠ[𝓝 (c i)] gamma (jn i)) ∧
      (∀ i, ((fun z : W i => z.val.val) ∘ alpha i) =ᶠ[𝓝 (d i)] gamma (jo i)) ∧
      (∀ i, EqOn (lRegularizedLagrangian (S i) T (alpha i))
        (lRegularizedLagrangian (S i) T (eta i)) (Icc (c i) (d i))) ∧
      (∀ i, IntervalIntegrable (lRegularizedLagrangian (S i) T (alpha i)) volume (c i) (d i)) ∧
      (∀ i, lRegularizedAction (S i) T (alpha i) (c i) (d i) =
        H.stageRegularizedAction i.val.succ T (gamma (jn i)) (c i)
          (Real.sqrt (T - H.time i.val.succ)) +
        H.stageRegularizedAction i.val.castSucc T (gamma (jo i))
          (Real.sqrt (T - H.time i.val.succ)) (d i)) ∧
      (∀ i (weight : ℝ → ℝ), ContinuousOn weight (Icc (c i) (d i)) →
        IntervalIntegrable (fun r => weight r * lRegularizedLagrangian (S i) T (alpha i) r)
          volume (c i) (d i) ∧
        IntervalIntegrable (fun r => weight r * H.stageRegularizedLagrangian i.val.succ T
          (gamma (jn i)) r) volume (c i) (Real.sqrt (T - H.time i.val.succ)) ∧
        IntervalIntegrable (fun r => weight r * H.stageRegularizedLagrangian i.val.castSucc T
          (gamma (jo i)) r) volume (Real.sqrt (T - H.time i.val.succ)) (d i) ∧
        (∫ r in (c i)..(d i), weight r * lRegularizedLagrangian (S i) T (alpha i) r) =
          (∫ r in (c i)..Real.sqrt (T - H.time i.val.succ), weight r *
            H.stageRegularizedLagrangian i.val.succ T (gamma (jn i)) r) +
          ∫ r in Real.sqrt (T - H.time i.val.succ)..(d i), weight r *
            H.stageRegularizedLagrangian i.val.castSucc T (gamma (jo i)) r) := by
  classical
  intro E jo jn C D hCs hsD W F S hlocalOld hlocalNew c0 d0 c d eta
    hS hmetricOld hmetricNew hAC hint hgeo hnew hold hcollar hclock
  have hproducer (i : E) :=
    H.exists_smooth_survivor_piece first last gamma i.val i.property.1 (i.property.2.trans hcl)
      (hCs i) (hsD i) (W i) (F i) (S i) (hS i) (hlocalOld i) (hlocalNew i)
      (hmetricOld i) (hmetricNew i) (eta i) (hAC i) (hint i) (hgeo i) (hnew i) (hold i)
      (hcollar i).1 (hcollar i).2.1 (hcollar i).2.2.1 (hcollar i).2.2.2 (hclock i)
  choose low high hlo hhi hreg alpha hsmooth hgerm hclosed hnewBeta holdBeta hnewGerm holdGerm
    hdensity hInt haction hweighted using hproducer
  exact ⟨low, high, alpha, fun i => ⟨hlo i, hhi i⟩, hreg, hsmooth, hgerm, hclosed,
    hnewBeta, holdBeta, hnewGerm, holdGerm, hdensity, hInt, haction, hweighted⟩

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
