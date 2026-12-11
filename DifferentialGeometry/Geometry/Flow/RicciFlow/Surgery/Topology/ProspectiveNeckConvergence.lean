module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.CylinderBackwardConvergence
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.NeckTimeJetConvergence
public import DifferentialGeometry.Geometry.Neck.NormalizedFootprint
public import DifferentialGeometry.Analysis.Calculus.MapConvergence.Basic
public import DifferentialGeometry.Geometry.Curvature.Riemann.RawFields
public import DifferentialGeometry.Geometry.Metric.Path.Composition
public import DifferentialGeometry.Geometry.TensorField.Defs
public import DifferentialGeometry.Geometry.TensorField.Multilinear.Bundle.Defs
public import DifferentialGeometry.Topology.Homotopy.LoopModel
public import DifferentialGeometry.Topology.Order.Interval
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Contract.EndNeckFields
public import DifferentialGeometry.Analysis.Calculus.Derivative.Bounds
public import DifferentialGeometry.Geometry.Curvature.ScalarGradientTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.ScalarDerivativeTransport
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SlabTerminalConvergence
public import DifferentialGeometry.Topology.Order.FiniteMonotone
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.SurvivorInitialCurvature
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncomingPinching
public import DifferentialGeometry.Geometry.Neck.NormalizedLift
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingFromOpen
public import DifferentialGeometry.Topology.Compactness.SigmaCompactOpen
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Module.Prod
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Star
import all Mathlib.Algebra.Order.Star.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.Normed.Order.Lattice
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Data.Nat.Basic
import all Mathlib.Geometry.Manifold.Algebra.Structures
import all Mathlib.Geometry.Manifold.Immersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Filter.AtTopBot.Archimedean
import all Mathlib.Order.Filter.AtTopBot.Basic
import all Mathlib.Order.Interval.Set.Basic
import all Mathlib.Order.Notation
import all Mathlib.RingTheory.Finiteness.Prod
import all Mathlib.RingTheory.Flat.TorsionFree
import all Mathlib.RingTheory.SimpleRing.Basic
import all Mathlib.RingTheory.SimpleRing.Principal
import all Mathlib.RingTheory.TotallySplit
import all Mathlib.Tactic.CancelDenoms.Core
import all Mathlib.Tactic.Linarith.Lemmas
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Ineq
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Topology.Algebra.Module.ModuleTopology
import all Mathlib.Topology.Algebra.Order.Field
import all Mathlib.Topology.Algebra.Ring.Real
import all Mathlib.Topology.MetricSpace.Basic
import all Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import all Mathlib.Topology.Metrizable.Basic
import all Mathlib.Topology.Order.OrderClosed
import all Mathlib.Topology.VectorBundle.Constructions

public section

section

set_option autoImplicit false
noncomputable section
open Set Manifold Filter
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
open scoped TopologicalSpace.Opens

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

private theorem incoming_footprint_point_smoothEmbedding
    {H : ObservedHistory.{u}} {first last : Fin (H.eventCount + 1)} {hle : first ≤ last}
    {s : ℝ} {G : (H.stage last).IncomingSlab (H.time last) s}
    {K : Set G.terminalRegularOpen}
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x.val))
    {L : G.TerminalLimitMetric} {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (hinside : range N.chart ⊆ interior K) :
    IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞
      (fun x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ =>
        H.backwardSurvivorIncomingFootprintPoint first last hle G K htrace (N.chart x)
          (hinside (mem_range_self x))) := by
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingFootprint first last hle G K)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingDomain first last hle G)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_intoOpen
    DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorDomain first last hle)
  apply DifferentialGeometry.Topology.Manifold.isSmoothEmbedding_fromOpen
    DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel G.terminalRegularOpen
  exact N.chart_smooth

theorem exists_historical_pullback_solution_from_incoming_slab
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (K : Set G.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x.val))
    (hinside : range N.chart ⊆ interior K)
    {θ : ℝ} (hθ : 0 ≤ θ) (hstart : H.time first ≤ s - θ / N.scale) :
    ∃ (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
      (hΦ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
      (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorIncomingFootprint first last hle G K))
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)
        (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)),
      H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Φ = N.chart ∧
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ)) ∧ S.metric 0 = N.normalizedMetric ∧
      (∀ t, S.metric t = localPullMetric
        (scaleMetric N.scale N.scale_pos (gflow (s + t / N.scale))) Φ hΦ) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      ∀ t ∈ Icc (H.time last) s,
        gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K) := by
  obtain ⟨gflow, hslabs, hlast, hterminal, hjoint, hsol⟩ :=
    H.exists_backwardSurvivorIncomingFootprint_isSolutionOn first last hle G L hinit K
  let Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K := fun x =>
    H.backwardSurvivorIncomingFootprintPoint first last hle G K htrace (N.chart x)
      (hinside (mem_range_self x))
  have hΦs : IsSmoothEmbedding DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ := by
    exact incoming_footprint_point_smoothEmbedding htrace N hinside
  have hΦ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ := fun x =>
    DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq
      (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, Module.finrank_prod]) (hΦs.isImmersion.isImmersionAt x)
  have hmap : H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Φ = N.chart := by
    funext x
    exact H.backwardSurvivorIncomingFootprintMap_point first last hle G K htrace (N.chart x)
      (hinside (mem_range_self x))
  let D := Analysis.TimeInterval.RealTimeInterval.closed (H.time first) s
    ((H.time_strictMono.monotone hle).trans G.lt.le)
  let T : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K) := { metric := gflow }
  let U := parabolicSolution T s N.scale N.scale_pos
  have hU : IsSolutionOn U _ := isSolutionOn_parabolicClosedWindow T hsol N.scale_pos hθ
    (fun t ht => ⟨hstart.trans ht.1, ht.2⟩)
    (fun t ht => ⟨hstart.trans_lt ht.1, ht.2⟩)
  let S := U.localPullback Φ hΦ
  refine ⟨Φ, hΦ, gflow, S, hmap, hU.localPullback Φ hΦ, ?_, ?_, hslabs, hlast⟩
  · change localPullMetric (scaleMetric N.scale N.scale_pos
      (gflow (s + 0 / N.scale))) Φ hΦ = N.normalizedMetric
    rw [zero_div, add_zero]
    calc
      localPullMetric (scaleMetric N.scale N.scale_pos (gflow s)) Φ hΦ =
          localPullMetric (scaleMetric N.scale N.scale_pos
            (localPullMetric L.metric
              (H.backwardSurvivorIncomingFootprintMap first last hle G K)
              (H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K))) Φ hΦ := by
        rw [hterminal]
      _ = N.normalizedMetric := by
        let f : H.backwardSurvivorIncomingFootprint first last hle G K → G.terminalRegularOpen :=
          H.backwardSurvivorIncomingFootprintMap first last hle G K
        have hf : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f :=
          H.backwardSurvivorIncomingFootprintMap_isLocalDiffeomorph first last hle G K
        have hmapf : f ∘ Φ = N.chart := by simpa only [f] using hmap
        exact N.pullback_normalizedMetric f hf Φ hΦ hmapf
  · intro t
    rfl

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

open scoped NNReal

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

theorem exists_historical_pullback_solution_from_incoming_slab_with_scalar_bounds
    (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
    {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
    (hinit : G.flow.metric (H.time last) = H.initialMetric last)
    {δ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ k)
    (K : Set G.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (Surgery.Topology.BackwardPointTrace H first last hle x.val))
    (hinside : range N.chart ⊆ interior K)
    {θ : ℝ} (hθ : 0 ≤ θ) (hstart : H.time first ≤ s - θ / N.scale)
    {q : ℝ} {C : ℝ≥0}
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
        q < (H.event j).incoming.flow.scalar t x →
        |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
          C * (H.event j).incoming.flow.scalar t x ^ 2)
    (hfinal : ∀ x : (H.stage last).Carrier, ∀ t ∈ Ioo (H.time last) s,
      q < G.flow.scalar t x →
      |derivWithin (fun v => G.flow.scalar v x) (Iic t) t| ≤ C * G.flow.scalar t x ^ 2)
    {phi : ℝ → ℝ} (hphi : Continuous phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) phi)
    (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) phi) :
    ∃ (Φ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → H.backwardSurvivorIncomingFootprint first last hle G K)
      (hΦ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ)
      (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorIncomingFootprint first last hle G K))
      (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel)
        (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)),
      H.backwardSurvivorIncomingFootprintMap first last hle G K ∘ Φ = N.chart ∧
      IsSolutionOn S (Analysis.TimeInterval.RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ)) ∧ S.metric 0 = N.normalizedMetric ∧
      (∀ t, S.metric t = localPullMetric
        (scaleMetric N.scale N.scale_pos (gflow (s + t / N.scale))) Φ hΦ) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
            (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
              (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ t ∈ Icc (H.time last) s,
        gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K)) ∧
      (∀ v ∈ Ioo (-θ) 0, ∀ x : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ, q / N.scale < S.scalar v x →
        |derivWithin (fun w => S.scalar w x) (Iic v) v| ≤ C * S.scalar v x ^ 2) ∧
      Perelman.PhiAlmostNonnegative S (Icc (-θ) 0)
        (DifferentialGeometry.Analysis.rescalePinchingFunction N.scale phi) := by
  obtain ⟨F, hF, gflow, S, hmap, hS, hzero, hmetric, hslabs, hlast⟩ :=
    H.exists_historical_pullback_solution_from_incoming_slab first last hle G L hinit
      N K htrace hinside hθ hstart
  refine ⟨F, hF, gflow, S, hmap, hS, hzero, hmetric, hslabs, hlast, ?_, ?_⟩
  · intro v hv x hhigh
    exact H.abs_derivWithin_scalar_parabolic_backwardSurvivorIncomingFootprint_le
      first last hle G L K gflow hslabs hlast F hF S N.scale_pos (fun t _ => hmetric t)
      hS Ioo_subset_Icc_self hstart hbound hfinal hv x hhigh
  · exact H.phiAlmostNonnegative_parabolic_backwardSurvivorIncomingFootprint_localPullback
      first last hle G L K gflow hslabs hlast hphi hpinch hpinchFinal N.scale_pos hstart
      F hF S (fun t _ => hmetric t)

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end
end

set_option autoImplicit false
noncomputable section
open Set Filter Bundle
open DifferentialGeometry.Geometry.Metric.Convergence DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection.MetricCompatibility.Tensor
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

section
variable {H : EventData.ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {last : Fin (H.eventCount + 1)} {hle : first ≤ last}
  {s : ℝ} {J : (H.stage last).IncomingSlab (H.time last) s} {L : J.TerminalLimitMetric}

private theorem prospective_historical_normalized_pullback_overlap
    {δ₀ δ₁ δ₂ : ℝ} {k : ℕ} (N : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck L.metric δ₀ k)
    (hδ₁ : δ₀ ≤ δ₁) (hδ₂ : δ₀ ≤ δ₂) (hδ₁' : δ₁ < 1) (hδ₂' : δ₂ < 1)
    (K₁ K₂ : Set J.terminalRegularOpen)
    (Φ₁ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁ → H.backwardSurvivorIncomingFootprint first last hle J K₁)
    (Φ₂ : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂ → H.backwardSurvivorIncomingFootprint first last hle J K₂)
    (hΦ₁ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ₁)
    (hΦ₂ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Φ₂)
    (hmap₁ : H.backwardSurvivorIncomingFootprintMap first last hle J K₁ ∘ Φ₁ = (N.monoDelta hδ₁ hδ₁').chart)
    (hmap₂ : H.backwardSurvivorIncomingFootprintMap first last hle J K₂ ∘ Φ₂ = (N.monoDelta hδ₂ hδ₂').chart)
    (G₁ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingFootprint first last hle J K₁))
    (G₂ : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (H.backwardSurvivorIncomingFootprint first last hle J K₂))
    (hslabs₁ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G₁ t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle J)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle J K₁))
    (hslabs₂ : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G₂ t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
          (H.backwardSurvivorIncomingDomain first last hle J)).restrictOpen
            (H.backwardSurvivorIncomingFootprint first last hle J K₂))
    (hlast₁ : ∀ t ∈ Icc (H.time last) (s), G₁ t =
      (H.backwardSurvivorIncomingMetric first last hle J L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle J K₁))
    (hlast₂ : ∀ t ∈ Icc (H.time last) (s), G₂ t =
      (H.backwardSurvivorIncomingMetric first last hle J L t).restrictOpen
        (H.backwardSurvivorIncomingFootprint first last hle J K₂))
    {t : ℝ} (ht : t ∈ Icc (H.time first) (s)) :
    (localPullMetric (scaleMetric N.scale N.scale_pos (G₁ t)) Φ₁ hΦ₁).restrictOpenOfSubset
        (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁ ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂ ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁) =
      (localPullMetric (scaleMetric N.scale N.scale_pos (G₂ t)) Φ₂ hΦ₂).restrictOpenOfSubset
        (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁ ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂ ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂) := by
  let U := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁ ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂
  let ι₁ : U → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁ := TopologicalSpace.Opens.inclusion inf_le_left
  let ι₂ : U → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂ := TopologicalSpace.Opens.inclusion inf_le_right
  have hι₁ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ ι₁ :=
    fun x => DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (fun y : U => (inf_le_left : U ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁) y.property)
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U x)
  have hι₂ : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel ∞ ι₂ :=
    fun x => DifferentialGeometry.isLocalDiffeomorphAt_subtypeCodRestrict
      (fun y : U => (inf_le_right : U ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂) y.property)
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U x)
  have hcomp : H.backwardSurvivorIncomingFootprintMap first last hle J K₁ ∘ (Φ₁ ∘ ι₁) =
      H.backwardSurvivorIncomingFootprintMap first last hle J K₂ ∘ (Φ₂ ∘ ι₂) := by
    funext x
    have h₁ := congrFun hmap₁ (ι₁ x)
    have h₂ := congrFun hmap₂ (ι₂ x)
    exact h₁.trans h₂.symm
  have heq := H.localPullMetric_backwardSurvivorIncomingFootprint_eq K₁ K₂ G₁ G₂
    hslabs₁ hslabs₂ hlast₁ hlast₂ (Φ₁ ∘ ι₁) (Φ₂ ∘ ι₂)
    (DifferentialGeometry.isLocalDiffeomorph_comp hΦ₁ hι₁)
    (DifferentialGeometry.isLocalDiffeomorph_comp hΦ₂ hι₂) hcomp ht
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hh := congrArg (fun g => g.inner x v w) heq
  have hd₁ (v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x) :
      mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ₁ ∘ ι₁) x v =
        mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ₁ (ι₁ x) v := by
    rw [mfderiv_comp_apply x (hΦ₁.contMDiff.mdifferentiableAt (by decide))
      (hι₁.contMDiff.mdifferentiableAt (by decide))]
    change (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ₁ (ι₁ x))
      ((mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel
        (TopologicalSpace.Opens.inclusion inf_le_left : U → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₁) x) v) = _
    rw [DifferentialGeometry.mfderiv_opens_incl]
    rfl
  have hd₂ (v : TangentSpace DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel x) :
      mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (Φ₂ ∘ ι₂) x v =
        mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ₂ (ι₂ x) v := by
    rw [mfderiv_comp_apply x (hΦ₂.contMDiff.mdifferentiableAt (by decide))
      (hι₂.contMDiff.mdifferentiableAt (by decide))]
    change (mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel Φ₂ (ι₂ x))
      ((mfderiv DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel
        (TopologicalSpace.Opens.inclusion inf_le_right : U → DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ₂) x) v) = _
    rw [DifferentialGeometry.mfderiv_opens_incl]
    rfl
  simp only [localPullMetric_inner, hd₁, hd₂] at hh
  change N.scale * _ = N.scale * _
  exact congrArg (N.scale * ·) hh

end

variable (H : ℕ → EventData.ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
  (first : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, first i ≤ last i)
  (s : ℕ → ℝ)
  (J : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
  (L : ∀ i, (J i).TerminalLimitMetric)
  (hinit : ∀ i, (J i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i))
  (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδ1 : ∀ n, δ n < 1)
  (hδlim : Tendsto δ atTop (𝓝 0))
  (eps : ℕ → ℝ) (order : ℕ → ℕ)
  (O : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L i).metric (eps i) (order i))
  (heps : Tendsto eps atTop (𝓝 0)) (horder : Tendsto order atTop atTop)
  (offset : ℕ → ℕ) (hoffset : offset 0 = 0)
  (hprecision : ∀ n j, eps (j + offset n) ≤ δ n)
  {k : ℕ} (hk : ∀ i, k ≤ order i)
  (N : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L i).metric (δ 0) k)
  (hN : ∀ i, N i = ((O i).monoDelta
    (by simpa only [hoffset, Nat.add_zero] using hprecision 0 i) (hδ1 0)).lowerOrder (hk i))
  (Footprint : ∀ n j, Set (J (j + offset n)).terminalRegularOpen)
  (htrace : ∀ n j x, x ∈ Footprint n j → Nonempty (BackwardPointTrace
    (H (j + offset n)) (first (j + offset n)) (last (j + offset n))
    (hle (j + offset n)) x.val))
  (hinside : ∀ n j, range ((O (j + offset n)).monoDelta (hprecision n j) (hδ1 n)).chart ⊆
    interior (Footprint n j))
  (hstart2 : ∀ i, (H i).time (first i) ≤ s i - 2 / (O i).scale)
  (C : ℝ≥0) (qPhysical : ℕ → ℝ)
  (hq : ∀ᶠ i in atTop, qPhysical i / (O i).scale ≤ 1)
  (hscale : Tendsto (fun i => (O i).scale) atTop atTop)
  (hderivative : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    ∀ x : ((H i).stage j.castSucc).Carrier,
    ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
      qPhysical i < ((H i).event j).incoming.flow.scalar t x →
      |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * ((H i).event j).incoming.flow.scalar t x ^ 2)
  (hfinal : ∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (s i),
    qPhysical i < (J i).flow.scalar t x →
    |derivWithin (fun v => (J i).flow.scalar v x) (Iic t) t| ≤ C * (J i).flow.scalar t x ^ 2)
  {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
  (hpinching : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    Perelman.PhiAlmostNonnegative ((H i).event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ)) phi)
  (hpinchFinal : ∀ i, Perelman.PhiAlmostNonnegative (J i).flow
    (Ico ((H i).time (last i)) (s i)) phi)

include heps horder hprecision hN htrace hinside hstart2 hinit hderivative hfinal hphi hpinching hpinchFinal in
private theorem exists_same_chart_prospective_historical_rows_from_survivor_footprints :
    ∃ (K : ∀ i, Set (J i).terminalRegularOpen)
      (Phi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0) → (H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))
      (hPhi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Phi i))
      (G : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)))
      (S : ∀ n, ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))),
      (∀ i, (H i).backwardSurvivorIncomingFootprintMap (first i) (last i) (hle i) (J i) (K i) ∘ Phi i =
        (N i).chart) ∧
      (∀ n i, IsSolutionOn (S n i) (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num))) ∧
      (∀ i, (S 0 i).metric 0 = (N i).normalizedMetric) ∧
      (∀ i t, (S 0 i).metric t = localPullMetric
        (scaleMetric (N i).scale (N i).scale_pos
          (G i (s i + t / (N i).scale))) (Phi i) (hPhi i)) ∧
      (∀ i (j : Fin (H i).eventCount) (hf : first i ≤ j.castSucc)
        (hl : j.succ ≤ (last i)),
        ∀ t ∈ Icc ((H i).time j.castSucc) ((H i).time j.succ),
          G i t = (((H i).backwardSurvivorSlabMetric (first i) (last i)
            (hle i) j hf hl t).restrictOpen
            ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (J i))).restrictOpen
              ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i t, t ∈ Icc ((H i).time (last i)) (s i) →
        G i t = ((H i).backwardSurvivorIncomingMetric (first i) (last i) (hle i) (J i) (L i) t).restrictOpen
          ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i, (H i).time (first i) ≤ s i - (N i).scale⁻¹) ∧
      (∀ n, MetricCInfConvergenceOnCompacts
        (fun i => (S n i).metric 0)
        (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
        (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))) ∧
      (∀ n m t, t ∈ Icc (-2 : ℝ) 0 →
        (fun i => ((S n (i - offset n)).metric t).restrictOpenOfSubset
          (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n))) =ᶠ[atTop]
        (fun i => ((S m (i - offset m)).metric t).restrictOpenOfSubset
          (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m)))) ∧
      (∀ n, ∀ A : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)), IsCompact A → ∀ᶠ i in atTop,
        ∀ x ∈ A, ∀ t ∈ Ioo (-2 : ℝ) 0,
          qPhysical (i + offset n) / (O (i + offset n)).scale < (S n i).scalar t x →
          |derivWithin (fun s => (S n i).scalar s x) (Iic t) t| ≤
            C * (S n i).scalar t x ^ 2) ∧
      (∀ n, ∀ᶠ i in atTop, Perelman.PhiAlmostNonnegative (S n i)
        (Icc (-2 : ℝ) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction (N (i + offset n)).scale phi)) := by
  classical
  obtain ⟨tail, rfl⟩ : ∃ tail : ℕ → ℕ, offset = fun n => Nat.casesOn n 0 tail := by
    refine ⟨fun n => offset (n + 1), funext ?_⟩
    intro n
    cases n with
    | zero => exact hoffset
    | succ n => rfl
  let offset : ℕ → ℕ := fun n => Nat.casesOn n 0 tail
  have hrow (n j : ℕ) := (H (j + offset n)).exists_historical_pullback_solution_from_incoming_slab_with_scalar_bounds
    (first (j + offset n)) (last (j + offset n)) (hle (j + offset n))
    (J (j + offset n)) (L (j + offset n)) (hinit (j + offset n))
    ((O (j + offset n)).monoDelta (hprecision n j) (hδ1 n))
    (Footprint n j) (htrace n j) (hinside n j) (by norm_num : (0 : ℝ) ≤ 2)
    (hstart2 (j + offset n)) (hderivative (j + offset n)) (hfinal (j + offset n))
    hphi.contDiff.continuous (hpinching (j + offset n)) (hpinchFinal (j + offset n))
  choose F hF GG SS hmap hS hzero hmetric hslabs hlast hderiv hpinch using hrow
  have hNscale (i : ℕ) : (N i).scale = (O i).scale :=
    congrArg (fun A : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L i).metric (δ 0) k => A.scale) (hN i)
  have hNchart (i : ℕ) : (N i).chart =
      ((O i).monoDelta (by simpa only [hoffset,Nat.add_zero] using hprecision 0 i) (hδ1 0)).chart := by
    exact congrArg (fun A : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L i).metric (δ 0) k => A.chart) (hN i)
  have hNmetric (i : ℕ) : (N i).normalizedMetric =
      ((O i).monoDelta (by simpa only [hoffset,Nat.add_zero] using hprecision 0 i) (hδ1 0)).normalizedMetric := by
    exact congrArg (fun A : DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L i).metric (δ 0) k => A.normalizedMetric) (hN i)
  let K : ∀ i, Set (J i).terminalRegularOpen := fun i => Footprint 0 i
  let F0 : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0) → (H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i) := fun i => F 0 i
  have hF0 : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (F0 i) := fun i => hF 0 i
  let G0 : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)) := fun i => GG 0 i
  refine ⟨K,F0,hF0,G0,SS,?_,hS,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [hNchart]
    exact hmap 0 i
  · intro i
    exact (hzero 0 i).trans (hNmetric i).symm
  · intro i t
    rw [hN]
    exact hmetric 0 i t
  · intro i j hf hl t ht
    exact hslabs 0 i j hf hl t ht
  · intro i t ht
    exact hlast 0 i t ht
  · intro i
    rw [hNscale,inv_eq_one_div]
    have hleDiv : 1 / (O i).scale ≤ 2 / (O i).scale :=
      div_le_div_of_nonneg_right (by norm_num) (O i).scale_pos.le
    exact (hstart2 i).trans (sub_le_sub_left hleDiv _)
  · intro n A hA
    have htail : Tendsto (fun j : ℕ => j + offset n) atTop atTop := tendsto_add_atTop_nat _
    have hc := DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck.metricCInfConvergenceOn_restrict_of_precision_tendsto_zero
      (fun j => O (j + offset n)) (hprecision n) (heps.comp htail) (horder.comp htail) A
    intro p eta heta
    obtain ⟨j0,hj0⟩ := hc p eta heta
    refine ⟨j0,fun j hj => ?_⟩
    change metricDerivNormSupOn A p ((SS n j).metric 0) _ _ < eta
    rw [hzero n j]
    exact hj0 j hj
  · intro n m t ht
    filter_upwards [eventually_ge_atTop (max (offset n) (offset m))] with j hj
    have hjn : offset n ≤ j := (le_max_left _ _).trans hj
    have hjm : offset m ≤ j := (le_max_right _ _).trans hj
    have hn : j - offset n + offset n = j := Nat.sub_add_cancel hjn
    have hm : j - offset m + offset m = j := Nat.sub_add_cancel hjm
    have hnmetric := congrArg
      (fun g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) =>
        g.restrictOpenOfSubset
          (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)))
      (hmetric n (j - offset n) t)
    have hmmetric := congrArg
      (fun g : SmoothRiemannianMetric DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m)) =>
        g.restrictOpenOfSubset
          (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m)))
      (hmetric m (j - offset m) t)
    let jn := j - offset n
    let jm := j - offset m
    have htime : s j + t / (O j).scale ∈
        Icc ((H j).time (first j)) (s j) := by
      have hlo : -2 / (O j).scale ≤ t / (O j).scale :=
        div_le_div_of_nonneg_right ht.1 (O j).scale_pos.le
      have hhi : t / (O j).scale ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht.2 (O j).scale_pos.le
      constructor
      · exact (hstart2 j).trans (by
          simpa only [sub_eq_add_neg, neg_div] using add_le_add (le_refl (s j)) hlo)
      · exact add_le_of_nonpos_right hhi
    have hrowsame : ∀ (an am : ℕ) (hpn : eps an ≤ δ n) (hpm : eps am ≤ δ m),
        an = j → am = j →
        ∀ (Kn : Set (J an).terminalRegularOpen)
          (Km : Set (J am).terminalRegularOpen)
          (Fn : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) → (H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn)
          (Fm : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) → (H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)
          (hFn : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Fn)
          (hFm : IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ Fm)
          (Gn : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn))
          (Gm : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
            ((H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)),
          ((H an).backwardSurvivorIncomingFootprintMap (first an) (last an) (hle an) (J an) Kn ∘ Fn =
            ((O an).monoDelta hpn (hδ1 n)).chart) →
          ((H am).backwardSurvivorIncomingFootprintMap (first am) (last am) (hle am) (J am) Km ∘ Fm =
            ((O am).monoDelta hpm (hδ1 m)).chart) →
          (∀ (r : Fin (H an).eventCount) (hf : first an ≤ r.castSucc)
            (hl : r.succ ≤ (last an)), ∀ u ∈ Icc ((H an).time r.castSucc) ((H an).time r.succ),
              Gn u = (((H an).backwardSurvivorSlabMetric (first an) (last an)
                (hle an) r hf hl u).restrictOpen ((H an).backwardSurvivorIncomingDomain (first an) (last an) (hle an) (J an))).restrictOpen
                  ((H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn)) →
          (∀ (r : Fin (H am).eventCount) (hf : first am ≤ r.castSucc)
            (hl : r.succ ≤ (last am)), ∀ u ∈ Icc ((H am).time r.castSucc) ((H am).time r.succ),
              Gm u = (((H am).backwardSurvivorSlabMetric (first am) (last am)
                (hle am) r hf hl u).restrictOpen ((H am).backwardSurvivorIncomingDomain (first am) (last am) (hle am) (J am))).restrictOpen
                  ((H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)) →
          (∀ u ∈ Icc ((H an).time (last an)) (s an),
            Gn u = ((H an).backwardSurvivorIncomingMetric (first an) (last an) (hle an) (J an) (L an) u).restrictOpen
              ((H an).backwardSurvivorIncomingFootprint (first an) (last an) (hle an) (J an) Kn)) →
          (∀ u ∈ Icc ((H am).time (last am)) (s am),
            Gm u = ((H am).backwardSurvivorIncomingMetric (first am) (last am) (hle am) (J am) (L am) u).restrictOpen
              ((H am).backwardSurvivorIncomingFootprint (first am) (last am) (hle am) (J am) Km)) →
          (localPullMetric (scaleMetric (O an).scale (O an).scale_pos
              (Gn (s an + t / (O an).scale))) Fn hFn).restrictOpenOfSubset
                (inf_le_left : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n)) =
            (localPullMetric (scaleMetric (O am).scale (O am).scale_pos
              (Gm (s am + t / (O am).scale))) Fm hFm).restrictOpenOfSubset
                (inf_le_right : DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ n) ⊓ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m) ≤ DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ m)) := by
      intro an am hpn hpm han ham
      have hsame : an = am := han.trans ham.symm
      cases hsame
      intro Kn Km Fn Fm hFn hFm Gn Gm hmapn hmapm hslabn hslabm hlastn hlastm
      exact prospective_historical_normalized_pullback_overlap (O an) hpn hpm (hδ1 n) (hδ1 m)
        Kn Km Fn Fm hFn hFm hmapn hmapm Gn Gm hslabn hslabm hlastn hlastm
        (Eq.mpr (congrArg (fun i : ℕ => s i + t / (O i).scale ∈
          Icc ((H i).time (first i)) (s i)) han) htime)
    apply hnmetric.trans
    apply Eq.trans (b := _)
    · exact hrowsame (jn + offset n) (jm + offset m) (hprecision n jn) (hprecision m jm)
        hn hm (Footprint n jn) (Footprint m jm) (F n jn) (F m jm) (hF n jn) (hF m jm)
        (GG n jn) (GG m jm) (hmap n jn) (hmap m jm) (hslabs n jn) (hslabs m jm)
        (hlast n jn) (hlast m jm)
    · exact hmmetric.symm
  · intro n A hA
    exact Eventually.of_forall fun j x hx t ht hh => hderiv n j t ht x hh
  · intro n
    apply Eventually.of_forall
    intro j
    rw [hNscale]
    exact hpinch n j

include hδ hδlim heps horder hprecision hN htrace hinside hstart2 hinit hderivative hfinal
  hphi hpinching hpinchFinal hq hscale in
private theorem exists_subsequence_prospective_historical_neck_recognition :
    ∃ (K : ∀ i, Set (J i).terminalRegularOpen)
      (Phi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0) → (H i).backwardSurvivorIncomingFootprint
        (first i) (last i) (hle i) (J i) (K i))
      (hPhi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Phi i))
      (G : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)))
      (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0)))
      (rho : ℕ → ℕ),
      StrictMono rho ∧
      (∀ i, (H i).backwardSurvivorIncomingFootprintMap
        (first i) (last i) (hle i) (J i) (K i) ∘ Phi i = (N i).chart) ∧
      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num))) ∧
      (∀ i, (S i).metric 0 = (N i).normalizedMetric) ∧
      (∀ i t, (S i).metric t = localPullMetric
        (scaleMetric (N i).scale (N i).scale_pos (G i (s i + t / (N i).scale)))
        (Phi i) (hPhi i)) ∧
      (∀ i (j : Fin (H i).eventCount) (hf : first i ≤ j.castSucc) (hl : j.succ ≤ last i),
        ∀ t ∈ Icc ((H i).time j.castSucc) ((H i).time j.succ),
          G i t = (((H i).backwardSurvivorSlabMetric (first i) (last i)
            (hle i) j hf hl t).restrictOpen
            ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (J i))).restrictOpen
              ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i t, t ∈ Icc ((H i).time (last i)) (s i) →
        G i t = ((H i).backwardSurvivorIncomingMetric
          (first i) (last i) (hle i) (J i) (L i) t).restrictOpen
          ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ A : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0)), IsCompact A → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          metricDerivNormSupOn A p ((S (rho i)).metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0))) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0))) < η) ∧
      ∀ᶠ i in atTop,
        ∃ Z : (b : ℕ) → Icc (-1 : ℝ) 0 →
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0)) ∞ 2,
          (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
            metricTensorField ((S (rho i)).metric t) x -
              metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0))) x) (Icc (-1 : ℝ) 0) v.1) ∧
          ∃ η : ℝ, η < δ 0 ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest (δ 0),
              let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0))
              Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  obtain ⟨K,Phi,hPhi,G,S,hmap,hS,hzero,hmetric,hslabs,hlast,hstart,hterminal,hcompat,hderiv,hpinch⟩ :=
    exists_same_chart_prospective_historical_rows_from_survivor_footprints H last first hle s J L
      hinit δ hδ1 eps order O heps horder offset hoffset hprecision hk N hN Footprint htrace
      hinside hstart2 C qPhysical hderivative hfinal hphi hpinching hpinchFinal
  have hNscale (i : ℕ) : (N i).scale = (O i).scale := by rw [hN]; rfl
  have hscaleN : Tendsto (fun i => (N i).scale) atTop atTop := by
    simpa only [hNscale] using hscale
  obtain ⟨rho,hrho,hconv⟩ :=
    exists_subsequence_converges_to_shrinkingCylinder_on_subinterval_of_scalar_deriv_bound
      hδ hδlim S hS (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2) Subset.rfl Subset.rfl hterminal offset hcompat
      C (fun i => qPhysical i / (O i).scale) (fun i => (N i).scale) hq
      (fun i => (N i).scale_pos) hscaleN hderiv hphi hpinch
  have hc : ∀ A : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0)), IsCompact A → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
      ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
        metricDerivNormSupOn A p ((S 0 (rho i)).metric t)
          ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
            (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0))) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer (δ 0))) < η := by
    simpa only [hoffset, Nat.sub_zero] using hconv 0
  refine ⟨K,Phi,hPhi,G,S 0,rho,hrho,hmap,hS 0,hzero,hmetric,hslabs,hlast,hc,?_⟩
  apply eventually_exists_neck_time_difference_jets_of_spatial_convergence
    (hδ 0) (by norm_num : (-2 : ℝ) < -1) k (fun i => S 0 (rho i))
    (fun i => hS 0 (rho i)) Subset.rfl Subset.rfl
  intro A hA r eta heta
  obtain ⟨j,hj⟩ := hc A hA r eta heta
  refine ⟨j,fun i hi t ht => hj i hi t ⟨?_,ht.2⟩⟩
  linarith [ht.1]

end DifferentialGeometry.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem exists_prospective_neck_convergence_of_growing_source_traces
    (H : ℕ → EventData.ObservedHistory.{u}) (last : ∀ i, Fin ((H i).eventCount + 1))
  (first : ∀ i, Fin ((H i).eventCount + 1)) (hle : ∀ i, first i ≤ last i)
  (s : ℕ → ℝ)
  (J : ∀ i, ((H i).stage (last i)).IncomingSlab ((H i).time (last i)) (s i))
  (L : ∀ i, (J i).TerminalLimitMetric)
  (hinit : ∀ i, (J i).flow.metric ((H i).time (last i)) = (H i).initialMetric (last i))
  {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
  (eps : ℕ → ℝ) (order : ℕ → ℕ)
  (O : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L i).metric (eps i) (order i))
  (heps : Tendsto eps atTop (𝓝 0)) (horder : Tendsto order atTop atTop)
  (hprecision0 : ∀ i, eps i ≤ δ)
  {k : ℕ} (hk : ∀ i, k ≤ order i)
  (N : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.NormalizedNeck (L i).metric δ k)
  (hN : ∀ i, N i = ((O i).monoDelta
    (hprecision0 i) hδ1).lowerOrder (hk i))
  (radius : ℕ → ℝ) (hradius : Tendsto radius atTop atTop)
  (hfit0 : ∀ i, δ⁻¹ + 1 ≤ radius i)
  (htrace : ∀ i x, x ∈ (O i).chart '' {z | -(radius i) ≤ z.val.2 ∧ z.val.2 ≤ radius i} →
    Nonempty (BackwardPointTrace (H i) (first i) (last i) (hle i) x.val))
  (hstart2 : ∀ i, (H i).time (first i) ≤ s i - 2 / (O i).scale)
  (C : ℝ≥0) (q : ℝ)
  (hscale : Tendsto (fun i => (O i).scale) atTop atTop)
  (hderivative : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    ∀ x : ((H i).stage j.castSucc).Carrier,
    ∀ t ∈ Ioo ((H i).time j.castSucc) ((H i).time j.succ),
      q < ((H i).event j).incoming.flow.scalar t x →
      |derivWithin (fun v => ((H i).event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * ((H i).event j).incoming.flow.scalar t x ^ 2)
  (hfinal : ∀ i x, ∀ t ∈ Ioo ((H i).time (last i)) (s i),
    q < (J i).flow.scalar t x →
    |derivWithin (fun v => (J i).flow.scalar v x) (Iic t) t| ≤ C * (J i).flow.scalar t x ^ 2)
  {phi : ℝ → ℝ} (hphi : DifferentialGeometry.Analysis.AdmissiblePinchingFunction phi)
  (hpinching : ∀ i (j : Fin (H i).eventCount), first i ≤ j.castSucc → j.succ ≤ last i →
    Perelman.PhiAlmostNonnegative ((H i).event j).incoming.flow
      (Ico ((H i).time j.castSucc) ((H i).time j.succ)) phi)
  (hpinchFinal : ∀ i, Perelman.PhiAlmostNonnegative (J i).flow
    (Ico ((H i).time (last i)) (s i)) phi) :
    ∃ (K : ∀ i, Set (J i).terminalRegularOpen)
      (Phi : ∀ i, DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ → (H i).backwardSurvivorIncomingFootprint
        (first i) (last i) (hle i) (J i) (K i))
      (hPhi : ∀ i, IsLocalDiffeomorph DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ (Phi i))
      (G : ∀ i, ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i)))
      (S : ℕ → DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ))
      (rho : ℕ → ℕ),
      StrictMono rho ∧
      (∀ i, (H i).backwardSurvivorIncomingFootprintMap
        (first i) (last i) (hle i) (J i) (K i) ∘ Phi i = (N i).chart) ∧
      (∀ i, IsSolutionOn (S i) (Analysis.TimeInterval.RealTimeInterval.closed (-2) 0 (by norm_num))) ∧
      (∀ i, (S i).metric 0 = (N i).normalizedMetric) ∧
      (∀ i t, (S i).metric t = localPullMetric
        (scaleMetric (N i).scale (N i).scale_pos (G i (s i + t / (N i).scale)))
        (Phi i) (hPhi i)) ∧
      (∀ i (j : Fin (H i).eventCount) (hf : first i ≤ j.castSucc) (hl : j.succ ≤ last i),
        ∀ t ∈ Icc ((H i).time j.castSucc) ((H i).time j.succ),
          G i t = (((H i).backwardSurvivorSlabMetric (first i) (last i)
            (hle i) j hf hl t).restrictOpen
            ((H i).backwardSurvivorIncomingDomain (first i) (last i) (hle i) (J i))).restrictOpen
              ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ i t, t ∈ Icc ((H i).time (last i)) (s i) →
        G i t = ((H i).backwardSurvivorIncomingMetric
          (first i) (last i) (hle i) (J i) (L i) t).restrictOpen
          ((H i).backwardSurvivorIncomingFootprint (first i) (last i) (hle i) (J i) (K i))) ∧
      (∀ A : Set (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ), IsCompact A → ∀ p : ℕ, ∀ η : ℝ, 0 < η →
        ∃ j : ℕ, ∀ i ≥ j, ∀ t ∈ Icc (-(3 / 2 : ℝ)) 0,
          metricDerivNormSupOn A p ((S (rho i)).metric t)
            ((DifferentialGeometry.RicciFlow.shrinkingCylinderMetric (E := DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) t).restrictOpen
              (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) (DifferentialGeometry.Geometry.Neck.StaticCap.roundCylinderMetric.restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) < η) ∧
      ∀ᶠ i in atTop,
        ∃ Z : (b : ℕ) → Icc (-1 : ℝ) 0 →
          DifferentialGeometry.Geometry.TensorField.Coordinates.Field.Tensor0SField (I := DifferentialGeometry.Geometry.Neck.StaticCap.NeckCylinderModel) (M := DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ) ∞ 2,
          (∀ b v x, Z b v x = iteratedDerivWithin b (fun t =>
            metricTensorField ((S (rho i)).metric t) x -
              metricTensorField ((DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨min t 0, (min_le_right t 0).trans_lt zero_lt_one⟩).restrictOpen
                  (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)) x) (Icc (-1 : ℝ) 0) v.1) ∧
          ∃ η : ℝ, η < δ ∧ ∀ r q : ℕ, r + 2 * q ≤ k →
            ∀ v : Icc (-1 : ℝ) 0, ∀ x ∈ DifferentialGeometry.Geometry.Neck.StaticCap.neckClosedTest δ,
              let g := (DifferentialGeometry.Geometry.Neck.StaticCap.shrinkingCylinderMetric
                ⟨v.1, v.2.2.trans_lt zero_lt_one⟩).restrictOpen (DifferentialGeometry.Geometry.Neck.StaticCap.neckBuffer δ)
              Real.sqrt (DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.normSq0S g x (r + 2)
                (cylinderTensorCovDeriv g (Z q v) r x)) ≤ η := by
  let d : ℕ → ℝ := fun n => Nat.casesOn n δ (fun m => δ / ((m : ℝ) + 2))
  have hd : ∀ n, 0 < d n := by
    intro n
    cases n with
    | zero => exact hδ
    | succ n =>
      exact div_pos hδ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) (by norm_num))
  have hd1 : ∀ n, d n < 1 := by
    intro n
    cases n with
    | zero => exact hδ1
    | succ n =>
      exact (div_lt_one (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n)
        (by norm_num : (0 : ℝ) < 2))).2
          (hδ1.trans (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2)
            (le_add_of_nonneg_left (Nat.cast_nonneg n))))
  have hdlim : Tendsto d atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop (R := ℝ))
    apply (hh.const_div_atTop δ).congr'
    apply Eventually.of_forall
    intro n
    cases n with
    | zero => simp [d]
    | succ n =>
      dsimp only [d]
      rw [Nat.cast_succ, add_assoc, one_add_one_eq_two]
  have htail (n : ℕ) : ∃ m : ℕ, ∀ j, m ≤ j → eps j ≤ d n ∧ (d n)⁻¹ + 1 ≤ radius j := by
    have hp : ∀ᶠ j in atTop, eps j ≤ d n :=
      (heps.eventually (Iio_mem_nhds (hd n))).mono fun j hj => hj.le
    have hr : ∀ᶠ j in atTop, (d n)⁻¹ + 1 ≤ radius j :=
      hradius.eventually (eventually_ge_atTop _)
    exact eventually_atTop.1 (hp.and hr)
  choose tail htail using htail
  let offset : ℕ → ℕ := fun n => Nat.casesOn n 0 (fun m => tail (m+1))
  have hoffset : offset 0 = 0 := rfl
  have hprecision : ∀ n j, eps (j + offset n) ≤ d n := by
    intro n j
    cases n with
    | zero => exact hprecision0 j
    | succ n => exact (htail (n+1) (j + offset (n+1)) (Nat.le_add_left _ _)).1
  have hfit : ∀ n j, (d n)⁻¹ + 1 ≤ radius (j + offset n) := by
    intro n j
    cases n with
    | zero => exact hfit0 j
    | succ n => exact (htail (n+1) (j + offset (n+1)) (Nat.le_add_left _ _)).2
  let K : ∀ n j, Set (J (j + offset n)).terminalRegularOpen :=
    fun n j => (O (j + offset n)).chart ''
      {z | -(radius (j + offset n)) ≤ z.val.2 ∧ z.val.2 ≤ radius (j + offset n)}
  have hinside : ∀ n j, range ((O (j + offset n)).monoDelta (hprecision n j) (hd1 n)).chart ⊆
      interior (K n j) := by
    intro n j x hx
    obtain ⟨z, rfl⟩ := hx
    dsimp [K]
    rw [(O (j + offset n)).interior_image_closedSlab]
    refine ⟨TopologicalSpace.Opens.inclusion
      (DifferentialGeometry.Geometry.Neck.neckBuffer_le_of_le (O (j + offset n)).delta_pos (hprecision n j)) z, ?_, rfl⟩
    constructor
    · change -(radius (j + offset n)) < z.val.2
      apply (neg_le_neg (hfit n j)).trans_lt
      simpa only [neg_add, sub_eq_add_neg] using z.property.1
    · change z.val.2 < radius (j + offset n)
      exact z.property.2.trans_le (hfit n j)
  have hqevent : ∀ᶠ i in atTop, q / (O i).scale ≤ 1 := by
    filter_upwards [hscale.eventually (eventually_gt_atTop q)] with i hi
    exact (div_le_one (O i).scale_pos).2 hi.le
  exact exists_subsequence_prospective_historical_neck_recognition H last first hle s J L hinit
    d hd hd1 hdlim eps order O heps horder offset hoffset hprecision hk N hN K
    (fun n j => htrace (j + offset n)) hinside hstart2 C (fun _ => q) hqevent hscale
    hderivative hfinal hphi hpinching hpinchFinal

end DifferentialGeometry.RicciFlow.Surgery.Topology
