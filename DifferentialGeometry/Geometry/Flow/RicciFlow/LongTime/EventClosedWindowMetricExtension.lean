module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Order.Interval.Set.IsoIoo
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalTimeExtension
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFlow
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay
public import DifferentialGeometry.Analysis.Calculus.Derivative.ProductTest
public import DifferentialGeometry.Analysis.Integration.ChangeOfVariables.Quadratic
public import DifferentialGeometry.Geometry.Connection.ParallelTransport.Alternating
public import DifferentialGeometry.Analysis.LinearAlgebra.FinrankIdentities
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TracedRegionAncientLimitData
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.Module.Defs
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Analysis.Normed.Group.Constructions
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.Algebra.Ring.Real

public section


set_option autoImplicit false

noncomputable section

open Set Bundle Filter
open DifferentialGeometry
open DifferentialGeometry.RicciFlow DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

theorem localPull_extendedMetric_ident {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    {G : P.IncomingSlab a s} (L : G.TerminalLimitMetric)
    {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
    [T2Space N] (ψ : N → G.terminalRegularOpen)
    (hψ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ψ)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N) {c : ℝ}
    (hbefore : ∀ v, c ≤ v → v < s →
      g v = localPullMetric ((G.flow.metric v).restrictOpen G.terminalRegularOpen) ψ hψ)
    (hterm : g s = localPullMetric L.metric ψ hψ) :
    ∀ v ∈ Icc c s, g v = localPullMetric (L.extendedMetric v) ψ hψ := by
  intro v hv
  rcases lt_or_eq_of_le hv.2 with hvs | hvs
  · rw [hbefore v hv.1 hvs, L.extendedMetric_before hvs]
  · subst hvs
    rw [hterm, L.extendedMetric_terminal]

theorem chartGramMatrix_closedWindow_extended {P : DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.{u}} {a s : ℝ}
    {G : P.IncomingSlab a s} (L : G.TerminalLimitMetric)
    {N : Type*} [TopologicalSpace N] [ChartedSpace DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace N] [IsManifold DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ N]
    [T2Space N] (ψ : N → G.terminalRegularOpen)
    (hψ : IsLocalDiffeomorph DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ ψ)
    (g : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel N) {c : ℝ} (hac : a ≤ c) (hcs : c < s)
    (hbefore : ∀ v, c ≤ v → v < s →
      g v = localPullMetric ((G.flow.metric v).restrictOpen G.terminalRegularOpen) ψ hψ)
    (hterm : g s = localPullMetric L.metric ψ hψ)
    (x₀ : N) (i k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × N => DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix (g q.1) x₀ q.2 i k)
      (Icc c s ×ˢ (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x₀).baseSet) := by
  have hid := localPull_extendedMetric_ident L ψ hψ g hbefore hterm
  refine DifferentialGeometry.Geometry.Metric.Family.chartGramMatrix_joint_contMDiffOn_of_pullback L.extendedMetric (Icc c s)
    (L.extendedMetric_jointContMDiffOn hac hcs) g ψ hψ.contMDiff ?_ x₀ i k
  intro t ht x u w
  rw [hid t ht, localPullMetric_inner]

theorem survivorSlab_closedWindowGram (H : EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (i : Fin H.eventCount)
    (hf : first ≤ i.castSucc) (hl : i.succ ≤ last) {c : ℝ} (hc : H.time i.castSucc ≤ c)
    (hcs : c < H.time i.succ)
    (x₀ : H.backwardSurvivorDomain first last hle) (j k : Fin (Module.finrank ℝ DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod DifferentialGeometry.Topology.Manifold.Background.ThreeModel) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × H.backwardSurvivorDomain first last hle =>
        DifferentialGeometry.Geometry.Metric.Coordinates.chartGramMatrix
          (H.backwardSurvivorSlabMetric first last hle i hf hl q.1) x₀ q.2 j k)
      (Icc c (H.time i.succ) ×ˢ
        (trivializationAt DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace (TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel) x₀).baseSet) :=
  chartGramMatrix_closedWindow_extended (H.event i).terminal
    (H.backwardSurvivorTerminalMap first last hle i hf hl)
    (H.backwardSurvivorTerminalMap_isLocalDiffeomorph first last hle i hf hl)
    (H.backwardSurvivorSlabMetric first last hle i hf hl) hc hcs
    (fun v _ hv => by
      change localPullMetric _ _ _ = localPullMetric _ _ _
      rw [(H.event i).terminal.extendedMetric_before hv])
    (by
      change localPullMetric _ _ _ = localPullMetric _ _ _
      rw [DifferentialGeometry.Topology.ThreeManifold.EventData.OrientedThreeStage.IncomingSlab.TerminalLimitMetric.extendedMetric_terminal])
    x₀ j k

end DifferentialGeometry.RicciFlow.LongTime
