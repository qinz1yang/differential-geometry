module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistoricalScalarDerivative
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorNormalizedPinching
public import DifferentialGeometry.Geometry.Neck.NormalizedLift
public import DifferentialGeometry.Geometry.Flow.RicciFlow.EventData
public import DifferentialGeometry.Geometry.Submanifold.EqualDimensionImmersion
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

open Set Bundle Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology NNReal

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable {H : ObservedHistory.{u}} {first : Fin (H.eventCount + 1)}
  {i : Fin H.eventCount} {hle : first ≤ i.castSucc}

theorem NormalizedNeck.exists_historical_pullback_solution
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck (H.event i).terminal.metric δ k)
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (hinside : range N.chart ⊆ interior K)
    {θ : ℝ} (hθ : 0 ≤ θ) (hstart : H.time first ≤ H.time i.succ - θ / N.scale) :
    ∃ (Φ : neckBuffer δ → H.backwardSurvivorFootprintInterior first i hle K)
      (hΦ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ)
      (G : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorFootprintInterior first i hle K))
      (S : SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ)
        (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ))),
      H.backwardSurvivorFootprintMap first i hle K ∘ Φ = N.chart ∧
      IsSolutionOn S ∧ S.base.metric 0 = N.normalizedMetric ∧
      (∀ t, S.base.metric t = localPullMetric
        (scaleMetric N.scale N.scale_pos (G (H.time i.succ + t / N.scale))) Φ hΦ) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K) := by
  let Φ := H.backwardSurvivorFootprintLift first i hle K htrace N.chart hinside
  have hsm := H.backwardSurvivorFootprintLift_isSmoothEmbedding first i hle K htrace N.chart hinside N.chart_smooth
  have hΦ := fun x =>
    DifferentialGeometry.Geometry.isLocalDiffeomorphAt_of_isImmersionAt_of_finrank_eq
      (by simp [ThreeSpace, Module.finrank_prod]) (hsm.isImmersion.isImmersionAt x)
  obtain ⟨G, hslabs, hlast, hterminal, _, hsol⟩ :=
    H.exists_backwardSurvivorFootprint_isSolutionOn first i hle K
  let D := RealTimeInterval.closed (H.time first) (H.time i.succ)
    (H.time_strictMono.monotone (hle.trans i.castSucc_lt_succ.le))
  let T : SolutionOn (I := ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K) D := { base.metric := G }
  let U := T.parabolicClosedWindow (H.time i.succ) N.scale θ N.scale_pos hθ
  have hU := isSolutionOn_parabolicClosedWindow T hsol N.scale_pos hθ
    (fun t ht => ⟨hstart.trans ht.1, ht.2⟩)
    (fun t ht => ⟨hstart.trans_lt ht.1, ht.2⟩)
  let S := U.localPullback Φ hΦ
  refine ⟨Φ, hΦ, G, S, rfl, hU.localPullback Φ hΦ, ?_, fun _ => rfl, hslabs, hlast⟩
  change localPullMetric (scaleMetric N.scale N.scale_pos
    (G (H.time i.succ + 0 / N.scale))) Φ hΦ = N.normalizedMetric
  rw [zero_div, add_zero, hterminal]
  exact N.pullback_normalizedMetric _ _ Φ hΦ rfl

theorem NormalizedNeck.exists_historical_pullback_solution_with_scalar_bounds
    {δ : ℝ} {k : ℕ} (N : NormalizedNeck (H.event i).terminal.metric δ k)
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (htrace : ∀ x ∈ K, Nonempty (BackwardPointTrace H first i.castSucc hle x.val))
    (hinside : range N.chart ⊆ interior K)
    {θ : ℝ} (hθ : 0 ≤ θ) (hstart : H.time first ≤ H.time i.succ - θ / N.scale)
    {q : ℝ} {C : ℝ≥0}
    (hbound : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      ∀ x : (H.stage j.castSucc).Carrier, ∀ t ∈ Ioo (H.time j.castSucc) (H.time j.succ),
      q < (H.event j).incoming.flow.scalar t x →
      |derivWithin (fun v => (H.event j).incoming.flow.scalar v x) (Iic t) t| ≤
        C * (H.event j).incoming.flow.scalar t x ^ 2)
    {Phi : ℝ → ℝ} (hPhi : Continuous Phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi) :
    ∃ (Φ : neckBuffer δ → H.backwardSurvivorFootprintInterior first i hle K)
      (hΦ : IsLocalDiffeomorph NeckCylinderModel ThreeModel ∞ Φ)
      (G : ℝ → SmoothRiemannianMetric ThreeModel (H.backwardSurvivorFootprintInterior first i hle K))
      (S : SolutionOn (I := NeckCylinderModel) (M := neckBuffer δ)
        (RealTimeInterval.closed (-θ) 0 (neg_nonpos.mpr hθ))),
      H.backwardSurvivorFootprintMap first i hle K ∘ Φ = N.chart ∧
      IsSolutionOn S ∧ S.base.metric 0 = N.normalizedMetric ∧
      (∀ t, S.base.metric t = localPullMetric
        (scaleMetric N.scale N.scale_pos (G (H.time i.succ + t / N.scale))) Φ hΦ) ∧
      (∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
        ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
          G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
            (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
              (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
        G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
          (H.backwardSurvivorFootprintInterior first i hle K)) ∧
      (∀ s ∈ Ioo (-θ) 0, ∀ x : neckBuffer δ, q / N.scale < S.scalar s x →
        |derivWithin (fun v => S.scalar v x) (Iic s) s| ≤ C * S.scalar s x ^ 2) ∧
      Perelman.PhiAlmostNonnegative S (Icc (-θ) 0)
        (DifferentialGeometry.Analysis.rescalePinchingFunction N.scale Phi) := by
  obtain ⟨F,hF,G,S,hmap,hS,hzero,hmetric,hslabs,hlast⟩ :=
    N.exists_historical_pullback_solution K htrace hinside hθ hstart
  refine ⟨F,hF,G,S,hmap,hS,hzero,hmetric,hslabs,hlast,?_,?_⟩
  · intro s hs x hhigh
    exact H.abs_derivWithin_scalar_parabolic_backwardSurvivorFootprint_le first i hle
      K G hslabs hlast F hF S N.scale_pos (fun t _ => hmetric t) hS
      Ioo_subset_Icc_self hstart hbound hs x hhigh
  · exact H.phiAlmostNonnegative_parabolic_backwardSurvivorFootprint_localPullback
      first i hle K G hslabs hlast hPhi hpinch N.scale_pos hstart
      F hF S (fun t _ => hmetric t)

end DifferentialGeometry.RicciFlow.Surgery.Topology

end
