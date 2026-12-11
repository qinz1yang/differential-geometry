module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFootprint
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncomingPinching
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

theorem curvatureOperatorLowerBoundAt_backwardSurvivorFootprint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
            (H.backwardSurvivorFootprintInterior first i hle K))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    {Phi : ℝ → ℝ} (hPhi : Continuous Phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    {t : ℝ} (ht : t ∈ Icc (H.time first) (H.time i.succ)) :
    ∀ x : H.backwardSurvivorFootprintInterior first i hle K,
      curvatureOperatorLowerBoundAt (G t) x (metricAlgebraicCurvatureTensorAt (G t) x)
        (Phi (metricScalarAt (G t) x)) := by
  by_cases hlasttime : H.time i.castSucc ≤ t
  · rw [hlast t ⟨hlasttime, ht.2⟩]
    apply DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_restrictOpen
    unfold backwardSurvivorTerminalFaceMetric
    apply DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_localPullMetric
    exact (H.event i).terminal.extendedMetric_curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative
      hPhi (hpinch i hle le_rfl) ⟨hlasttime, ht.2⟩
  · have hti : t < H.time i.castSucc := lt_of_not_ge hlasttime
    let tH : Icc (0 : ℝ) H.horizon :=
      ⟨t, (H.time_nonneg first).trans ht.1, ht.2.trans (H.time_le_horizon_at i.succ)⟩
    let k := H.activeStage tH
    have hk : k < i.castSucc := by
      apply H.time_strictMono.lt_iff_lt.mp
      exact (H.activeStage_time_le tH).trans_lt hti
    have hkfirst : first ≤ k := H.le_activeStage tH first ht.1
    let j : Fin H.eventCount := ⟨k.val, by
      have := i.isLt
      change k.val < H.eventCount
      omega⟩
    have hf : first ≤ j.castSucc := hkfirst
    have hl : j.succ ≤ i.castSucc := by
      change k.val + 1 ≤ i.val
      have hki : k.val < i.val := hk
      omega
    have htj : t ∈ Icc (H.time j.castSucc) (H.time j.succ) := by
      refine ⟨H.activeStage_time_le tH, ?_⟩
      exact (H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)).le
    rw [hslabs j hf hl t htj]
    apply DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_restrictOpen
    apply DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_restrictOpen
    unfold backwardSurvivorSlabMetric
    apply DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_localPullMetric
    exact (H.event j).terminal.extendedMetric_curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative
      hPhi (hpinch j hf hk.le) htj

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
end

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

private local instance (K : Set (H.event i).incoming.terminalRegularOpen) :
    SigmaCompactSpace (H.backwardSurvivorFootprintInterior first i hle K) := by
  let : SigmaCompactSpace (H.backwardSurvivorDomain first i.castSucc hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorDomain first i.castSucc hle).isOpen)
  let : SigmaCompactSpace (H.backwardSurvivorTerminalFace first i hle) :=
    isSigmaCompact_iff_sigmaCompactSpace.mp
      (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
        (H.backwardSurvivorTerminalFace first i hle).isOpen)
  exact isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Topology.Compactness.isSigmaCompact_of_isOpen DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K).isOpen)

theorem phiAlmostNonnegative_parabolic_backwardSurvivorFootprint
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
            (H.backwardSurvivorFootprintInterior first i hle K))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    {Phi : ℝ → ℝ} (hPhi : Continuous Phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    {Q θ : ℝ} (hQ : 0 < Q)
    (hstart : H.time first ≤ H.time i.succ - θ / Q)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K))
    (hmetric : ∀ s ∈ Icc (-θ) 0,
      S.metric s = scaleMetric Q hQ (G (H.time i.succ + s / Q))) :
    Perelman.PhiAlmostNonnegative S (Icc (-θ) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi) := by
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K) :=
    { metric := G }
  have hU : Perelman.PhiAlmostNonnegative U (Icc (H.time first) (H.time i.succ)) Phi := by
    intro t ht x
    exact H.curvatureOperatorLowerBoundAt_backwardSurvivorFootprint first i hle K G
      hslabs hlast hPhi hpinch ht x
  exact DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative.parabolicRescale (S := U) (S' := S) hQ hU hstart hmetric

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory

end

set_option autoImplicit false
noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

open Set DifferentialGeometry.Geometry.Curvature
universe u
variable {E F M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace F] {I : ModelWithCorners ℝ E F} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold I ∞ M] [T2Space M]
  (H : ObservedHistory.{u}) (first : Fin (H.eventCount + 1))
  (i : Fin H.eventCount) (hle : first ≤ i.castSucc)

theorem phiAlmostNonnegative_parabolic_backwardSurvivorFootprint_localPullback
    (K : Set (H.event i).incoming.terminalRegularOpen)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
      (H.backwardSurvivorFootprintInterior first i hle K))
    (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ i.castSucc),
      ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
        G t = ((H.backwardSurvivorSlabMetric first i.castSucc hle j hf hl t).restrictOpen
          (H.backwardSurvivorTerminalFace first i hle)).restrictOpen
            (H.backwardSurvivorFootprintInterior first i hle K))
    (hlast : ∀ t ∈ Icc (H.time i.castSucc) (H.time i.succ),
      G t = (H.backwardSurvivorTerminalFaceMetric first i hle t).restrictOpen
        (H.backwardSurvivorFootprintInterior first i hle K))
    {Phi : ℝ → ℝ} (hPhi : Continuous Phi)
    (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.castSucc ≤ i.castSucc →
      Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
        (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
    {Q θ : ℝ} (hQ : 0 < Q)
    (hstart : H.time first ≤ H.time i.succ - θ / Q)
    (f : M → H.backwardSurvivorFootprintInterior first i hle K)
    (hf : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hmetric : ∀ s ∈ Icc (-θ) 0,
      S.metric s = localPullMetric
        (scaleMetric Q hQ (G (H.time i.succ + s / Q))) f hf) :
    Perelman.PhiAlmostNonnegative S (Icc (-θ) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi) := by
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorFootprintInterior first i hle K) :=
    { metric := fun t => scaleMetric Q hQ (G (H.time i.succ + t / Q)) }
  have hp := (H.phiAlmostNonnegative_parabolic_backwardSurvivorFootprint first i hle K G
    hslabs hlast hPhi hpinch hQ hstart U (fun _ _ => rfl)).localPullback f hf
  intro s hs x
  change curvatureOperatorLowerBoundAt (S.metric s) x
    (metricAlgebraicCurvatureTensorAt (S.metric s) x)
    (DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi (metricScalarAt (S.metric s) x))
  rw [hmetric s hs]
  exact hp s hs x

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
