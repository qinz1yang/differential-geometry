module

public import DifferentialGeometry.Geometry.Curvature.CurvatureOperator
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingPullback
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorIncoming
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalPinching
public import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.PinchingScaling
import all Mathlib.Algebra.Module.Pi
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Analysis.Normed.Group.Defs
import all Mathlib.Analysis.Normed.Group.Real
import all Mathlib.Analysis.RCLike.Lemmas
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Geometry.Manifold.LocalDiffeomorph
import all Mathlib.Order.Notation
import all Mathlib.Topology.MetricSpace.ProperSpace

public section

set_option autoImplicit false
noncomputable section
open Set Manifold
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.EventData.ObservedHistory
open scoped DifferentialGeometry.RicciFlow.Surgery.Topology

universe u
variable (H : ObservedHistory.{u}) (first last : Fin (H.eventCount + 1)) (hle : first ≤ last)
  {s : ℝ} (G : (H.stage last).IncomingSlab (H.time last) s) (L : G.TerminalLimitMetric)
  (K : Set G.terminalRegularOpen)
  (gflow : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel
    (H.backwardSurvivorIncomingFootprint first last hle G K))
  (hslabs : ∀ (j : Fin H.eventCount) (hf : first ≤ j.castSucc) (hl : j.succ ≤ last),
    ∀ t ∈ Icc (H.time j.castSucc) (H.time j.succ),
      gflow t = ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G)).restrictOpen
          (H.backwardSurvivorIncomingFootprint first last hle G K))
  (hlast : ∀ t ∈ Icc (H.time last) s,
    gflow t = (H.backwardSurvivorIncomingMetric first last hle G L t).restrictOpen
      (H.backwardSurvivorIncomingFootprint first last hle G K))
  {Phi : ℝ → ℝ} (hPhi : Continuous Phi)
  (hpinch : ∀ j : Fin H.eventCount, first ≤ j.castSucc → j.succ ≤ last →
    Perelman.PhiAlmostNonnegative (H.event j).incoming.flow
      (Ico (H.time j.castSucc) (H.time j.succ)) Phi)
  (hpinchFinal : Perelman.PhiAlmostNonnegative G.flow (Ico (H.time last) s) Phi)

include hslabs hlast hPhi hpinch hpinchFinal in
theorem curvatureOperatorLowerBoundAt_backwardSurvivorIncomingFootprint
    {t : ℝ} (ht : t ∈ Icc (H.time first) s) :
    ∀ x : H.backwardSurvivorIncomingFootprint first last hle G K,
      curvatureOperatorLowerBoundAt (gflow t) x (metricAlgebraicCurvatureTensorAt (gflow t) x)
        (Phi (metricScalarAt (gflow t) x)) := by
  by_cases hlasttime : H.time last ≤ t
  · rw [hlast t ⟨hlasttime, ht.2⟩]
    exact DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_restrictOpen (H.backwardSurvivorIncomingMetric first last hle G L t)
      (H.backwardSurvivorIncomingFootprint first last hle G K) Phi
      (DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_localPullMetric (L.extendedMetric t)
        (H.backwardSurvivorIncomingMap first last hle G)
        (H.backwardSurvivorIncomingMap_isLocalDiffeomorph first last hle G) Phi
        (L.extendedMetric_curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative
          hPhi hpinchFinal ⟨hlasttime, ht.2⟩))
  · have hti : t < H.time last := lt_of_not_ge hlasttime
    let tH : Icc (0 : ℝ) H.horizon :=
      ⟨t, (H.time_nonneg first).trans ht.1, hti.le.trans (H.time_le_horizon_at last)⟩
    let k := H.activeStage tH
    have hk : k < last := by
      apply H.time_strictMono.lt_iff_lt.mp
      exact (H.activeStage_time_le tH).trans_lt hti
    have hkfirst : first ≤ k := H.le_activeStage tH first ht.1
    let j : Fin H.eventCount := ⟨k.val, by have := last.isLt; change k.val < H.eventCount; omega⟩
    have hf : first ≤ j.castSucc := hkfirst
    have hl : j.succ ≤ last := hk
    have htj : t ∈ Icc (H.time j.castSucc) (H.time j.succ) := by
      refine ⟨H.activeStage_time_le tH, ?_⟩
      exact (H.activeStage_before_next tH (show k.val < H.eventCount from j.isLt)).le
    rw [hslabs j hf hl t htj]
    exact DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_restrictOpen
      ((H.backwardSurvivorSlabMetric first last hle j hf hl t).restrictOpen
        (H.backwardSurvivorIncomingDomain first last hle G))
      (H.backwardSurvivorIncomingFootprint first last hle G K) Phi
      (DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_restrictOpen (H.backwardSurvivorSlabMetric first last hle j hf hl t)
        (H.backwardSurvivorIncomingDomain first last hle G) Phi
        (DifferentialGeometry.Geometry.Curvature.curvatureOperatorLowerBound_localPullMetric ((H.event j).terminal.extendedMetric t)
          (H.backwardSurvivorTerminalMap first last hle j hf hl)
          (H.backwardSurvivorTerminalMap_isLocalDiffeomorph first last hle j hf hl) Phi
          ((H.event j).terminal.extendedMetric_curvatureOperatorLowerBoundAt_of_phiAlmostNonnegative
            hPhi (hpinch j hf hl) htj)))

include hslabs hlast hPhi hpinch hpinchFinal in
theorem phiAlmostNonnegative_parabolic_backwardSurvivorIncomingFootprint_localPullback
    {E J M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace J] {I : ModelWithCorners ℝ E J} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace J M] [IsManifold I ∞ M] [T2Space M]
    {Q θ : ℝ} (hQ : 0 < Q) (hstart : H.time first ≤ s - θ / Q)
    (f : M → H.backwardSurvivorIncomingFootprint first last hle G K)
    (hf : IsLocalDiffeomorph I DifferentialGeometry.Topology.Manifold.Background.ThreeModel ∞ f)
    (S : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := I) (M := M))
    (hmetric : ∀ v ∈ Icc (-θ) 0,
      S.metric v = localPullMetric (scaleMetric Q hQ (gflow (s + v / Q))) f hf) :
    Perelman.PhiAlmostNonnegative S (Icc (-θ) 0) (DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi) := by
  let U0 : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K) :=
    { metric := gflow }
  have hU0 : Perelman.PhiAlmostNonnegative U0 (Icc (H.time first) s) Phi := by
    intro v hv x
    exact H.curvatureOperatorLowerBoundAt_backwardSurvivorIncomingFootprint
      first last hle G L K gflow hslabs hlast hPhi hpinch hpinchFinal hv x
  let U : DifferentialGeometry.Geometry.Metric.SolutionBasic.SolutionFamily (I := DifferentialGeometry.Topology.Manifold.Background.ThreeModel)
      (M := H.backwardSurvivorIncomingFootprint first last hle G K) :=
    { metric := fun v => scaleMetric Q hQ (gflow (s + v / Q)) }
  have hU : Perelman.PhiAlmostNonnegative U (Icc (-θ) 0)
      (DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi) :=
    DifferentialGeometry.RicciFlow.Perelman.PhiAlmostNonnegative.parabolicRescale (S := U0) (S' := U) hQ hU0 hstart
      (fun _ _ => rfl)
  have hp := hU.localPullback f hf
  intro v hv x
  change curvatureOperatorLowerBoundAt (S.metric v) x
    (metricAlgebraicCurvatureTensorAt (S.metric v) x)
    (DifferentialGeometry.Analysis.rescalePinchingFunction Q Phi (metricScalarAt (S.metric v) x))
  rw [hmetric v hv]
  exact hp v hv x

end DifferentialGeometry.RicciFlow.EventData.ObservedHistory
