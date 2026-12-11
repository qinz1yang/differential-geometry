module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.ExteriorWindowBasic
public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ScalarNonnegativeHistory
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

public section

set_option autoImplicit false

noncomputable section

open Set Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem lt_time_succ_of_mem_stageDomain (K : EventData.ObservedHistory.{u}) (i : Fin K.eventCount)
    {ρ : ℝ} (hρ : ρ ∈ K.stageDomain i.castSucc) : ρ < K.time i.succ := by
  rw [EventData.ObservedHistory.stageDomain, Fin.lastCases_castSucc] at hρ
  exact hρ.2

theorem survivorFlow_eq_stage_pullback (K : EventData.ObservedHistory.{u})
    (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorDomain first last hle))
    (hslab : ∀ (i : Fin K.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ t ∈ Icc (K.time i.castSucc) (K.time i.succ),
        G t = K.backwardSurvivorSlabMetric first last hle i hf hl t)
    (hinit : ∀ (j : Fin (K.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last),
      G (K.time j) = K.backwardSurvivorInitialMetric first last hle j hj hl)
    (j : Fin (K.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last) {ρ : ℝ}
    (hρ : ρ ∈ K.stageDomain j) (hρl : ρ ≤ K.time last) :
    G ρ = localPullMetric (K.stageMetric j ρ) (K.backwardSurvivorMap first last hle j hj hl)
      (K.backwardSurvivorMap_isLocalDiffeomorph first last hle j hj hl) := by
  have hleft : K.time j ≤ ρ := EventData.ObservedHistory.time_le_of_mem_stageDomain K (j := j) hρ
  by_cases hρj : ρ = K.time j
  · subst hρj
    rw [hinit j hj hl, K.stageMetric_initial]
    rfl
  · have hlt : K.time j < ρ := lt_of_le_of_ne hleft (Ne.symm hρj)
    have hjl : j ≠ Fin.last K.eventCount := by
      intro hjl
      have : last = j := le_antisymm (hjl ▸ Fin.le_last _) hl
      rw [this] at hρl
      exact absurd hρl (not_le.mpr hlt)
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hjl
    have hil : i.succ ≤ last := Fin.castSucc_lt_iff_succ_le.mp
      (lt_of_le_of_ne hl (by
        intro h
        rw [← h] at hρl
        exact absurd hρl (not_le.mpr hlt)))
    have htt : ρ ∈ Ico (K.time i.castSucc) (K.time i.succ) :=
      ⟨hleft, lt_time_succ_of_mem_stageDomain K i hρ⟩
    have hp := K.backwardSurvivorMap_isLocalDiffeomorph first last hle i.castSucc hj hl
    rw [hslab i hj hil ρ ⟨htt.1, htt.2.le⟩, EventData.ObservedHistory.backwardSurvivorSlabMetric,
      (K.event i).terminal.extendedMetric_before htt.2, EventData.ObservedHistory.stageMetric_castSucc_apply]
    rw [← localPullMetric_subtype_val]
    exact localPullMetric_comp _ _ _ _ _ hp

theorem survivorFlow_inner (K : EventData.ObservedHistory.{u})
    (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    (G : ℝ → SmoothRiemannianMetric DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorDomain first last hle))
    (hslab : ∀ (i : Fin K.eventCount) (hf : first ≤ i.castSucc) (hl : i.succ ≤ last),
      ∀ t ∈ Icc (K.time i.castSucc) (K.time i.succ),
        G t = K.backwardSurvivorSlabMetric first last hle i hf hl t)
    (hinit : ∀ (j : Fin (K.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last),
      G (K.time j) = K.backwardSurvivorInitialMetric first last hle j hj hl)
    (j : Fin (K.eventCount + 1)) (hj : first ≤ j) (hl : j ≤ last) {ρ : ℝ}
    (hρ : ρ ∈ K.stageDomain j) (hρl : ρ ≤ K.time last)
    (y : K.backwardSurvivorDomain first last hle) (V : TangentSpace DifferentialGeometry.Topology.Manifold.Background.ThreeModel y) :
    (G ρ).inner y V V =
        (K.stageMetric j ρ).inner (K.backwardSurvivorMap first last hle j hj hl y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap first last hle j hj hl) y V)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap first last hle j hj hl) y V) ∧
      ricciTensor (G ρ) y V V =
        ricciTensor (K.stageMetric j ρ) (K.backwardSurvivorMap first last hle j hj hl y)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap first last hle j hj hl) y V)
          (mfderiv DifferentialGeometry.Topology.Manifold.Background.ThreeModel DifferentialGeometry.Topology.Manifold.Background.ThreeModel (K.backwardSurvivorMap first last hle j hj hl) y V) := by
  rw [survivorFlow_eq_stage_pullback K first last hle G hslab hinit j hj hl hρ hρl,
    localPullMetric_inner, ricciTensor_localPullMetric]
  exact ⟨rfl, rfl⟩

end DifferentialGeometry.RicciFlow.LongTime
