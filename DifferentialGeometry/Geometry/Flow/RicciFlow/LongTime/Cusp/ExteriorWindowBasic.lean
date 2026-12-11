module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.Cusp.SurgeryKernelHistory
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.RicciFlow.Surgery
open scoped Manifold ContDiff
namespace DifferentialGeometry.RicciFlow.LongTime
universe u

instance secondCountable_carrier (S : ThreeManifold.EventData.OrientedThreeStage.{u}) :
    SecondCountableTopology S.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) S.Carrier

instance sigmaCompact_survivorDomain (H : EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) :
    SigmaCompactSpace (H.backwardSurvivorDomain first last hle) := by
  have : SecondCountableTopology (H.stage last).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3))
      (H.stage last).Carrier
  have : LocallyCompactSpace (H.backwardSurvivorDomain first last hle) :=
    (H.backwardSurvivorDomain first last hle).isOpen.locallyCompactSpace
  infer_instance

theorem isOpenEmbedding_survivorMap (H : EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (j : Fin (H.eventCount + 1))
    (hj : first ≤ j) (hl : j ≤ last) :
    Topology.IsOpenEmbedding (H.backwardSurvivorMap first last hle j hj hl) := by
  have h := H.backwardSurvivorMap_isLocalDiffeomorph first last hle j hj hl
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap h.contMDiff.continuous
    (H.backwardSurvivorMap_injective first last hle j hj hl) h.isOpenMap

theorem contMDiff_survivorMap (H : EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (j : Fin (H.eventCount + 1))
    (hj : first ≤ j) (hl : j ≤ last) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (H.backwardSurvivorMap first last hle j hj hl) :=
  (H.backwardSurvivorMap_isLocalDiffeomorph first last hle j hj hl).contMDiff

theorem mfderiv_survivorMap_injective (H : EventData.ObservedHistory.{u})
    (first last : Fin (H.eventCount + 1)) (hle : first ≤ last) (j : Fin (H.eventCount + 1))
    (hj : first ≤ j) (hl : j ≤ last) (x : H.backwardSurvivorDomain first last hle) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (H.backwardSurvivorMap first last hle j hj hl) x) :=
  (H.backwardSurvivorMap_isSmoothEmbedding first last hle j hj hl).isImmersion.mfderiv_injective
    (by decide) x

theorem mfderiv_injective_carrierHomeo {A B : ThreeManifold.EventData.OrientedThreeStage.{u}} (h : A = B)
    {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (f : X → A.Carrier) (x : X) :
    Function.Injective (mfderiv (𝓡 3) (𝓡 3) (fun y => carrierHomeo h (f y)) x) ↔
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x) := by
  subst h
  exact Iff.rfl

end DifferentialGeometry.RicciFlow.LongTime
