import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.ForwardWindowDef
import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.RmSurvivor
import DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Topology.HistorySurvivorFirstLoss
import DifferentialGeometry.Geometry.Hyperbolic.FiniteVolumeModel
import DifferentialGeometry.Geometry.Collapse.LocalExport.BoundaryRimBaseSmooth

set_option autoImplicit false

noncomputable section

open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Topology
  DifferentialGeometry.RicciFlow.Surgery.Topology DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Hyperbolic DifferentialGeometry.Geometry.Collapse
  DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.RicciFlow.LongTime
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

private theorem exists_lift_on_open_of_smoothEmbedding (H : FiniteVolumeHyperbolicModel.{u})
    (K : ObservedHistory.{u}) (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    [hne : Nonempty (K.backwardSurvivorDomain first last hle)]
    (J : H.Carrier → (K.stage first).Carrier) (V : TopologicalSpace.Opens H.Carrier)
    (hJ : ContMDiffOn (𝓡 3) ThreeModel ∞ J V)
    (hA : ∀ p ∈ V, ∃ x : K.backwardSurvivorDomain first last hle,
      K.backwardSurvivorMap first last hle first le_rfl hle x = J p) :
    ∃ φ : H.Carrier → K.backwardSurvivorDomain first last hle,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧
      ∀ p ∈ V, K.backwardSurvivorMap first last hle first le_rfl hle (φ p) = J p := by
  classical
  let σ := K.backwardSurvivorMap first last hle first le_rfl hle
  let φ : H.Carrier → K.backwardSurvivorDomain first last hle := fun p =>
    Function.invFun σ (J p)
  have hσ : IsSmoothEmbedding (𝓡 3) ThreeModel ∞ σ :=
    K.backwardSurvivorMap_isSmoothEmbedding first last hle first le_rfl hle
  refine ⟨φ, ?_, ?_⟩
  · intro p hp
    have hJp : ContMDiffAt (𝓡 3) ThreeModel ∞ J p :=
      hJ.contMDiffAt (V.isOpen.mem_nhds hp)
    have hev : ∀ᶠ x in 𝓝 p, J x ∈ Set.range σ := by
      filter_upwards [V.isOpen.mem_nhds hp] with x hx
      obtain ⟨y, hy⟩ := hA x hx
      exact ⟨y, hy⟩
    exact (DifferentialGeometry.Geometry.Collapse.contMDiffAt_invFun_comp hσ hJp hev).contMDiffWithinAt
  · intro p hp
    obtain ⟨y, hy⟩ := hA p hp
    exact Function.invFun_eq (show J p ∈ Set.range σ from ⟨y, hy⟩)

theorem exists_lift_on_open (H : FiniteVolumeHyperbolicModel.{u}) (K : ObservedHistory.{u})
    (first last : Fin (K.eventCount + 1)) (hle : first ≤ last)
    (J : H.Carrier → (K.stage first).Carrier) (V : TopologicalSpace.Opens H.Carrier)
    (hJ : ContMDiffOn (𝓡 3) ThreeModel ∞ J V) (hnon : (V : Set H.Carrier).Nonempty)
    (hA : ∀ p ∈ V, ∃ x : K.backwardSurvivorDomain first last hle,
      K.backwardSurvivorMap first last hle first le_rfl hle x = J p) :
    ∃ φ : H.Carrier → K.backwardSurvivorDomain first last hle,
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ V ∧
      ∀ p ∈ V, K.backwardSurvivorMap first last hle first le_rfl hle (φ p) = J p := by
  obtain ⟨p₀, hp₀⟩ := hnon
  obtain ⟨x₀, -⟩ := hA p₀ hp₀
  exact exists_lift_on_open_of_smoothEmbedding H K first last hle (hne := ⟨x₀⟩) J V hJ hA

end DifferentialGeometry.RicciFlow.LongTime
