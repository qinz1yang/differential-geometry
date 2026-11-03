module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.WindowSurvivor

@[expose] public section

set_option autoImplicit false

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.RicciFlow.Surgery.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime
universe u

theorem common_range_lift (K : ObservedHistory.{u}) {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] (S : Set X)
    {f₁ l₁ f₂ l₂ : Fin (K.eventCount + 1)} (o₁ : f₁ ≤ l₁) (o₂ : f₂ ≤ l₂)
    (c : Fin (K.eventCount + 1)) (hc₁ : f₁ ≤ c ∧ c ≤ l₁) (hc₂ : f₂ ≤ c ∧ c ≤ l₂)
    (φ₁ : X → K.backwardSurvivorDomain f₁ l₁ o₁) (φ₂ : X → K.backwardSurvivorDomain f₂ l₂ o₂)
    (h₁ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ₁ S) (h₂ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ₂ S) :
    ∃ (o : max f₁ f₂ ≤ min l₁ l₂)
      (ψ₁ ψ₂ : X → K.backwardSurvivorDomain (max f₁ f₂) (min l₁ l₂) o),
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₁ S ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ ψ₂ S ∧
      (∀ (j : Fin (K.eventCount + 1)) (hj1 : max f₁ f₂ ≤ j) (hj2 : j ≤ min l₁ l₂) (x : X),
        K.backwardSurvivorMap (max f₁ f₂) (min l₁ l₂) o j hj1 hj2 (ψ₁ x) =
          K.backwardSurvivorMap f₁ l₁ o₁ j ((le_max_left _ _).trans hj1)
            (hj2.trans (min_le_left _ _)) (φ₁ x)) ∧
      (∀ (j : Fin (K.eventCount + 1)) (hj1 : max f₁ f₂ ≤ j) (hj2 : j ≤ min l₁ l₂) (x : X),
        K.backwardSurvivorMap (max f₁ f₂) (min l₁ l₂) o j hj1 hj2 (ψ₂ x) =
          K.backwardSurvivorMap f₂ l₂ o₂ j ((le_max_right _ _).trans hj1)
            (hj2.trans (min_le_right _ _)) (φ₂ x)) := by
  have o : max f₁ f₂ ≤ min l₁ l₂ := le_trans (max_le hc₁.1 hc₂.1) (le_min hc₁.2 hc₂.2)
  have hf₁ : f₁ ≤ max f₁ f₂ := le_max_left _ _
  have hl₁ : min l₁ l₂ ≤ l₁ := min_le_left _ _
  have hf₂ : f₂ ≤ max f₁ f₂ := le_max_right _ _
  have hl₂ : min l₁ l₂ ≤ l₂ := min_le_right _ _
  refine ⟨o, fun x => survivorRestrict K o₁ o hf₁ hl₁ (φ₁ x),
    fun x => survivorRestrict K o₂ o hf₂ hl₂ (φ₂ x),
    (contMDiff_survivorRestrict K o₁ o hf₁ hl₁).comp_contMDiffOn h₁,
    (contMDiff_survivorRestrict K o₂ o hf₂ hl₂).comp_contMDiffOn h₂,
    fun j hj1 hj2 x => backwardSurvivorMap_survivorRestrict K o₁ o hf₁ hl₁ j hj1 hj2 (φ₁ x),
    fun j hj1 hj2 x => backwardSurvivorMap_survivorRestrict K o₂ o hf₂ hl₂ j hj1 hj2 (φ₂ x)⟩

end DifferentialGeometry.RicciFlow.LongTime
