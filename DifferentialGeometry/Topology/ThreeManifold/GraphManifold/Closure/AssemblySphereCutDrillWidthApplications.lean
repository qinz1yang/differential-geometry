import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.AssemblySphereCutDrillWidth
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Closure.RegularFibreOpenSaturatedTube

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem exists_regularFibreTube_relativeWidth {W : CompactCarrier.{u}}
    (G : RawGraphPresentation W) (i : Fin G.components.count) :
    ∃ (φ : PartialDiffeomorph (𝓘(ℝ, ℂ).prod (𝓡 1)) G.cutCarrier.model
        (PlaneLift.{u} × Circle) G.cutCarrier.Carrier ∞)
      (h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source)
      (hI : φ.target ⊆ G.cutCarrier.interior),
      φ.target ⊆ G.components.piece i ∧
      ∃ (δ : ℝ) (hδ : 0 < δ), δ ≤ 1 ∧
        (∀ j, (shrinkHalfCollar hδ (G.pairing.leftCollar j)).target ⊆
          (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2})ᶜ) ∧
        (∀ j, (shrinkHalfCollar hδ (G.pairing.rightCollar j)).target ⊆
          (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2})ᶜ) ∧
        (∀ j, (shrinkHalfCollar hδ (G.cutExternal.collar j)).target ⊆
          (φ '' {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2})ᶜ) ∧
        (∀ j, (shrinkHalfCollar hδ (G.external.collar j)).target ⊆
          (G.transportRegularFibreTube φ h3 hI ''
            {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 2})ᶜ) := by
  obtain ⟨β, φ, hβ, hsource, htarget, -⟩ := (G.fibration i).exists_openSaturatedRegularFibreTube
  have h3 : {p : PlaneLift.{u} × Circle | ‖p.1.down‖ ≤ 3} ⊆ φ.source := by
    intro p hp
    rw [hsource]
    exact ⟨hβ hp, mem_univ p.2⟩
  have hI : φ.target ⊆ G.cutCarrier.interior := fun x hx => (htarget hx).2
  exact ⟨φ, h3, hI, fun x hx => (htarget hx).1, exists_fibreRelativeWidth G φ h3 hI⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
