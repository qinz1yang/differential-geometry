module

public import DifferentialGeometry.Geometry.Thurston.CyclicFibre
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Module Function DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FlatTorus

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)
open DifferentialGeometry.Geometry.FlatSurface

theorem rawGraphPresentation_of_cyclicAffineCover
    (W : CompactCarrier.{u}) [instW : ConnectedSpace W.Carrier]
    (hboundary : W.model.boundary W.Carrier = ∅)
    (G : Subgroup (E3 ≃ᵃⁱ[ℝ] E3)) (p : E3 → W.Carrier)
    (hp : IsLocalDiffeomorph (𝓡 3) W.model ∞ p) (hs : Surjective p)
    (hrel : ∀ x y, p x = p y ↔ ∃ γ : G, γ.val x = y) {R : ℝ}
    (hdisc : ∀ B : ℝ, Set.Finite {a : G | ‖a.val 0‖ ≤ B})
    (hcov : ∀ x : E3, ∃ k : G, ‖x - k.val 0‖ ≤ R)
    (hfree : ∀ γ : G, γ ≠ 1 → ∀ x : E3, γ.val x ≠ x)
    (hdet : ∀ γ : G,
      0 < LinearMap.det γ.val.linearIsometryEquiv.toLinearEquiv.toLinearMap)
    (hcyclic : IsCyclic (affineLinearHom.comp G.subtype).range) :
    Nonempty (RawGraphPresentation W) := by
  obtain ⟨Q, d, _hdo⟩ := GraphManifold.exists_closedModel_of_boundary_eq_empty W hboundary
  have hp' : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (d ∘ p) := by
    intro x
    exact (hp x).comp (𝓡 3) Q.Carrier (d.isLocalDiffeomorph (p x))
  have hs' : Surjective (d ∘ p) := d.surjective.comp hs
  have hr' (x y : E3) : (d ∘ p) x = (d ∘ p) y ↔ ∃ γ : G, γ.val x = y :=
    d.injective.eq_iff.trans (hrel x y)
  obtain ⟨_ell, _F, _f, _hel, _hprim, _hF, _hdF, _he, _hr, _hFp, hRaw⟩ :=
    exists_torusFibre_of_cyclicDeck Q G (d ∘ p) hp' hs' hr' hdisc hcov hfree hdet hcyclic
  obtain ⟨A⟩ := hRaw
  exact nonempty_rawGraphPresentation_of_carrierDiffeomorph A d.symm

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.FlatTorus
