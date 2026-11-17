module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.ThreeManifold.PrimeCovering

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold

universe u

local notation "E3" => EuclideanSpace ℝ (Fin 3)

theorem isIrreducible_of_isCoveringMap_of_diffeomorph (P : ConnectedClosedOrientedManifold.{u} 3)
    {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]
    (ψ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3) {p : N → P.Carrier} (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) (hlocal : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ p) :
    ThreeManifold.IsIrreducible P := by
  refine isIrreducible_of_isCoveringMap P (p := p ∘ ψ.symm)
    (hp.comp_homeomorph ψ.symm.toHomeomorph) (hsurj.comp ψ.symm.surjective) ?_
  intro z
  exact (ψ.symm.isLocalDiffeomorph z).comp (𝓡 3) P.Carrier (hlocal (ψ.symm z))

end DifferentialGeometry.Topology.ThreeManifold
