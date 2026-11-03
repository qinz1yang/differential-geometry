module

public import DifferentialGeometry.Topology.Connected.LocalFacesFiniteComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n} {A : SmoothDecompositionGeometry W E}
  {D : CutChoice A} {R : CutRows A D}

theorem JunctionRimFacts.circle_cbase_finite_components (G : JunctionRimFacts A D R) :
    ∃ (m : ℕ) (Bc : Fin m → Set R.circle.Base), (∀ i, IsCompact (Bc i)) ∧
      (∀ i, IsConnected (Bc i)) ∧ (∀ i, Bc i ⊆ R.circle.cbase) ∧
      (∀ i, IsClopen (Subtype.val ⁻¹' Bc i : Set R.circle.cbase)) ∧
      (∀ i, ∀ x ∈ Bc i, connectedComponentIn R.circle.cbase x = Bc i) ∧
      Pairwise (Disjoint on Bc) ∧ R.circle.cbase = ⋃ i, Bc i :=
  finite_components_of_local_faces R.circle.cbase_compact
    fun c hc => by
      obtain ⟨U, hcU, L, φ, -, -, hφ, hsurj, hcb⟩ := G.local_faces c hc
      exact ⟨U, hcU, L, φ, fun f hf => (hφ f hf).1, hsurj, hcb⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
