module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.LocalFacesFiniteComponents
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.RegionFiniteComponents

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
  {D : CutChoice A}

theorem CutGeometry.finite_lists (H : CutGeometry A D) :
    (∃ (m : ℕ) (Bc : Fin m → Set H.rows.circle.Base), (∀ i, IsCompact (Bc i)) ∧
      (∀ i, IsConnected (Bc i)) ∧ Pairwise (Disjoint on Bc) ∧
      H.rows.circle.cbase = ⋃ i, Bc i) ∧
    (∃ (m : ℕ) (Bm : Fin m → Set W.Carrier), (∀ i, IsCompact (Bm i)) ∧
      (∀ i, IsConnected (Bm i)) ∧ Pairwise (Disjoint on Bm) ∧ D.M₃ = ⋃ i, Bm i) := by
  obtain ⟨m, Bc, h1, h2, -, -, -, h6, h7⟩ := H.rims.circle_cbase_finite_components
  exact ⟨⟨m, Bc, h1, h2, h6, h7⟩, H.rims.circle_region_finite_components⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
