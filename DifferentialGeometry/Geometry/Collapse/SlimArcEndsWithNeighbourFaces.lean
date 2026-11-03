module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPieceExit

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

variable {W : CompactCarrier.{0}} {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W}
  {Cu : CuspCores W E}

theorem ArcEnds.exists_of_ends3 {pieceSet : Set W.Carrier}
    {slice : Bool → Set W.Carrier}
    (Q : Bool → Option (NeighbourFace Z Cu) → (W.Carrier → ℝ) → Prop)
    (h : ∀ b : Bool, ∃ (k : Option (NeighbourFace Z Cu)) (fn : W.Carrier → ℝ)
        (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, k = some F → slice b = neighbourSet F) ∧
      (k = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (k = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near) ∧
      (k = none → ∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      (k = none → slice b = {x | x ∈ near ∧ fn x = 0}) ∧
      (k = none → pieceSet ∩ near = {x | x ∈ near ∧ fn x ≤ 0}) ∧
      Q b k fn) :
    ∃ ends : ArcEnds Z Cu pieceSet slice, ∀ b, Q b (ends.kind b) (ends.fn b) := by
  choose k fn near h1 h2 h3 h4 h5 h6 h7 using h
  exact ⟨{
    kind := k
    fn := fn
    near := near
    shared_eq := fun b F hk => h1 b F hk
    near_interior := fun b hk => h2 b hk
    fn_smooth := fun b hk => h3 b hk
    fn_regular := fun b hk => h4 b hk
    fn_level := fun b hk => h5 b hk
    fn_eq := fun b hk => h6 b hk }, fun b => h7 b⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
