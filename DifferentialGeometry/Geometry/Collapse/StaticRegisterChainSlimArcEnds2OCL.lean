import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.CarrierTransport74
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SlimPieceExit74
import DifferentialGeometry.Geometry.Boundary.DefiningFunction.RegularLevelSet

set_option autoImplicit false

noncomputable section

open Set Function Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "I3" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))

variable {X : Type} [TopologicalSpace X] [ChartedSpace E3 X] [IsManifold I3 ∞ X]
  {W : CompactCarrier.{0}}

section Free

omit [IsManifold I3 ∞ X] in
theorem exists_freeEnd2 (φ : X ≃ₘ⟮I3, W.model⟯ W.Carrier)
    (hW : W.model.boundary W.Carrier = ∅) {U : Set X} {h : X → ℝ} (hU : IsOpen U)
    (hh : ContMDiffOn I3 𝓘(ℝ, ℝ) ∞ h U)
    (hs : ∀ x ∈ U, Surjective (mfderiv I3 𝓘(ℝ, ℝ) h x)) {A Bf : Set X}
    (hlev : {x | x ∈ U ∧ h x = 0} = Bf) (hside : A ∩ U = {x | x ∈ U ∧ h x ≤ 0}) :
    ∃ near : TopologicalSpace.Opens W.Carrier,
      (near : Set W.Carrier) ⊆ W.interior ∧
      ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ (h ∘ φ.symm) near ∧
      (∀ x ∈ near, (h ∘ φ.symm) x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) (h ∘ φ.symm) x ≠ 0) ∧
      φ '' Bf = {x | x ∈ near ∧ (h ∘ φ.symm) x = 0} ∧
      φ '' A ∩ near = {x | x ∈ near ∧ (h ∘ φ.symm) x ≤ 0} := by
  exact DifferentialGeometry.Geometry.Boundary.exists_regularDefiningFunction_comp_diffeomorph
    φ hW hU hh hs hlev hside

end Free

section Arcs

variable {n : ℕ} {E : BoundaryTori W n} {Z : ZeroDomains W} {Cu : CuspCores W E}

theorem ArcEnds74.exists_of_ends2 {pieceSet : Set W.Carrier}
    {slice : Bool → Set W.Carrier} (Q : Bool → (W.Carrier → ℝ) → Prop)
    (h : ∀ b : Bool, ∃ (k : Option (NeighbourFace Z Cu)) (fn : W.Carrier → ℝ)
        (near : TopologicalSpace.Opens W.Carrier),
      (∀ F, k = some F → slice b = neighbourSet F) ∧
      (k = none → (near : Set W.Carrier) ⊆ W.interior) ∧
      (k = none → ContMDiffOn W.model 𝓘(ℝ, ℝ) ∞ fn near) ∧
      (k = none → ∀ x ∈ near, fn x = 0 → mfderiv W.model 𝓘(ℝ, ℝ) fn x ≠ 0) ∧
      (k = none → slice b = {x | x ∈ near ∧ fn x = 0}) ∧
      (k = none → pieceSet ∩ near = {x | x ∈ near ∧ fn x ≤ 0}) ∧
      (k = none → Q b fn)) :
    ∃ ends : ArcEnds74 Z Cu pieceSet slice, ∀ b, ends.kind b = none → Q b (ends.fn b) := by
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
    fn_eq := fun b hk => h6 b hk }, fun b hk => h7 b hk⟩

end Arcs

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
