module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1GluingApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1GluingSmooth

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

section Glued

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {len : ℕ} {ε : ℝ} {U : Set X}
  (N : CycleNormalForm I X len ε U) (N₀ : ModelCycleNormalForm.{u} len ε)

theorem gluedMap_comp_ball (k : Fin len) :
    (gluedMap N N₀ ∘ fun x : ClosedCell 3 => (⟨N₀.ball k x, N₀.ball_mem k x⟩ :
      solidTorusSet.{u})) = N.ball k :=
  funext fun x => transfer_ball N₀.toCycleNormalForm N k x (N₀.ball_mem k x)

theorem gluedMap_comp_handle (k : Fin len) :
    (gluedMap N N₀ ∘ fun q : ClosedCell 2 × Icc (0 : ℝ) 1 => (⟨N₀.handle k q, N₀.handle_mem k q⟩ :
      solidTorusSet.{u})) = N.handle k :=
  funext fun q => transfer_handle N₀.toCycleNormalForm N k q (N₀.handle_mem k q)

end Glued

theorem BallHandleCycle.nonempty_diffeomorph_of_cycleNormalForms {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) {ε : ℝ}
    (N : CycleNormalForm W.model W.Carrier C.len ε (range C.union.map))
    (N₀ : ModelCycleNormalForm.{u} C.len ε) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
      C.union.Piece) := by
  obtain ⟨F, hF, hinj, hd, hrange⟩ := exists_map_of_cycleNormalForms N N₀
  exact C.nonempty_diffeomorph_of_range_eq F hF hinj hd hrange

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
