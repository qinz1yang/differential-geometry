module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1GluingSmoothApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1ModelNormalForm

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped ContDiff Topology Manifold

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem CycleNormalForm.exists_solidTorus_map {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X] {len : ℕ} {ε : ℝ} {U : Set X}
    (N : CycleNormalForm I X len ε U) (hlen : 0 < len) :
    ∃ F : solidTorusSet.{u} → X, ContMDiff (𝓡∂ 3) I ∞ F ∧ Injective F ∧
      (∀ p, Injective (mfderiv (𝓡∂ 3) I F p)) ∧ range F = U :=
  exists_map_of_cycleNormalForms N (modelCycleNormalForm.{u} hlen N.ε_pos N.ε_le)

theorem BallHandleCycle.nonempty_diffeomorph_of_cycleNormalForm {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) {ε : ℝ}
    (N : CycleNormalForm W.model W.Carrier C.len ε (range C.union.map)) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
      C.union.Piece) :=
  C.nonempty_diffeomorph_of_cycleNormalForms N (modelCycleNormalForm.{u} C.len_pos N.ε_pos N.ε_le)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
