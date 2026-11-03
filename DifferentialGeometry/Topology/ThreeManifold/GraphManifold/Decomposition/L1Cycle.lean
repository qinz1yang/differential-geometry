module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1CycleNeckData
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1ModelNormalFormApplications
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.L1Necks

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

theorem BallHandleCycle.exists_cycleNormalForm_of_rimProduct {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (hprod : C.RimProduct)
    (hint : ∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) :
    ∃ ε : ℝ, Nonempty (CycleNormalForm W.model W.Carrier C.len ε (range C.union.map)) := by
  obtain ⟨ε, hε, hε', N, hsrc, hdisj, hball, hhandle, hunion, hpieces, hfillet, hprodN, hsb⟩ :=
    C.exists_necks_of_rimProduct hprod hint
  exact ⟨ε, C.cycleNormalForm_of_neckData hε hε' N hsrc hdisj hball hhandle hunion hpieces
    hfillet hprodN hsb⟩

theorem exists_solidTorus_of_ballHandleCycle_of_rimProduct {W : CompactCarrier.{u}}
    (C : BallHandleCycle W) (hprod : C.RimProduct)
    (hint : ∀ k, range (C.ball k).map ⊆ (W.interior : Set W.Carrier)) :
    Nonempty (solidTorusCarrier.{u}.Carrier ≃ₘ⟮solidTorusCarrier.{u}.model, 𝓡∂ 3⟯
      C.union.Piece) := by
  obtain ⟨ε, ⟨N⟩⟩ := C.exists_cycleNormalForm_of_rimProduct hprod hint
  exact C.nonempty_diffeomorph_of_cycleNormalForm N

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
