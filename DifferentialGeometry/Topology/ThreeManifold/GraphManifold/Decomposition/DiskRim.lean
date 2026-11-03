module

public import DifferentialGeometry.Topology.Manifold.ClosedDiskRimCollar.Straighten
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskSmale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsRim : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothRim : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem exists_diskIsotopy_to_identity_near_rim_of_fix_rim
    (μ : ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2)
    (hrim : ∀ x ∈ diskRim, μ x = x) :
    ∃ K : ℝ → (ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2),
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun x : ClosedCell 2 × ℝ => K x.2 x.1) ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun x : ClosedCell 2 × ℝ => (K x.2).symm x.1) ∧
      (∀ t, ∀ x ∈ diskRim, K t x = x) ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ t x, t < ε → K t x = μ x) ∧
        ∃ N : Set (ClosedCell 2), IsOpen N ∧ diskRim ⊆ N ∧ ∀ t, ∀ x ∈ N, 1 - ε < t → K t x = x := by
  obtain ⟨K, hK, hKi, hfix, hlo, N, hN, hSN, hhi⟩ :=
    DifferentialGeometry.Topology.Manifold.exists_closedCell_isotopy_to_identity_near_boundary_of_fix_boundary
      (m := 1) μ (fun x hx => hrim x (mem_diskRim_iff.mpr hx))
  refine ⟨K, hK, hKi, fun t x hx => hfix t x (mem_diskRim_iff.mp hx), 1 / 3, by norm_num,
    fun t x ht => hlo t x ht.le, N, hN, fun x hx => hSN (mem_diskRim_iff.mp hx), ?_⟩
  intro t x hx ht
  exact hhi t x hx (by linarith)

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
