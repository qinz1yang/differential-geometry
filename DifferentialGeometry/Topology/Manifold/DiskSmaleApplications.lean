module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskSmale

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.Manifold

local instance diskChartsApp : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothApp : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

theorem exists_diskIsotopy_from_refl_fixing_rim
    (φ : ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2) (N : Set (ClosedCell 2)) (hN : IsOpen N)
    (hrim : ThreeManifold.GraphManifold.diskRim ⊆ N) (hφ : ∀ x ∈ N, φ x = x) :
    ∃ K : ℝ → (ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2),
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ClosedCell 2 × ℝ => K p.2 p.1) ∧
      ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞
        (fun p : ClosedCell 2 × ℝ => (K p.2).symm p.1) ∧
      (∀ t, ∀ x ∈ ThreeManifold.GraphManifold.diskRim, K t x = x) ∧
      ∃ ε : ℝ, 0 < ε ∧ (∀ t x, t < ε → K t x = x) ∧ (∀ t x, 1 - ε < t → K t x = φ x) := by
  obtain ⟨N', -, hrim', -, J, hJ, hJi, -, -, hJfix, ε, hε, hlo, hhi⟩ :=
    ThreeManifold.GraphManifold.exists_diskIsotopy_rel_boundary φ N hN hrim hφ
  have hrev : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ClosedCell 2 × ℝ => (p.1, 1 - p.2)) :=
    contMDiff_fst.prodMk (contMDiff_const.sub contMDiff_snd)
  refine ⟨fun t => J (1 - t), hJ.comp hrev, hJi.comp hrev,
    fun t x hx => hJfix _ x (hrim' hx), ε, hε,
    fun t x ht => hhi _ x (sub_lt_sub_left ht 1),
    fun t x ht => hlo _ x (sub_lt_comm.mpr ht)⟩

end DifferentialGeometry.Topology.Manifold
