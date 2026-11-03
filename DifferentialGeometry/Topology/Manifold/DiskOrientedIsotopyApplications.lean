module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.DiskOrientedIsotopy

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold

local instance diskChartsOrientedApp : ChartedSpace (EuclideanHalfSpace 2) (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 1

local instance diskSmoothOrientedApp : IsManifold (𝓡∂ 2) ∞ (ClosedCell 2) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 1

local instance closedCellPreconnectedOrientedApp : PreconnectedSpace (ClosedCell 2) :=
  closedCell_two_preconnectedSpace

theorem preservesOrientation_iff_exists_diskIsotopy
    (o : ManifoldOrientation (𝓡∂ 2) (ClosedCell 2) 2)
    {μ : ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2} :
    μ.preservesOrientation o o ↔
      ∃ K : ℝ → (ClosedCell 2 ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ ClosedCell 2),
        ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun x : ClosedCell 2 × ℝ => K x.2 x.1) ∧
        ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun x : ClosedCell 2 × ℝ => (K x.2).symm x.1) ∧
        ∃ ε : ℝ, 0 < ε ∧ (∀ t x, t < ε → K t x = x) ∧ (∀ t x, 1 - ε < t → K t x = μ x) := by
  refine ⟨exists_diskIsotopy_from_refl_of_preservesOrientation o μ, ?_⟩
  rintro ⟨K, hK, -, ε, hε, hlo, hhi⟩
  have hKc : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      (fun q : ℝ × ClosedCell 2 => K q.1 q.2) :=
    hK.comp (contMDiff_snd.prodMk contMDiff_fst)
  have hK1 := DifferentialGeometry.Topology.Manifold.preservesOrientation_of_contMDiff_flow
    o K (fun x => hlo 0 x hε) hKc 1
  exact (Diffeomorph.ext fun x => hhi 1 x (sub_lt_self 1 hε)) ▸ hK1

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold
