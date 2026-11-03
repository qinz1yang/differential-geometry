module

public import DifferentialGeometry.Geometry.Flow.RicciFlow.LongTime.CutPresentationMain

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.LongTime

universe u

theorem mem_boundary_piece {C : CompactCarrier.{u}} {D : C.Components} {j : Fin D.count}
    {x : (componentCarrier C D j).Carrier} :
    x ∈ (componentCarrier C D j).model.boundary (componentCarrier C D j).Carrier ↔
      x.val ∈ C.model.boundary C.Carrier := by
  have h := C.model.boundary_open (u := D.piece j)
  exact (Set.ext_iff.mp h x)

section Cut

variable {M : ConnectedClosedOrientedManifold.{u} 3} (F : CollaredTorusFamily M.Carrier)

theorem mem_cutBlock_boundary_iff {F : CollaredTorusFamily M.Carrier}
    {j : Fin (cutPresentation M F).toTorusDecomposition.components.count}
    (hnoleft : ∀ x : ((cutPresentation M F).toTorusDecomposition.component j).Carrier,
      ∀ (i : Fin F.count) (t : Torus), x.val.1 ≠ F.collar i (t, -1 / 2))
    {x : ((cutPresentation M F).toTorusDecomposition.component j).Carrier} :
    x ∈ ((cutPresentation M F).toTorusDecomposition.component j).model.boundary
        ((cutPresentation M F).toTorusDecomposition.component j).Carrier ↔
      ∃ (i : Fin F.count) (t : Torus), x.val.1 = F.collar i (t, 1 / 2) := by
  refine mem_boundary_piece.trans ((cutIncl_boundary_iff_exists_collar_eq F x.val).trans ?_)
  constructor
  · rintro ⟨i, ⟨t, ht⟩ | ⟨t, ht⟩⟩
    · exact ⟨i, t, ht⟩
    · exact absurd ht (hnoleft x i t)
  · rintro ⟨i, t, ht⟩
    exact ⟨i, Or.inl ⟨t, ht⟩⟩

theorem right_torus_injective {i k : Fin F.count} {t t' : Torus}
    (h : F.collar i (t, 1 / 2) = F.collar k (t', 1 / 2)) : i = k := by
  by_contra hik
  have hs : ((t, (1 / 2 : ℝ)) : Torus × ℝ) ∈ (F.collar i).source := by
    rw [F.source_eq]; simp [signedCollarSource]; norm_num
  have hs' : ((t', (1 / 2 : ℝ)) : Torus × ℝ) ∈ (F.collar k).source := by
    rw [F.source_eq]; simp [signedCollarSource]; norm_num
  exact Set.disjoint_left.mp (F.disjoint hik) ((F.collar i).map_source hs)
    (h ▸ (F.collar k).map_source hs')

end Cut

end DifferentialGeometry.RicciFlow.LongTime
