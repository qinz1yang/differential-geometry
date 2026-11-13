/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.GraphCutIncidence
public import DifferentialGeometry.Topology.PiecewiseLinear.GraphResidualCover

@[expose] public section

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem graphResidualCell_mono_of_incident {s t : Finset Ea}
    (hst : Incident s t) :
    graphResidualCell 𝒦 𝒦' s ⊆ graphResidualCell 𝒦 𝒦' t := by
  apply closure_mono
  apply sdiff_subset_sdiff_left
  exact image_mono (convexHull_min hst (convex_convexHull ℝ (t : Set Ea)))

variable [T2Space M]

theorem graphResidualCell_subset_carrierSupport {t : Finset Ea}
    (ht : t ∈ 𝒦.complex.faces) :
    graphResidualCell 𝒦 𝒦' t ⊆ CarrierSupport 𝒦 t := by
  obtain ⟨a, ha⟩ := 𝒦.complex.nonempty_of_mem_faces ht
  intro x hx
  exact mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr
    ⟨t, ⟨ht, ha⟩, graphResidualCell_subset_simplexBody ht hx⟩⟩

theorem graphResidualCell_inter_vertex_eq_empty_of_not_incident
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) (w : VertexIndex 𝒦 𝒦')
    (hnot : ¬ Incident w.1 t) :
    graphResidualCell 𝒦 𝒦' t ∩ graphVertexCell 𝒦 𝒦' w = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hxR, hxC⟩
  exact hnot ((graphVertexCell_inter_simplexBody_nonempty_iff hsub hmap w ht).mp
    ⟨x, hxC, graphResidualCell_subset_simplexBody ht hxR⟩)

theorem graphResidualCell_inter_split_eq_empty_of_not_incident
    (hsub : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    {t : Finset Ea} (ht : t ∈ 𝒦.complex.faces) (e : EdgeIndex 𝒦 𝒦')
    (hnot : ¬ Incident e.1 t) :
    graphResidualCell 𝒦 𝒦' t ∩ graphSplitCell 𝒦 𝒦' e = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hxR, hxC⟩
  exact hnot ((graphSplitCell_inter_simplexBody_nonempty_iff hsub hmap e ht).mp
    ⟨x, hxC, graphResidualCell_subset_simplexBody ht hxR⟩)

end DifferentialGeometry.Topology.PiecewiseLinear
