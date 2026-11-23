module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SeamFacesBase
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceRows
public import DifferentialGeometry.Topology.RelativeInterior

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace Rows

variable (Rw : Rows W E)

def rowBoundary (a : Rw.slim.RowIndex) : Set W.Carrier :=
  (Rw.rowPiece a).map '' (𝓡∂ 3).boundary (Rw.rowPiece a).Piece

theorem slimExcisedRegion_subset_region_union_edgePiece : slimExcisedRegion Rw.slim ⊆ Rw.circle.region ∪ Rw.edge.edgePiece := by
  intro x hx
  by_cases h : x ∈ Topology.relInterior (slimExcisedRegion Rw.slim) Rw.edge.edgePiece
  · right
    obtain ⟨y, hy, rfl⟩ := h
    exact (interior_subset hy : y ∈ Subtype.val ⁻¹' Rw.edge.edgePiece)
  · left
    rw [← Rw.junctions.region_eq]
    exact ⟨hx, h⟩

theorem endSet_subset_slimExcisedRegion (e : Rw.slim.NewEnd) :
    Rw.slim.endSet e.1 ⊆ slimExcisedRegion Rw.slim := by
  intro x hx
  have h : x ∈ ⋃ e : Rw.slim.NewEnd, Rw.slim.endSet e.1 := mem_iUnion.2 ⟨e, hx⟩
  rw [← Rw.junctions.slim_union_inter_slimExcisedRegion_eq_iUnion_endSet] at h
  exact h.2

theorem newEnd_disjoint_residualNeighbour (e : Rw.slim.NewEnd)
    (F : {F : NeighbourFace Rw.zero Rw.cusp // ∀ e, Rw.slim.endKind e ≠ some F}) :
    Disjoint (Rw.slim.endSet e.1) (neighbourSet F.1) := by
  refine Set.disjoint_left.2 fun x hxe hxF => ?_
  let G : Rw.slim.ResidualFace := Sum.inr e
  let G' : Rw.slim.ResidualFace := Sum.inl F
  have hGG : G ≠ G' := Sum.inr_ne_inl
  have hxe' : x ∈ Rw.slim.residualSet G := hxe
  have hxF' : x ∈ Rw.slim.residualSet G' := hxF
  rcases Rw.slimExcisedRegion_subset_region_union_edgePiece (Rw.endSet_subset_slimExcisedRegion e hxe) with hR | hP
  · exact hGG (Rw.residualFace_eq_of_mem_region hR hxe' hxF')
  · have h1 : x ∈ Rw.edge.edgePiece ∩ Rw.slim.residualSet G := ⟨hP, hxe'⟩
    have h2 : x ∈ Rw.edge.edgePiece ∩ Rw.slim.residualSet G' := ⟨hP, hxF'⟩
    rw [Rw.junctions.edge_faces] at h1 h2
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 h1
    obtain ⟨c', hc', hxc'⟩ := mem_iUnion₂.1 h2
    have hcc : c = c' := by
      by_contra hne
      exact Set.disjoint_left.1 (Rw.edge.disk_disjoint fun h => hne (Subtype.ext h)) hxc hxc'
    subst hcc
    exact hGG (hc.symm.trans hc')

theorem endSet_subset_interior (e : Rw.slim.End) : Rw.slim.endSet e ⊆ W.interior := by
  rcases h : Rw.slim.endKind e with _ | F
  · intro x hx
    have hx' : x ∈ {x | x ∈ Rw.slim.endNear ⟨e, h⟩ ∧ Rw.slim.endFn ⟨e, h⟩ x = 0} := by
      rw [← Rw.slim.endFn_level ⟨e, h⟩]
      exact hx
    exact Rw.slim.endNear_interior ⟨e, h⟩ hx'.1
  · have hs : (Rw.slim.endKind e).isSome := by rw [h]; rfl
    exact Rw.sharedSet_subset_interior ⟨e, hs⟩

theorem exists_end_of_mem_slimBoundary {j : Fin Rw.slim.count} {x : W.Carrier}
    (hx : x ∈ Rw.rowBoundary (.inr (.inr j))) :
    ∃ e : Rw.slim.End, e.1.1 = j ∧ x ∈ Rw.slim.endSet e := by
  obtain ⟨q, hq, rfl⟩ := hx
  obtain ⟨β, hβ, hF⟩ := Rw.slim.endFace_exhausted j (Component.of hq)
  let e : Rw.slim.End := ⟨(j, β), hβ⟩
  refine ⟨e, rfl, q, ?_, rfl⟩
  have hq' : q ∈ (Rw.slim.endFace e).1 := by
    change q ∈ (Rw.slim.endFace ⟨(j, β), hβ⟩).1
    rw [hF]
    exact mem_connectedComponentIn hq
  rw [Rw.slim.endFace_eq e] at hq'
  exact hq'

theorem exists_shared_of_end_meet (e : Rw.slim.End) (F : NeighbourFace Rw.zero Rw.cusp)
    {x : W.Carrier} (hxe : x ∈ Rw.slim.endSet e) (hxF : x ∈ neighbourSet F) :
    ∃ σ : Rw.SharedFace, σ.1 = e ∧ Rw.sharedNeighbour σ = F := by
  rcases h : Rw.slim.endKind e with _ | G
  · exfalso
    by_cases hreg : ∃ e', Rw.slim.endKind e' = some F
    · obtain ⟨e', he'⟩ := hreg
      have hee : e ≠ e' := by
        intro hee
        rw [hee, he'] at h
        cases h
      rw [← Rw.junctions.shared_eq e' F he'] at hxF
      exact Set.disjoint_left.1 (Rw.slim.endSet_disjoint hee) hxe hxF
    · push Not at hreg
      exact Set.disjoint_left.1 (Rw.newEnd_disjoint_residualNeighbour ⟨e, h⟩ ⟨F, hreg⟩)
        hxe hxF
  · have hs : (Rw.slim.endKind e).isSome := by rw [h]; rfl
    refine ⟨⟨e, hs⟩, rfl, ?_⟩
    have hG : Rw.sharedNeighbour ⟨e, hs⟩ = G := by
      change (Rw.slim.endKind e).get hs = G
      simp only [h, Option.get_some]
    rw [hG]
    by_contra hne
    rw [Rw.junctions.shared_eq e G h] at hxe
    exact Set.disjoint_left.1 (Rw.neighbourSet_disjoint hne) hxe hxF

theorem exists_zeroFace_of_mem {i : Fin Rw.zero.count} {x : W.Carrier}
    (hx : x ∈ Rw.rowBoundary (.inl i)) :
    ∃ A : ModelBoundaryFace (Rw.zero.piece i),
      x ∈ neighbourSet (Sum.inl ⟨i, A⟩ : NeighbourFace Rw.zero Rw.cusp) := by
  obtain ⟨q, hq, rfl⟩ := hx
  exact ⟨Component.of hq, q, mem_connectedComponentIn hq, rfl⟩

theorem cuspFace_cases {b : Fin n} {x : W.Carrier}
    (hx : x ∈ Rw.rowBoundary (.inr (.inl b))) :
    x ∈ neighbourSet (Sum.inr ⟨b, Rw.cusp.internalModelFace b, rfl⟩ :
      NeighbourFace Rw.zero Rw.cusp) ∨ x ∈ range (E.torusMap b) := by
  obtain ⟨q, hq, rfl⟩ := hx
  have hqC : q ∈ (Component.of hq : ModelBoundaryFace (Rw.cusp.piece b)).1 :=
    mem_connectedComponentIn hq
  rcases Rw.cusp.modelFace_cases b (Component.of hq) with h | h
  · left
    rw [h] at hqC
    exact ⟨q, hqC, rfl⟩
  · right
    rw [h, Rw.cusp.externalModelFace_eq] at hqC
    obtain ⟨t, rfl⟩ := hqC
    exact ⟨t, (Rw.cusp.external_end b t).symm⟩

theorem slim_meet {j : Fin Rw.slim.count} {a : Rw.slim.RowIndex}
    (ha : ∀ j', a ≠ .inr (.inr j')) {x : W.Carrier}
    (hx : x ∈ Rw.rowBoundary (.inr (.inr j))) (hx' : x ∈ Rw.rowBoundary a) :
    ∃ σ : Rw.SharedFace, x ∈ Rw.sharedSet σ ∧ Rw.slimIndex σ = .inr (.inr j) ∧
      Rw.neighbourIndex (Rw.sharedNeighbour σ) = a := by
  obtain ⟨e, hej, hxe⟩ := Rw.exists_end_of_mem_slimBoundary hx
  have hfin : ∀ F : NeighbourFace Rw.zero Rw.cusp, x ∈ neighbourSet F →
      Rw.neighbourIndex F = a → ∃ σ : Rw.SharedFace, x ∈ Rw.sharedSet σ ∧
        Rw.slimIndex σ = .inr (.inr j) ∧ Rw.neighbourIndex (Rw.sharedNeighbour σ) = a := by
    intro F hxF hFa
    obtain ⟨σ, hσe, hσF⟩ := Rw.exists_shared_of_end_meet e F hxe hxF
    refine ⟨σ, ?_, ?_, ?_⟩
    · change x ∈ Rw.slim.endSet σ.1
      rw [hσe]
      exact hxe
    · change Sum.inr (Sum.inr σ.1.1.1) = _
      rw [hσe, hej]
    · rw [hσF, hFa]
  rcases a with i | b | j'
  · obtain ⟨A, hA⟩ := Rw.exists_zeroFace_of_mem hx'
    exact hfin _ hA rfl
  · rcases Rw.cuspFace_cases hx' with h | h
    · exact hfin _ h rfl
    · exact (Set.disjoint_left.1 (W.model.disjoint_interior_boundary (M := W.Carrier))
        (Rw.endSet_subset_interior e hxe) (Rw.range_torusMap_subset_boundary b h)).elim
  · exact (ha j' rfl).elim

theorem rowBoundary_meet {a a' : Rw.slim.RowIndex} (haa : a ≠ a') {x : W.Carrier}
    (hx : x ∈ Rw.rowBoundary a) (hx' : x ∈ Rw.rowBoundary a') :
    ∃ σ : Rw.SharedFace, x ∈ Rw.sharedSet σ ∧
      ((a = Rw.slimIndex σ ∧ a' = Rw.neighbourIndex (Rw.sharedNeighbour σ)) ∨
        (a' = Rw.slimIndex σ ∧ a = Rw.neighbourIndex (Rw.sharedNeighbour σ))) := by
  have hrange : ∀ c : Rw.slim.RowIndex, Rw.rowBoundary c ⊆ Rw.slim.rowSet c := by
    rintro (i | b | j) _ ⟨q, -, rfl⟩ <;> exact ⟨q, rfl⟩
  rcases a with i | b | j <;> rcases a' with i' | b' | j'
  · have hii : i ≠ i' := fun h => haa (by rw [h])
    exact (Set.disjoint_left.1 (Rw.zero.disjoint hii) (hrange _ hx) (hrange _ hx')).elim
  · exact (Set.disjoint_left.1 (Rw.junctions.zero_cusp_disjoint i b') (hrange _ hx)
      (hrange _ hx')).elim
  · obtain ⟨σ, h1, h2, h3⟩ := Rw.slim_meet (fun _ h => by cases h) hx' hx
    exact ⟨σ, h1, Or.inr ⟨h2.symm, h3.symm⟩⟩
  · exact (Set.disjoint_left.1 (Rw.junctions.zero_cusp_disjoint i' b) (hrange _ hx')
      (hrange _ hx)).elim
  · have hbb : b ≠ b' := fun h => haa (by rw [h])
    exact (Set.disjoint_left.1 (Rw.cusp.disjoint hbb) (hrange _ hx) (hrange _ hx')).elim
  · obtain ⟨σ, h1, h2, h3⟩ := Rw.slim_meet (fun _ h => by cases h) hx' hx
    exact ⟨σ, h1, Or.inr ⟨h2.symm, h3.symm⟩⟩
  · obtain ⟨σ, h1, h2, h3⟩ := Rw.slim_meet (fun _ h => by cases h) hx hx'
    exact ⟨σ, h1, Or.inl ⟨h2.symm, h3.symm⟩⟩
  · obtain ⟨σ, h1, h2, h3⟩ := Rw.slim_meet (fun _ h => by cases h) hx hx'
    exact ⟨σ, h1, Or.inl ⟨h2.symm, h3.symm⟩⟩
  · have hjj : j ≠ j' := fun h => haa (by rw [h])
    exact (Set.disjoint_left.1 (Rw.slim.disjoint hjj) (hrange _ hx) (hrange _ hx')).elim

end Rows

section Catalogue

variable (Rw : Rows W E) (V : VertexLayer W) (vlink : VertexModelLink Rw V)

theorem catImage_subset_rowBoundary (p : Catalogue V) :
    catImage p ⊆ Rw.rowBoundary (vlink.index p.1) := by
  have h : catImage p ⊆ (V.vertex p.1).boundaryImage := image_mono p.2.subset
  have hb : (V.vertex p.1).boundaryImage = Rw.rowBoundary (vlink.index p.1) := by
    unfold Vertex.boundaryImage Rows.rowBoundary
    rw [vlink.vertex_piece]
  exact hb ▸ h

theorem eq_sideEntry {p : Catalogue V} {σ : Rw.SharedFace} {b : Bool}
    (hp : vlink.index p.1 = Rw.sideIndex σ b) {x : W.Carrier} (hx : x ∈ catImage p)
    (hσ : x ∈ Rw.sharedSet σ) :
    p = ⟨sideVertex Rw V vlink σ b, sideFace Rw V vlink σ b⟩ := by
  refine catalogue_eq_of_meet ?_ ⟨x, hx, ?_⟩
  · change p.1 = vlink.index.symm (Rw.sideIndex σ b)
    rw [← hp, Equiv.symm_apply_apply]
  · change x ∈ (V.vertex (sideVertex Rw V vlink σ b)).piece.map ''
      (sideFace Rw V vlink σ b).1
    rw [sideFace_image]
    exact hσ

theorem catImage_disjoint {p p' : Catalogue V} (hne : p ≠ p')
    (hs : ∀ c b, ¬ (p = sEntry Rw V vlink c b ∧ p' = sEntry Rw V vlink c (!b)))
    (ht : ∀ c b, ¬ (p = tEntry Rw V vlink c b ∧ p' = tEntry Rw V vlink c (!b))) :
    Disjoint (catImage p) (catImage p') := by
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  by_cases hk : p.1 = p'.1
  · exact hne (catalogue_eq_of_meet hk ⟨x, hx, hx'⟩)
  have haa : vlink.index p.1 ≠ vlink.index p'.1 := fun h => hk (vlink.index.injective h)
  obtain ⟨σ, hσ, hcase⟩ := Rw.rowBoundary_meet haa
    (catImage_subset_rowBoundary Rw V vlink p hx)
    (catImage_subset_rowBoundary Rw V vlink p' hx')
  obtain ⟨b, hb, hb'⟩ : ∃ b, vlink.index p.1 = Rw.sideIndex σ b ∧
      vlink.index p'.1 = Rw.sideIndex σ (!b) := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h2, h1⟩
  have hp := eq_sideEntry Rw V vlink hb hx hσ
  have hp' := eq_sideEntry Rw V vlink hb' hx' hσ
  rcases hsh : Rw.sharedShape σ with _ | _
  · let c := Rw.sphereEquiv.symm ⟨σ, hsh⟩
    have hc : (Rw.sphereEquiv c).1 = σ := by
      change (Rw.sphereEquiv (Rw.sphereEquiv.symm ⟨σ, hsh⟩)).1 = σ
      rw [Equiv.apply_symm_apply]
    refine hs c b ⟨?_, ?_⟩
    · rw [hp]
      unfold sEntry
      rw [hc]
    · rw [hp']
      unfold sEntry
      rw [hc]
  · let c := Rw.torusEquiv.symm ⟨σ, hsh⟩
    have hc : (Rw.torusEquiv c).1 = σ := by
      change (Rw.torusEquiv (Rw.torusEquiv.symm ⟨σ, hsh⟩)).1 = σ
      rw [Equiv.apply_symm_apply]
    refine ht c b ⟨?_, ?_⟩
    · rw [hp]
      unfold tEntry
      rw [hc]
    · rw [hp']
      unfold tEntry
      rw [hc]

end Catalogue

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
