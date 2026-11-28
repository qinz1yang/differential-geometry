module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry
public import DifferentialGeometry.Topology.RelativeInterior
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import DifferentialGeometry.Topology.Ehresmann.CornerTubeChart
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import DifferentialGeometry.Analysis.Asymptotics.LimsupDecay

@[expose] public section
section DecompositionJunctionsMove

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace SlimCutPieces

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (S : SlimCutPieces A D)

theorem union_eq : S.pieces.union = D.slimSet := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.1 hx
    obtain ⟨h, hmem⟩ := (S.piece_range j ▸ hj : x ∈ _)
    exact ⟨h, (S.componentEquiv j).subset hmem⟩
  · rintro ⟨h, hd⟩
    refine mem_iUnion.2 ⟨S.componentEquiv.symm (Component.of hd), ?_⟩
    rw [S.piece_range]
    refine ⟨h, ?_⟩
    rw [S.componentEquiv.apply_symm_apply]
    exact mem_connectedComponentIn hd

end SlimCutPieces

namespace CutRows

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (R : CutRows A D)

theorem edgePiece_eq : R.edge.edgePiece = D.edgeSet :=
  D.edgePiece_edgeBundleOfCut R.edgeFacts

theorem slimExcisedRegion_eq : slimExcisedRegion R.slimPieces = D.M₂ := by
  change zeroCuspComplement A.zero A.cusp \ Topology.relInterior (zeroCuspComplement A.zero A.cusp) R.slimPieces.union = _
  rw [R.slim.union_eq]
  rfl

theorem edgeExcisedRegion_eq : edgeExcisedRegion R.slimPieces R.edge = D.M₃ := by
  change slimExcisedRegion R.slimPieces \ Topology.relInterior (slimExcisedRegion R.slimPieces) R.edge.edgePiece = _
  rw [R.slimExcisedRegion_eq, R.edgePiece_eq]
  rfl

end CutRows

section Pieces

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (H : CutGeometry A D)

theorem slimRange_subset_slimSet (j : Fin H.rows.slimPieces.count) :
    range (H.rows.slimPieces.piece j).map ⊆ D.slimSet := by
  rw [← H.rows.slim.union_eq]
  exact subset_iUnion (fun j => range (H.rows.slimPieces.piece j).map) j

theorem edgePiece_subset_M₂ : H.rows.edge.edgePiece ⊆ D.M₂ := by
  rw [H.rows.edgePiece_eq]
  exact H.cover.edgeSet_subset_M₂

theorem region_eq_M₃ : H.rows.circle.region = D.M₃ :=
  D.region_circleBundleOfCut_eq_M₃ H.rows.circleFacts

theorem region_subset_M₂ : H.rows.circle.region ⊆ D.M₂ := by
  rw [region_eq_M₃ H]
  exact D.M₃_subset_M₂

theorem disjoint_zero_interior (i : Fin A.zero.count) {Y : Set W.Carrier}
    (hY : Y ⊆ zeroCuspComplement A.zero A.cusp) : Disjoint (interior (range (A.zero.piece i).map)) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => ?_
  refine hY hxY (interior_mono ?_ hx)
  exact (subset_iUnion (fun i => range (A.zero.piece i).map) i).trans subset_union_left

theorem disjoint_cusp_interior (b : Fin n) {Y : Set W.Carrier}
    (hY : Y ⊆ zeroCuspComplement A.zero A.cusp) : Disjoint (interior (range (A.cusp.piece b).map)) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => ?_
  refine hY hxY (interior_mono ?_ hx)
  exact (subset_iUnion (fun b => range (A.cusp.piece b).map) b).trans subset_union_right

theorem disjoint_slim_interior (j : Fin H.rows.slimPieces.count) {Y : Set W.Carrier}
    (hY : Y ⊆ D.M₂) : Disjoint (interior (range (H.rows.slimPieces.piece j).map)) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => (hY hxY).2 ?_
  exact interior_subset_relInterior H.cover.slimSet_subset_M₁
    (interior_mono (slimRange_subset_slimSet H j) hx)

theorem disjoint_edge_interior {Y : Set W.Carrier} (hY : Y ⊆ D.M₃) :
    Disjoint (interior H.rows.edge.edgePiece) Y := by
  refine Set.disjoint_left.2 fun x hx hxY => (hY hxY).2 ?_
  rw [H.rows.edgePiece_eq] at hx
  exact interior_subset_relInterior H.cover.edgeSet_subset_M₂ hx

end Pieces

section Junctions

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} (H : CutGeometry A D)

theorem cover : (⋃ a, allPieces H.rows.slimPieces H.rows.edge H.rows.circle a) = univ := by
  refine eq_univ_of_univ_subset fun x _ => ?_
  have hx : x ∈ (((⋃ i, range (A.zero.piece i).map) ∪ ⋃ b, range (A.cusp.piece b).map) ∪
      D.slimSet) ∪ D.M₂ := by
    rw [H.cover.cover]
    trivial
  rcases hx with ((hz | hc) | hs) | hm
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨Sum.inl (Sum.inl i), hi⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.1 hc
    exact mem_iUnion.2 ⟨Sum.inl (Sum.inr (Sum.inl b)), hb⟩
  · rw [← H.rows.slim.union_eq] at hs
    obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    exact mem_iUnion.2 ⟨Sum.inl (Sum.inr (Sum.inr j)), hj⟩
  · by_cases hrel : x ∈ Topology.relInterior D.M₂ D.edgeSet
    · refine mem_iUnion.2 ⟨Sum.inr true, ?_⟩
      change x ∈ H.rows.edge.edgePiece
      rw [H.rows.edgePiece_eq]
      exact (relInterior_subset _ _ hrel).2
    · refine mem_iUnion.2 ⟨Sum.inr false, ?_⟩
      change x ∈ H.rows.circle.region
      rw [region_eq_M₃ H]
      exact ⟨hm, hrel⟩

theorem interiors_disjoint : Pairwise fun a a' =>
    Disjoint (interior (allPieces H.rows.slimPieces H.rows.edge H.rows.circle a))
      (interior (allPieces H.rows.slimPieces H.rows.edge H.rows.circle a')) := by
  have hSlM1 : ∀ j, range (H.rows.slimPieces.piece j).map ⊆ zeroCuspComplement A.zero A.cusp :=
    fun j => (slimRange_subset_slimSet H j).trans H.cover.slimSet_subset_M₁
  have hEdM2 := edgePiece_subset_M₂ H
  have hReM2 := region_subset_M₂ H
  have hM2M1 : D.M₂ ⊆ zeroCuspComplement A.zero A.cusp := D.M₂_subset_M₁
  have hReM3 : H.rows.circle.region ⊆ D.M₃ := (region_eq_M₃ H).subset
  intro a a' hne
  rcases a with ((i | b | j) | c) <;> rcases a' with ((i' | b' | j') | c')
  · exact (A.zero.disjoint (fun h => hne (congrArg (fun k => Sum.inl (Sum.inl k)) h))).mono
      interior_subset interior_subset
  · exact (H.cover.zero_cusp_disjoint i b').mono interior_subset interior_subset
  · exact (disjoint_zero_interior i (hSlM1 j')).mono_right interior_subset
  · rcases c' with _ | _
    · exact (disjoint_zero_interior i (hReM2.trans hM2M1)).mono_right interior_subset
    · exact (disjoint_zero_interior i (hEdM2.trans hM2M1)).mono_right interior_subset
  · exact ((H.cover.zero_cusp_disjoint i' b).mono interior_subset interior_subset).symm
  · exact (A.cusp.disjoint (fun h => hne (congrArg (fun k => Sum.inl (Sum.inr (Sum.inl k)))
      h))).mono interior_subset interior_subset
  · exact (disjoint_cusp_interior b (hSlM1 j')).mono_right interior_subset
  · rcases c' with _ | _
    · exact (disjoint_cusp_interior b (hReM2.trans hM2M1)).mono_right interior_subset
    · exact (disjoint_cusp_interior b (hEdM2.trans hM2M1)).mono_right interior_subset
  · exact ((disjoint_zero_interior i' (hSlM1 j)).mono_right interior_subset).symm
  · exact ((disjoint_cusp_interior b' (hSlM1 j)).mono_right interior_subset).symm
  · exact (H.rows.slimPieces.disjoint (fun h => hne (congrArg (fun k =>
      Sum.inl (Sum.inr (Sum.inr k))) h))).mono interior_subset interior_subset
  · rcases c' with _ | _
    · exact (disjoint_slim_interior H j hReM2).mono_right interior_subset
    · exact (disjoint_slim_interior H j hEdM2).mono_right interior_subset
  · rcases c with _ | _
    · exact ((disjoint_zero_interior i' (hReM2.trans hM2M1)).mono_right
        interior_subset).symm
    · exact ((disjoint_zero_interior i' (hEdM2.trans hM2M1)).mono_right
        interior_subset).symm
  · rcases c with _ | _
    · exact ((disjoint_cusp_interior b' (hReM2.trans hM2M1)).mono_right
        interior_subset).symm
    · exact ((disjoint_cusp_interior b' (hEdM2.trans hM2M1)).mono_right
        interior_subset).symm
  · rcases c with _ | _
    · exact ((disjoint_slim_interior H j' hReM2).mono_right interior_subset).symm
    · exact ((disjoint_slim_interior H j' hEdM2).mono_right interior_subset).symm
  · rcases c with _ | _ <;> rcases c' with _ | _
    · exact (hne rfl).elim
    · exact ((disjoint_edge_interior H hReM3).mono_right interior_subset).symm
    · exact (disjoint_edge_interior H hReM3).mono_right interior_subset
    · exact (hne rfl).elim

def junctions_of_decomposition74 (A : SmoothDecompositionGeometry W E) (D : CutChoice A)
    (H : CutGeometry A D) :
    Junctions W E A.zero A.cusp H.rows.slimPieces H.rows.edge H.rows.circle where
  cover := cover H
  interiors_disjoint := interiors_disjoint H
  shared_eq := H.rows.slim.shared_eq
  zero_cusp_disjoint := H.cover.zero_cusp_disjoint
  horizontal := H.faces.horizontal
  horizontal_disk := H.faces.horizontal_disk
  edge_faces := fun F => by
    rw [H.rows.edgePiece_eq]
    exact H.faces.edge_faces F
  rimBase := H.rims.rimBase
  rimBase_smooth := H.rims.rimBase_smooth
  rim_fibre := H.rims.rim_fibre
  edge_region := by
    rw [H.rows.edgePiece_eq, region_eq_M₃ H]
    exact H.rims.edge_region
  local_faces := H.rims.local_faces
  region_eq := by
    rw [H.rows.edgeExcisedRegion_eq, region_eq_M₃ H]
  frontier_slimExcisedRegion_eq_residualBoundary := by
    rw [H.rows.slimExcisedRegion_eq]
    exact H.faces.frontier_M₂_eq_residualBoundary
  region_boundary := by
    rw [region_eq_M₃ H]
    exact H.faces.region_boundary
  slim_union_inter_slimExcisedRegion_eq_iUnion_endSet := by
    rw [H.rows.slim.union_eq, H.rows.slimExcisedRegion_eq]
    exact H.faces.slimSet_inter_M₂_eq_iUnion_endSet
  shared_removed := fun σ => by
    rw [H.rows.slim.union_eq]
    exact H.faces.shared_removed σ

end Junctions

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
end
end DecompositionJunctionsMove
section CornerTubesMove

set_option autoImplicit false

noncomputable section

open Set Function Filter
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

theorem isClosedMap_circleBundle_proj {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    (F : CircleCutFacts A D) : IsClosedMap (circleBundleOfCut A D F).proj := by
  have : LocallyCompactSpace D.circleBaseOpen :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 2)) D.circleBaseOpen
  change IsClosedMap (A.circle.restrictProj D.circleBaseOpen)
  refine (isProperMap_iff_isCompact_preimage.2
    ⟨(A.circle.restrictProj D.circleBaseOpen).continuous, fun {K} hK => ?_⟩).isClosedMap
  exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).2 (F.proper K hK)

theorem exists_cornerTubeFields {A : SmoothDecompositionGeometry W E} {D : CutChoice A}
    {R : CutRows A D} {F : JunctionFaceFacts A D R} {G : JunctionRimFacts A D R}
    (hcl : IsClosedMap R.circle.proj) (e : R.edge.EdgeEnd) (d : CornerDescent F G e)
    (k : CornerRank F G e) (kd : CornerDescended k) :
    ∃ base : TopologicalSpace.Opens R.circle.Base,
      ∃ chart : PartialDiffeomorph (𝓡 2) 𝓘(ℝ, ℝ × ℝ) R.circle.Base (ℝ × ℝ) ∞,
        G.rimBase e.1 ∈ base ∧ chart.source = base ∧ chart (G.rimBase e.1) = (0, 0) ∧
        R.circle.tube base ⊆ R.edge.source ∧
        R.circle.tube base ⊆ R.slimPieces.residualNear (F.horizontal e) ∧
        (∀ x : R.circle.domain, R.circle.proj x ∈ base → ∃ hx : (x : W.Carrier) ∈ R.edge.source,
          (chart (R.circle.proj x)).1 = R.edge.height ⟨x, hx⟩ - R.edge.level) ∧
        (∀ x : R.circle.domain, R.circle.proj x ∈ base →
          (chart (R.circle.proj x)).2 = R.slimPieces.residualFn (F.horizontal e) x) ∧
        (∀ x : R.circle.domain, R.circle.proj x ∈ base → ∃ hx : (x : W.Carrier) ∈ R.edge.source,
          R.slimPieces.residualFn (F.horizontal e) x = kd.descended (R.edge.proj ⟨x, hx⟩)) ∧
        (∀ x : R.circle.domain, R.circle.proj x ∈ base →
          ((x : W.Carrier) ∈ R.slimPieces.rowSet (R.slimPieces.residualOwner (F.horizontal e)) ↔
            (chart (R.circle.proj x)).2 ≤ 0)) ∧
        (∀ x : R.circle.domain, R.circle.proj x ∈ base →
          ((x : W.Carrier) ∈ R.edge.wholeComponent e.component ↔
            0 ≤ (chart (R.circle.proj x)).2 ∧ (chart (R.circle.proj x)).1 ≤ 0)) ∧
        (∀ x : R.circle.domain, R.circle.proj x ∈ base →
          ((x : W.Carrier) ∈ R.circle.region ↔
            0 ≤ (chart (R.circle.proj x)).1 ∧ 0 ≤ (chart (R.circle.proj x)).2)) := by
  have hEB : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have hf : MDifferentiableAt W.model (𝓡 2) R.circle.proj k.point :=
    (R.circle.proj_smooth k.point).mdifferentiableAt (by simp)
  obtain ⟨Φ, hc₀Φ, -, hcen', htube, hcoord, hside⟩ :=
    DifferentialGeometry.Topology.Ehresmann.exists_corner_chart_of_surjective_mfderiv hEB
      R.circle.proj.continuous hcl d.rim_mem d.Tb_smooth d.hb_smooth d.desc d.center
      k.point_proj hf k.rank k.nbhd_open k.fibre_sub
      (Vtx := Subtype.val ⁻¹' R.slimPieces.rowSet (R.slimPieces.residualOwner (F.horizontal e)))
      (Edg := Subtype.val ⁻¹' R.edge.wholeComponent e.component)
      (Reg := Subtype.val ⁻¹' R.circle.region) k.sign
  refine ⟨⟨Φ.source, Φ.open_source⟩, Φ, hc₀Φ, rfl, hcen', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact (k.nbhd_buffer x (htube hx)).1
  · rintro _ ⟨x, hx, rfl⟩
    exact (k.nbhd_buffer x (htube hx)).2
  · intro x hx
    have hxs := (k.nbhd_buffer x (htube hx)).1
    refine ⟨hxs, (hcoord x hx).1.trans ?_⟩
    simp [CutRows.cornerT, hxs]
  · intro x hx
    exact (hcoord x hx).2
  · intro x hx
    exact kd.descended_eq x (htube hx)
  · intro x hx
    exact (hside x hx).1
  · intro x hx
    exact (hside x hx).2.1
  · intro x hx
    exact (hside x hx).2.2

def labelledCornerTubes_of_decomposition74 (A : SmoothDecompositionGeometry W E)
    (D : CutChoice A) (H : CutGeometry A D) :
    LabelledCornerTubes (junctions_of_decomposition74 A D H) := by
  have hcl := isClosedMap_circleBundle_proj H.rows.circleFacts
  have ex := fun e : H.rows.edge.EdgeEnd =>
    exists_cornerTubeFields (F := H.faces) (G := H.rims) hcl e (H.corners.descent e)
      (H.corners.rank e) (H.corners.descended e)
  choose base chart hmem hsrc hcen htsrc htnear hheight hface hdesc hvert hedge hreg using ex
  exact
    { base := base
      rimBase_mem := hmem
      chart := chart
      chart_source := hsrc
      chart_center := hcen
      tube_source := htsrc
      tube_near := htnear
      height_eq := fun e x hx => hheight e x hx
      face_eq := fun e x hx => hface e x hx
      descended := fun e => (H.corners.descended e).descended
      descended_smooth := fun e => (H.corners.descended e).descended_smooth
      descended_regular := fun e => (H.corners.descended e).descended_regular
      descended_eq := fun e x hx => hdesc e x hx
      vertex_side := fun {e} {x} hx => hvert e x hx
      edge_side := fun {e} {x} hx => hedge e x hx
      region_side := fun {e} {x} hx => hreg e x hx }

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
end
end CornerTubesMove

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.Seifert DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition

variable {W : CompactCarrier.{u}} {n : ℕ} {E : BoundaryTori W n}

namespace SlimPieces

variable {Z : ZeroDomains W} {C : CuspCores W E} (S : SlimPieces W Z C)

theorem residualSet_subset_residualNear (F : S.ResidualFace) :
    S.residualSet F ⊆ (S.residualNear F : Set W.Carrier) := by
  rcases F with ⟨F | F, hF⟩ | e
  · rintro _ ⟨p, hp, rfl⟩
    have hb : (Z.piece F.1).map p ∈ pieceBoundary (Z.piece F.1) :=
      ⟨p, F.2.subset hp, rfl⟩
    have h0 : Z.ratio F.1 ((Z.piece F.1).map p) = 0 := by
      have := Z.boundary_eq F.1 ▸ hb
      exact this
    exact Z.zero_subset_near F.1 h0
  · obtain ⟨b, F', hF'⟩ := F
    subst hF'
    rintro _ ⟨p, hp, rfl⟩
    rw [C.internalModelFace_eq b] at hp
    obtain ⟨t, rfl⟩ := hp
    have h2 : (C.piece b).map (C.product b (t, iccEnd true)) ∈ range fun t =>
        (C.piece b).map (C.product b (t, iccEnd true)) := ⟨t, rfl⟩
    rw [C.internal_eq b] at h2
    exact h2.1
  · intro x hx
    have h := S.endFn_level e
    have hx' : x ∈ (S.piece e.1.1.1).map '' slimModelEnd (S.model e.1.1.1) e.1.1.2 := hx
    rw [h] at hx'
    exact hx'.1

end SlimPieces

section Patch

variable {A : SmoothDecompositionGeometry W E} {D : CutChoice A} {R : CutRows A D}

theorem exists_cornerPatch (F : JunctionFaceFacts A D R) (G : JunctionRimFacts A D R)
    (e : R.edge.EdgeEnd) :
    ∃ N : TopologicalSpace.Opens R.circle.Base, G.rimBase e.1 ∈ N ∧
      ∀ x : R.circle.domain, R.circle.proj x ∈ N → (x : W.Carrier) ∈ R.edge.source ∧
        (x : W.Carrier) ∈ R.slimPieces.residualNear (F.horizontal e) := by
  have hcl : IsClosedMap R.circle.proj := isClosedMap_circleBundle_proj R.circleFacts
  let U : Set W.Carrier := (R.edge.source : Set W.Carrier) ∩
    (R.slimPieces.residualNear (F.horizontal e) : Set W.Carrier)
  have hU : IsOpen U := R.edge.source.isOpen.inter (R.slimPieces.residualNear _).isOpen
  have hfib : R.circle.proj ⁻¹' {G.rimBase e.1} ⊆ (Subtype.val ⁻¹' U : Set R.circle.domain) := by
    intro x hx
    have hxf : (x : W.Carrier) ∈ R.circle.fibre (G.rimBase e.1) := ⟨x, hx, rfl⟩
    rw [← G.rim_fibre e.1 (R.edge.frontier_cbase_subset e.2)] at hxf
    obtain ⟨z, ⟨hzp, hzh⟩, hzx⟩ := hxf
    refine ⟨hzx ▸ z.2, ?_⟩
    have hd : (x : W.Carrier) ∈ R.edge.disk e.1 := ⟨z, ⟨hzp, le_of_eq hzh⟩, hzx⟩
    exact R.slimPieces.residualSet_subset_residualNear (F.horizontal e)
      (F.horizontal_disk e hd)
  obtain ⟨V, hV, hbV, -, hVsub⟩ := DifferentialGeometry.Topology.Ehresmann.exists_open_tube_subset hcl
    (N := (Subtype.val ⁻¹' U : Set R.circle.domain)) (hU.preimage continuous_subtype_val) hfib
    (V := Set.univ) isOpen_univ trivial
  exact ⟨⟨V, hV⟩, hbV, fun x hx => hVsub hx⟩

end Patch

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
