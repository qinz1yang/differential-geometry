import DifferentialGeometry.Geometry.Thurston.HyperbolicPieceCusps
import DifferentialGeometry.Topology.ThreeManifold.Geometrization.HyperbolicPieceGroup
import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Seifert.TorusPresentation

set_option autoImplicit false

noncomputable section

open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open DifferentialGeometry.Topology.Manifold Set Topology
open DifferentialGeometry.Topology.ThreeManifold.Seifert
open DifferentialGeometry.Topology (componentCarrier TorusDecomposition)
open scoped Manifold ContDiff

universe u

namespace DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

variable {W : CompactCarrier.{u}} (G : TorusPresentation W) (i : Fin G.components.count)

def collarHeightIoo (h : Ioo (0 : ℝ) 1) : EuclideanHalfSpace 1 :=
  collarHeight h h.2.1.le

theorem collarHeightIoo_coord (h : Ioo (0 : ℝ) 1) : (collarHeightIoo h).val 0 = h :=
  collarHeight_coord _ _

theorem isOpenEmbedding_collarHeightIoo : IsOpenEmbedding collarHeightIoo := by
  have hinc : IsOpenEmbedding (Set.inclusion (fun x hx => le_of_lt hx.1 : Ioo (0 : ℝ) 1 ⊆ Ici 0)) :=
    IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtype_val)
  exact halfSpaceOneHomeomorph.symm.isOpenEmbedding.comp hinc

def collarChart (m : Fin (Fintype.card (G.OwnedSide i))) :
    Torus × Ioo (0 : ℝ) 1 → G.cutCarrier.pieceInterior (G.components.piece i) :=
  fun q => ⟨_, G.collarTorus_mem_pieceInterior i q.2.2.1 q.2.2.2 m q.1⟩

theorem collarChart_val (m : Fin (Fintype.card (G.OwnedSide i))) (q : Torus × Ioo (0 : ℝ) 1) :
    (G.collarChart i m q : G.cutCarrier.Carrier) =
      ((G.pieceBoundaryTori i).collar m (q.1, collarHeightIoo q.2)).val :=
  rfl

theorem collarHeightIoo_mem_source (q : Torus × Ioo (0 : ℝ) 1) :
    (q.1, collarHeightIoo q.2) ∈ halfCollarSource := by
  change (collarHeightIoo q.2).val 0 < 1
  rw [collarHeightIoo_coord]
  exact q.2.2.2

private theorem collarChart_isOpenEmbedding (m : Fin (Fintype.card (G.OwnedSide i))) :
    IsOpenEmbedding (G.collarChart i m) := by
  let B := G.pieceBoundaryTori i
  let j : Torus × Ioo (0 : ℝ) 1 → Torus × EuclideanHalfSpace 1 :=
    Prod.map id collarHeightIoo
  have hj : IsOpenEmbedding j := IsOpenEmbedding.id.prodMap isOpenEmbedding_collarHeightIoo
  have hsrc : ∀ q, j q ∈ (B.collar m).source := fun q => by
    rw [B.source_eq m]
    exact collarHeightIoo_mem_source q
  have hNopen : IsOpen (G.cutCarrier.pieceInterior (G.components.piece i) :
      Set G.cutCarrier.Carrier) := (G.cutCarrier.pieceInterior (G.components.piece i)).isOpen
  have hval : IsOpenEmbedding (Subtype.val :
      G.cutCarrier.pieceInterior (G.components.piece i) → G.cutCarrier.Carrier) :=
    hNopen.isOpenEmbedding_subtypeVal
  apply (IsOpenEmbedding.of_comp_iff _ hval).mp
  have hpiece : IsOpenEmbedding (Subtype.val : G.components.piece i → G.cutCarrier.Carrier) :=
    (G.components.piece i).isOpen.isOpenEmbedding_subtypeVal
  have hcont : Continuous fun q => B.collar m (j q) :=
    (B.collar m).toOpenPartialHomeomorph.continuousOn.comp_continuous hj.continuous hsrc
  have hinj : Function.Injective fun q => B.collar m (j q) := by
    intro q q' h
    exact hj.injective ((B.collar m).toOpenPartialHomeomorph.injOn (hsrc q) (hsrc q') h)
  have hopen : IsOpenMap fun q => B.collar m (j q) := by
    intro U hU
    have h := (B.collar m).toOpenPartialHomeomorph.isOpen_image_source_inter (hj.isOpenMap U hU)
    have heq : (B.collar m).toOpenPartialHomeomorph.source ∩ j '' U = j '' U :=
      inter_eq_right.mpr (by rintro _ ⟨q, -, rfl⟩; exact hsrc q)
    rw [heq, image_image] at h
    exact h
  exact hpiece.comp (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen)

private theorem collarChart_pairwise_disjoint :
    Pairwise fun m m' : Fin (Fintype.card (G.OwnedSide i)) =>
      Disjoint (range (G.collarChart i m)) (range (G.collarChart i m')) := by
  intro m m' hne
  rw [Set.disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨q', hq'⟩
  have h0 := congrArg Subtype.val hq'
  change ((G.pieceBoundaryTori i).collar m' (q'.1, collarHeightIoo q'.2)).val =
    ((G.pieceBoundaryTori i).collar m (q.1, collarHeightIoo q.2)).val at h0
  have h : (G.pieceBoundaryTori i).collar m' (q'.1, collarHeightIoo q'.2) =
      (G.pieceBoundaryTori i).collar m (q.1, collarHeightIoo q.2) := Subtype.ext h0
  have hs : ∀ m'' (q'' : Torus × Ioo (0 : ℝ) 1),
      (q''.1, collarHeightIoo q''.2) ∈ ((G.pieceBoundaryTori i).collar m'').source :=
    fun m'' q'' => by
      rw [(G.pieceBoundaryTori i).source_eq m'']
      exact collarHeightIoo_mem_source q''
  exact ((G.pieceBoundaryTori i).disjoint hne).le_bot
    ⟨((G.pieceBoundaryTori i).collar m).map_source' (hs m q),
      h ▸ ((G.pieceBoundaryTori i).collar m').map_source' (hs m' q')⟩

theorem eq_halfZero_of_coord {x : EuclideanHalfSpace 1} (hx : x.val 0 = 0) : x = halfZero := by
  apply halfSpaceOneHomeomorph.injective
  apply Subtype.ext
  change x.val 0 = (halfZero : EuclideanHalfSpace 1).val 0
  rw [hx]
  rfl

theorem collarHeightIoo_eq {x : EuclideanHalfSpace 1} (h : Ioo (0 : ℝ) 1) (hx : x.val 0 = h) :
    collarHeightIoo h = x := by
  apply halfSpaceOneHomeomorph.injective
  apply Subtype.ext
  change (collarHeightIoo h).val 0 = x.val 0
  rw [collarHeightIoo_coord, hx]

private theorem collarChart_coord_pos (m : Fin (Fintype.card (G.OwnedSide i)))
    {q : Torus × EuclideanHalfSpace 1}
    (hq : ((G.pieceBoundaryTori i).collar m q).val ∈
      G.cutCarrier.pieceInterior (G.components.piece i)) : 0 < q.2.val 0 := by
  rcases (q.2.property : 0 ≤ q.2.val 0).lt_or_eq with h | h
  · exact h
  exfalso
  have hz : q.2 = halfZero := eq_halfZero_of_coord h.symm
  have hb := (G.pieceBoundaryTori i).boundary_zero m q.1
  have hint : (componentCarrier G.cutCarrier G.components i).model.IsInteriorPoint
      ((G.pieceBoundaryTori i).collar m q) :=
    (G.cutCarrier.model.isInteriorPoint_iff_isInteriorPoint_val
      (u := G.components.piece i)).mpr hq.2
  have hq' : q = (q.1, halfZero) := Prod.ext rfl hz
  rw [hq'] at hint
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint
    (I := (componentCarrier G.cutCarrier G.components i).model)
    _).mp hint hb

private theorem collarChart_mem_range_of_val (m : Fin (Fintype.card (G.OwnedSide i)))
    (y : G.cutCarrier.pieceInterior (G.components.piece i)) {q : Torus × EuclideanHalfSpace 1}
    (hq1 : q.2.val 0 < 1)
    (hy : (y : G.cutCarrier.Carrier) = ((G.pieceBoundaryTori i).collar m q).val) :
    ∃ h : Ioo (0 : ℝ) 1, (h : ℝ) = q.2.val 0 ∧ G.collarChart i m (q.1, h) = y := by
  have hpos : 0 < q.2.val 0 := G.collarChart_coord_pos i m (hy ▸ y.2)
  refine ⟨⟨q.2.val 0, hpos, hq1⟩, rfl, ?_⟩
  apply Subtype.ext
  have hc := collarHeightIoo_eq (x := q.2) ⟨q.2.val 0, hpos, hq1⟩ rfl
  rw [collarChart_val, hy]
  change ((G.pieceBoundaryTori i).collar m (q.1, collarHeightIoo ⟨q.2.val 0, hpos, hq1⟩)).val = _
  rw [hc]

private theorem collarChart_half_image_isClosed (m : Fin (Fintype.card (G.OwnedSide i))) :
    IsClosed (G.collarChart i m '' DifferentialGeometry.Geometry.HyperbolicPiece.collarHalf) := by
  let B := G.pieceBoundaryTori i
  let S : Set (Torus × EuclideanHalfSpace 1) := {q | q.2.1 0 ≤ 1 / 2}
  have hS : S ⊆ (B.collar m).source := by
    intro q hq
    rw [B.source_eq m]
    change q.2.val 0 < 1
    change q.2.val 0 ≤ 1 / 2 at hq
    linarith
  have hK : IsCompact ((Subtype.val : G.components.piece i → G.cutCarrier.Carrier) ''
      (B.collar m '' S)) :=
    (isCompact_halfCollar_le.image_of_continuousOn
      ((B.collar m).toOpenPartialHomeomorph.continuousOn.mono hS)).image continuous_subtype_val
  have heq : G.collarChart i m '' DifferentialGeometry.Geometry.HyperbolicPiece.collarHalf =
      Subtype.val ⁻¹' ((Subtype.val : G.components.piece i → G.cutCarrier.Carrier) ''
        (B.collar m '' S)) := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      refine ⟨B.collar m (q.1, collarHeightIoo q.2), ⟨(q.1, collarHeightIoo q.2), ?_, rfl⟩, rfl⟩
      change (collarHeightIoo q.2).val 0 ≤ 1 / 2
      rw [collarHeightIoo_coord]
      exact hq
    · rintro ⟨_, ⟨q, hqS, rfl⟩, hy⟩
      have hq1 : q.2.val 0 < 1 := by
        change q.2.val 0 ≤ 1 / 2 at hqS
        linarith
      obtain ⟨h, hh, hy'⟩ := G.collarChart_mem_range_of_val i m y hq1 hy.symm
      refine ⟨(q.1, h), ?_, hy'⟩
      change (h : ℝ) ≤ 1 / 2
      rw [hh]
      exact hqS
  rw [heq]
  exact hK.isClosed.preimage continuous_subtype_val

private theorem collarChart_openHalf_complement_isCompact :
    IsCompact (⋃ m, G.collarChart i m '' DifferentialGeometry.Geometry.HyperbolicPiece.collarOpenHalf)ᶜ := by
  let B := G.pieceBoundaryTori i
  let S : Set (Torus × EuclideanHalfSpace 1) := {q | q.2.1 0 < 1 / 2}
  have hS : ∀ m, S ⊆ (B.collar m).source := by
    intro m q hq
    rw [B.source_eq m]
    change q.2.val 0 < 1
    change q.2.val 0 < 1 / 2 at hq
    linarith
  let O : Set G.cutCarrier.Carrier :=
    ⋃ m, (Subtype.val : G.components.piece i → G.cutCarrier.Carrier) '' (B.collar m '' S)
  have hO : IsOpen O := by
    refine isOpen_iUnion fun m => ?_
    have h1 := (B.collar m).toOpenPartialHomeomorph.isOpen_image_source_inter
      (isOpen_lt (contMDiff_halfSpaceOneCoordinate.continuous.comp continuous_snd)
        continuous_const : IsOpen S)
    change IsOpen ((B.collar m).toOpenPartialHomeomorph ''
      ((B.collar m).toOpenPartialHomeomorph.source ∩ S)) at h1
    have hS' : (B.collar m).toOpenPartialHomeomorph.source ∩ S = S := inter_eq_right.mpr (hS m)
    rw [hS'] at h1
    exact (G.components.piece i).isOpen.isOpenMap_subtype_val _ h1
  let K : Set G.cutCarrier.Carrier := (G.components.piece i : Set G.cutCarrier.Carrier) \ O
  have hK : IsCompact K := (G.components.piece_compact i).diff hO
  have hKN : K ⊆ G.cutCarrier.pieceInterior (G.components.piece i) := by
    rintro x ⟨hx, hxO⟩
    refine ⟨hx, ?_⟩
    have hint : (componentCarrier G.cutCarrier G.components i).model.IsInteriorPoint
        (show (componentCarrier G.cutCarrier G.components i).Carrier from ⟨x, hx⟩) := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hb
      have hb' : (⟨x, hx⟩ : G.components.piece i) ∈ B.image := G.pieceBoundaryTori_image i ▸ hb
      obtain ⟨m, t, ht⟩ := mem_iUnion.mp hb'
      apply hxO
      refine mem_iUnion.mpr ⟨m, ⟨x, hx⟩, ⟨(t, halfZero), ?_, ht⟩, rfl⟩
      change (0 : ℝ) < 1 / 2
      norm_num
    exact (G.cutCarrier.model.isInteriorPoint_iff_isInteriorPoint_val
      (u := G.components.piece i)).mp hint
  have heq : (⋃ m, G.collarChart i m '' DifferentialGeometry.Geometry.HyperbolicPiece.collarOpenHalf)ᶜ =
      Subtype.val ⁻¹' K := by
    ext y
    simp only [mem_compl_iff, mem_iUnion, not_exists, mem_preimage]
    constructor
    · intro hy
      refine ⟨y.2.1, ?_⟩
      rintro hyO
      obtain ⟨m, _, ⟨q, hqS, rfl⟩, hyq⟩ := mem_iUnion.mp hyO
      have hq1 : q.2.val 0 < 1 := by
        change q.2.val 0 < 1 / 2 at hqS
        linarith
      obtain ⟨h, hh, hy'⟩ := G.collarChart_mem_range_of_val i m y hq1 hyq.symm
      refine hy m ⟨(q.1, h), ?_, hy'⟩
      change (h : ℝ) < 1 / 2
      rw [hh]
      exact hqS
    · rintro ⟨-, hyO⟩ m ⟨q, hq, rfl⟩
      apply hyO
      refine mem_iUnion.mpr ⟨m, _, ⟨(q.1, collarHeightIoo q.2), ?_, rfl⟩, rfl⟩
      change (collarHeightIoo q.2).val 0 < 1 / 2
      rw [collarHeightIoo_coord]
      exact hq
  rw [heq, Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_left.mpr hKN]
  exact hK


end DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

namespace DifferentialGeometry.Topology.BoundaryTori

open DifferentialGeometry.Topology.ThreeManifold.Seifert.TorusPresentation

theorem isOpenEmbedding_collarChart {W : CompactCarrier.{u}} (G : TorusPresentation W)
    (i : Fin G.components.count) (m : Fin (Fintype.card (G.OwnedSide i))) :
    IsOpenEmbedding (G.collarChart i m) :=
  collarChart_isOpenEmbedding G i m

theorem disjoint_range_collarChart {W : CompactCarrier.{u}} (G : TorusPresentation W)
    (i : Fin G.components.count) :
    Pairwise fun m m' : Fin (Fintype.card (G.OwnedSide i)) =>
      Disjoint (range (G.collarChart i m)) (range (G.collarChart i m')) :=
  collarChart_pairwise_disjoint G i

theorem isClosed_collarChart_image_half {W : CompactCarrier.{u}} (G : TorusPresentation W)
    (i : Fin G.components.count) (m : Fin (Fintype.card (G.OwnedSide i))) :
    IsClosed (G.collarChart i m '' DifferentialGeometry.Geometry.HyperbolicPiece.collarHalf) :=
  collarChart_half_image_isClosed G i m

theorem isCompact_collarChart_core {W : CompactCarrier.{u}} (G : TorusPresentation W)
    (i : Fin G.components.count) :
    IsCompact (⋃ m, G.collarChart i m ''
      DifferentialGeometry.Geometry.HyperbolicPiece.collarOpenHalf)ᶜ :=
  collarChart_openHalf_complement_isCompact G i

theorem coord_pos_of_mem_pieceInterior {W : CompactCarrier.{u}} (G : TorusPresentation W)
    (i : Fin G.components.count) (m : Fin (Fintype.card (G.OwnedSide i)))
    {q : Torus × EuclideanHalfSpace 1}
    (hq : ((G.pieceBoundaryTori i).collar m q).val ∈
      G.cutCarrier.pieceInterior (G.components.piece i)) : 0 < q.2.val 0 :=
  collarChart_coord_pos G i m hq

theorem mem_range_collarChart_of_val {W : CompactCarrier.{u}} (G : TorusPresentation W)
    (i : Fin G.components.count) (m : Fin (Fintype.card (G.OwnedSide i)))
    (y : G.cutCarrier.pieceInterior (G.components.piece i)) {q : Torus × EuclideanHalfSpace 1}
    (hq1 : q.2.val 0 < 1)
    (hy : (y : G.cutCarrier.Carrier) = ((G.pieceBoundaryTori i).collar m q).val) :
    ∃ h : Ioo (0 : ℝ) 1, (h : ℝ) = q.2.val 0 ∧ G.collarChart i m (q.1, h) = y :=
  collarChart_mem_range_of_val G i m y hq1 hy

end DifferentialGeometry.Topology.BoundaryTori

end
