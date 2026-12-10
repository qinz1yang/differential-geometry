module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.GlobalFaceFunctionsWithCorners
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialHeightLayout
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models.RadialLocalFaces

@[expose] public section

set_option autoImplicit false
noncomputable section
open Set Function Manifold
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models

def radialCuspRow : RadialTorusSlimCores.radialSlims.RowIndex := .inr (.inl 0)
def radialSlimRow : RadialTorusSlimCores.radialSlims.RowIndex := .inr (.inr (0 : Fin 1))

theorem radial_allPiece_cases (a : RadialTorusSlimCores.radialSlims.RowIndex ⊕ Bool) :
    a = .inl radialCuspRow ∨ a = .inl radialSlimRow ∨ a = .inr true ∨ a = .inr false := by
  rcases a with i | b
  · rcases i with i | b | j
    · exact Fin.elim0 i
    · have hb : b = (0 : Fin 1) := Subsingleton.elim _ _
      subst b
      exact Or.inl rfl
    · have hj : j = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance j 0
      subst j
      exact Or.inr (Or.inl rfl)
  · cases b
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem radial_piece_cusp : allPieces RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle radialCircleBundle
    (.inl radialCuspRow) = range RadialTorusCusp.cuspToCarrier := rfl

theorem radial_piece_slim : allPieces RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle radialCircleBundle
    (.inl radialSlimRow) = range RadialTorusSlim.slimToCarrier := rfl

theorem radial_piece_edge : allPieces RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle radialCircleBundle
    (.inr true) = {p | height p ≤ -(3 / 4 : ℝ)} := radial_edge_height

theorem radial_piece_circle : allPieces RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle radialCircleBundle
    (.inr false) = {p | -(3 / 4 : ℝ) ≤ height p ∧ height p ≤ -(1 / 2 : ℝ)} :=
  radialCircleBundle_region

theorem radial_pieces_cover : (⋃ a, allPieces RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle
    radialCircleBundle a) = univ := by
  apply eq_univ_of_forall
  intro p
  by_cases hc : -(1 / 4 : ℝ) ≤ height p
  · apply mem_iUnion.mpr
    refine ⟨.inl radialCuspRow, ?_⟩
    rw [radial_piece_cusp, RadialTorusCusp.cuspToCarrier_range]
    exact hc
  · by_cases hs : -(1 / 2 : ℝ) ≤ height p
    · apply mem_iUnion.mpr
      refine ⟨.inl radialSlimRow, ?_⟩
      rw [radial_piece_slim, RadialTorusSlim.slimToCarrier_range]
      exact ⟨hs, (not_le.mp hc).le⟩
    · by_cases hr : -(3 / 4 : ℝ) ≤ height p
      · apply mem_iUnion.mpr
        refine ⟨.inr false, ?_⟩
        rw [radial_piece_circle]
        exact ⟨hr, (not_le.mp hs).le⟩
      · apply mem_iUnion.mpr
        refine ⟨.inr true, ?_⟩
        rw [radial_piece_edge]
        exact (not_le.mp hr).le

theorem radial_pieces_interiors_disjoint : Pairwise fun a a' =>
    Disjoint (interior (allPieces RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle radialCircleBundle a))
      (interior (allPieces RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle radialCircleBundle a')) := by
  have hn1 : (-1 : ℝ) < -(3 / 4) := by norm_num
  have hn2 : -(3 / 4 : ℝ) < 0 := by norm_num
  have hn3 : (-1 : ℝ) < -(1 / 2) := by norm_num
  have hn4 : -(1 / 2 : ℝ) < 0 := by norm_num
  intro a b hne
  rcases radial_allPiece_cases a with ha | ha | ha | ha <;> subst a
  all_goals rcases radial_allPiece_cases b with hb | hb | hb | hb <;> subst b
  all_goals try exact (hne rfl).elim
  all_goals simp only [radial_piece_cusp, radial_piece_slim, radial_piece_edge,
    radial_piece_circle, radial_cusp_interior, radial_slim_interior,
    height_interior_le (-(3 / 4 : ℝ)) hn1 hn2,
    height_interior_band (-(3 / 4 : ℝ)) (-(1 / 2 : ℝ)) hn1 hn2 hn3 hn4]
  all_goals rw [disjoint_left]
  all_goals intro p hp hq
  all_goals simp only [mem_ofPred_eq] at hp hq
  all_goals try rcases hp with ⟨hp, hp'⟩
  all_goals try rcases hq with ⟨hq, hq'⟩
  all_goals linarith

def radialJunctions : Junctions carrier boundary RadialTorusSlimCores.radialZeros RadialTorusCores.radialCuspCores RadialTorusSlimCores.radialSlims
    RadialEdgeBundle.radialEdgeBundle radialCircleBundle where
  cover := radial_pieces_cover
  interiors_disjoint := radial_pieces_interiors_disjoint
  shared_eq := radial_shared_eq
  zero_cusp_disjoint i := Fin.elim0 i
  horizontal e := isEmptyElim e
  horizontal_disk e := isEmptyElim e
  edge_faces F := by
    rw [radial_edge_residual_disjoint]
    symm
    exact eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨e, -⟩ := mem_iUnion.1 hx
      exact isEmptyElim e
  rimBase := radialRimBase
  rimBase_smooth := radialRimBase_smooth.contMDiffOn
  rim_fibre c _ := radial_rim_fibre c
  edge_region := radial_edge_region
  local_faces := radial_local_faces
  region_eq := radialThirdRegion_eq_circleRegion
  frontier_slimExcisedRegion_eq_residualBoundary := radial_frontier_boundary
  region_boundary := radial_region_boundary
  slim_union_inter_slimExcisedRegion_eq_iUnion_endSet := radial_slim
  shared_removed := radial_shared_removed

def radialLabelledTubes : LabelledCornerTubes radialJunctions where
  base e := isEmptyElim e
  rimBase_mem e := isEmptyElim e
  chart e := isEmptyElim e
  chart_source e := isEmptyElim e
  chart_center e := isEmptyElim e
  tube_source e := isEmptyElim e
  tube_near e := isEmptyElim e
  height_eq e := isEmptyElim e
  face_eq e := isEmptyElim e
  descended e := isEmptyElim e
  descended_smooth e := isEmptyElim e
  descended_regular e := isEmptyElim e
  descended_eq e := isEmptyElim e
  vertex_side {e} := isEmptyElim e
  edge_side {e} := isEmptyElim e
  region_side {e} := isEmptyElim e

def radialRows : Rows carrier boundary where
  zero := RadialTorusSlimCores.radialZeros
  cusp := RadialTorusCores.radialCuspCores
  slim := RadialTorusSlimCores.radialSlims
  edge := RadialEdgeBundle.radialEdgeBundle
  edgeModels := radialEdgeComponentModels
  circle := radialCircleBundle
  junctions := radialJunctions
  labelledTubes := radialLabelledTubes

def radialGlobalFaces : GlobalFaceFunctionsWithLocalCorners radialRows where
  base := ⊤
  cbase_subset := fun _ _ => mem_univ _
  Face := Fin 2
  finite := inferInstance
  actualFace := radialFaceEquiv
  fn := radialCircleDefining
  smooth l := (radialCircleDefining_smooth l).contMDiffOn
  zero_regular l c _ _ := radialCircleDefining_regular l c
  base_eq := by
    change radialCircleCornerBase = {b | b ∈ (⊤ : TopologicalSpace.Opens radialCircleBase) ∧
      ∀ l : Fin 2, radialCircleDefining l b ≤ 0}
    rw [radialCircleCornerBase_eq]
    ext b
    simp
  face_eq l := by
    change {b | b ∈ radialCircleBundle.cbase ∧ radialCircleDefining l b = 0} =
      {b | b ∈ radialCircleBundle.cbase ∧ radialCircleBundle.fibre b ⊆
        circleFaceSet RadialTorusSlimCores.radialSlims RadialEdgeBundle.radialEdgeBundle (radialFaceEquiv l)}
    ext b
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hc, hz⟩
      exact ⟨hc, (radial_fibre_face_iff (l := l) (b := b)).mpr hz⟩
    · rintro ⟨hc, hf⟩
      exact ⟨hc, (radial_fibre_face_iff (l := l) (b := b)).mp hf⟩
  depth_le_two c _ := by
    simpa using Set.ncard_le_card {l : Fin 2 | radialCircleDefining l c = 0}
  double_independent c _ l l' hn hl hl' :=
    (radialCircleDefining_no_double c hn hl hl').elim
  double_registered c _ l l' hn hl hl' :=
    (radialCircleDefining_no_double c hn hl hl').elim
  canonical_near_corner e := by
    change RadialEdgeBundle.radialEdgeBundle.EdgeEnd at e
    exact isEmptyElim e

def radialPrepared : PreparedGraphManifoldRows carrier boundary where
  rows := radialRows
  globalFaces := radialGlobalFaces

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Models
