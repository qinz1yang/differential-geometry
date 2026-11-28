module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.StageCutGeometry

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

def SmoothSubmersion.empty (W : CompactCarrier.{u}) (k : ℕ) : SmoothSubmersion W k where
  Base := PEmpty.{u + 1}
  baseCharts := ChartedSpace.empty _ _
  baseSmooth := by
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin k)) PEmpty.{u + 1} := ChartedSpace.empty _ _
    exact IsManifold.empty ∞
  parent := ⊥
  parent_interior := by simp
  proj := CircleRegion.emptyProj W
  proj_smooth x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  proj_submersion x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim

def SlimSubmersion.empty (W : CompactCarrier.{u}) : SlimSubmersion W where
  toSmoothSubmersion := SmoothSubmersion.empty W 1
  C₃ := ∅
  slabImage := ∅
  facePoints := ∅

def EdgeHeightSubmersion.empty (W : CompactCarrier.{u}) : EdgeHeightSubmersion W where
  toSmoothSubmersion := SmoothSubmersion.empty W 1
  height x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  height_smooth x := (TopologicalSpace.Opens.mem_bot.mp x.2).elim
  level := 0

instance isEmptySmoothSubmersionEmptyBase (W : CompactCarrier) (k : ℕ) :
    IsEmpty (SmoothSubmersion.empty W k).Base := inferInstanceAs (IsEmpty PEmpty)
instance isEmptyEdgeHeightSubmersionEmptyBase (W : CompactCarrier) :
    IsEmpty (EdgeHeightSubmersion.empty W).toSmoothSubmersion.Base := inferInstanceAs (IsEmpty PEmpty)

def SmoothDecompositionGeometry.smoothGeometry (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W) :
    SmoothDecompositionGeometry W E where
  zero := Z
  cusp := C
  slim := Sl
  edge := EdgeHeightSubmersion.empty W
  circle := SmoothSubmersion.empty W 2

def CutChoice.cutChoice (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
    (K₃ D₃ : Set Sl.Base) (hK : IsCompact K₃) (hD : IsCompact D₃) (hD₃ : D₃ = K₃ ∩ Sl.C₃)
    (hreq : Sl.slabImage ∪ Sl.facePoints ⊆ interior K₃)
    (hfaces : Disjoint (frontier K₃) Sl.facePoints) :
    CutChoice (SmoothDecompositionGeometry.smoothGeometry Z C Sl) where
  K₃ := K₃
  D₃ := D₃
  C₂ := ∅
  C₁ := ∅
  edgeBaseOpen := ⊥
  circleBaseOpen := ⊥
  K₃_compact := hK
  D₃_compact := hD
  D₃_eq := hD₃
  K₃_req := hreq
  K₃_faces := hfaces
  C₂_sub := subset_refl _
  C₁_sub := subset_refl _
  edgeBaseOpen_empty := fun _ => rfl

section SlimOnly

variable (Z : ZeroDomains W) (C : CuspCores W E) (Sl : SlimSubmersion W)
  (D : CutChoice (SmoothDecompositionGeometry.smoothGeometry Z C Sl))

theorem slimOnly_edgeSource_isEmpty : IsEmpty D.edgeSource :=
  ⟨fun x => TopologicalSpace.Opens.mem_bot.mp
    ((SmoothDecompositionGeometry.smoothGeometry Z C Sl).edge.exists_of_mem_restrictParent x.2).1⟩

theorem slimOnly_circleSource_isEmpty : IsEmpty D.circleSource :=
  ⟨fun x => TopologicalSpace.Opens.mem_bot.mp
    ((SmoothDecompositionGeometry.smoothGeometry Z C Sl).circle.exists_of_mem_restrictParent x.2).1⟩

theorem slimOnly_edgeSet_eq_empty : D.edgeSet = ∅ :=
  eq_empty_of_forall_notMem fun _x ⟨h, _, _⟩ => TopologicalSpace.Opens.mem_bot.mp h

theorem slimOnly_circleRegion_eq_empty : D.circleRegion = ∅ :=
  eq_empty_of_forall_notMem fun _x ⟨h, _⟩ => TopologicalSpace.Opens.mem_bot.mp h

theorem slimOnly_edgeBoundaryRegion_eq_empty_of_slimBoundaryRegion_eq_empty (hM2 : D.M₂ = ∅) : D.M₃ = ∅ := by
  change D.M₂ \ _ = ∅
  rw [hM2, empty_sdiff]

theorem EdgeCutFacts.edgeCutFacts : EdgeCutFacts (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D where
  rank_two x := (slimOnly_edgeSource_isEmpty Z C Sl D).false x |>.elim
  proper K _ := by
    convert isCompact_empty using 1
    exact eq_empty_of_forall_notMem fun _ ⟨x, _, _⟩ =>
      (slimOnly_edgeSource_isEmpty Z C Sl D).false x
  fibre_disk c := PEmpty.elim c.1
  cbase_compact := by
    convert isCompact_empty using 1
    exact eq_empty_of_forall_notMem fun c _ => PEmpty.elim c.1
  cbase_domain c _ := PEmpty.elim c.1

def CircleCutFacts.circleCutFacts (hM3 : D.M₃ = ∅) :
    CircleCutFacts (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D where
  neighborhood c := PEmpty.elim c.1
  mem_neighborhood c := PEmpty.elim c.1
  trivialization c := PEmpty.elim c.1
  projection_trivialization c := PEmpty.elim c.1
  proper K _ := by
    convert isCompact_empty using 1
    exact eq_empty_of_forall_notMem fun _ ⟨x, _, _⟩ =>
      (slimOnly_circleSource_isEmpty Z C Sl D).false x
  cbase_compact := by
    convert isCompact_empty using 1
    exact eq_empty_of_forall_notMem fun c _ => PEmpty.elim c.1
  saturation := hM3.trans (slimOnly_circleRegion_eq_empty Z C Sl D).symm

instance slimOnly_edgeBaseComponent_isEmpty :
    IsEmpty (edgeBundleOfCut (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D
      (EdgeCutFacts.edgeCutFacts Z C Sl D)).EdgeBaseComponent :=
  ⟨fun K => by
    obtain ⟨x, -, -⟩ := K.2
    exact PEmpty.elim x.1⟩

instance slimOnly_edgeEnd_isEmpty :
    IsEmpty (edgeBundleOfCut (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D
      (EdgeCutFacts.edgeCutFacts Z C Sl D)).EdgeEnd :=
  ⟨fun e => PEmpty.elim e.1.1⟩

def SlimOnlyCutGeometry.edgeComponentModels :
    EdgeComponentModels (edgeBundleOfCut (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D
      (EdgeCutFacts.edgeCutFacts Z C Sl D)) where
  intervalCount := 0
  circleCount := 0
  componentEquiv := Equiv.equivOfIsEmpty _ _
  intervalBase i := i.elim0
  intervalBase_embedding i := i.elim0
  intervalBase_range i := i.elim0
  circleBase j := j.elim0
  circleBase_embedding j := j.elim0
  circleBase_range j := j.elim0
  endpointEquiv := Equiv.equivOfIsEmpty _ _
  endpointEquiv_apply i := i.elim0
  intervalTriv i := i.elim0
  intervalTriv_range i := i.elim0
  intervalTriv_proj i := i.elim0
  intervalTriv_disk i := i.elim0
  intervalTriv_rim i := i.elim0
  circleTriv j := j.elim0
  circleTriv_smooth j := j.elim0
  circleTriv_mfderiv j := j.elim0
  circleTriv_injective j := j.elim0
  circleTriv_range j := j.elim0
  circleTriv_proj j := j.elim0
  circleTriv_disk j := j.elim0
  circleTriv_rim j := j.elim0

def CutRows.rows (S : SlimCutPieces (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D)
    (hM3 : D.M₃ = ∅) : CutRows (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D where
  slim := S
  edgeFacts := EdgeCutFacts.edgeCutFacts Z C Sl D
  circleFacts := CircleCutFacts.circleCutFacts Z C Sl D hM3
  edgeModels := SlimOnlyCutGeometry.edgeComponentModels Z C Sl D

theorem slimOnly_vertical_eq_empty (S : SlimCutPieces (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D)
    (hM3 : D.M₃ = ∅) : (CutRows.rows Z C Sl D S hM3).edge.vertical = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨x, _, _⟩ => (slimOnly_edgeSource_isEmpty Z C Sl D).false x

theorem slimOnly_horizontalDisks_eq_empty (S : SlimCutPieces (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D)
    (hM3 : D.M₃ = ∅) : (CutRows.rows Z C Sl D S hM3).edge.horizontalDisks = ∅ :=
  iUnion_eq_empty.2 fun e => PEmpty.elim e.1.1

def CutGeometry.ofSlim (S : SlimCutPieces (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D)
    (hM2 : D.M₂ = ∅)
    (hcover : ((⋃ i, range (Z.piece i).map) ∪ ⋃ b, range (C.piece b).map) ∪ D.slimSet ∪ D.M₂ =
      univ)
    (hsub : D.slimSet ⊆ zeroCuspComplement Z C)
    (hZC : ∀ i b, Disjoint (range (Z.piece i).map) (range (C.piece b).map))
    (hRes : IsEmpty S.pieces.ResidualFace) (hSh : IsEmpty (SharedFace S.pieces)) :
    CutGeometry (SmoothDecompositionGeometry.smoothGeometry Z C Sl) D where
  rows := CutRows.rows Z C Sl D S (slimOnly_edgeBoundaryRegion_eq_empty_of_slimBoundaryRegion_eq_empty Z C Sl D hM2)
  cover :=
    { cover := hcover
      slimSet_subset_M₁ := hsub
      edgeSet_subset_M₂ := by
        rw [slimOnly_edgeSet_eq_empty Z C Sl D]
        exact empty_subset _
      zero_cusp_disjoint := hZC }
  faces :=
    { horizontal := fun e => PEmpty.elim e.1.1
      horizontal_disk := fun e => PEmpty.elim e.1.1
      edge_faces := fun F => (hRes.false F).elim
      frontier_M₂_eq_residualBoundary := by
        rw [hM2, frontier_empty]
        exact (iUnion_eq_empty.2 fun F => (hRes.false F).elim).symm
      region_boundary := by
        rw [slimOnly_edgeBoundaryRegion_eq_empty_of_slimBoundaryRegion_eq_empty Z C Sl D hM2, empty_inter]
        change ∅ = S.pieces.residualBoundary \ _
        rw [show S.pieces.residualBoundary = ∅ from iUnion_eq_empty.2 fun F => (hRes.false F).elim,
          empty_sdiff]
      slimSet_inter_M₂_eq_iUnion_endSet := by
        rw [hM2, inter_empty]
        exact (iUnion_eq_empty.2 fun e => (hRes.false (Sum.inr e)).elim).symm
      shared_removed := fun σ => (hSh.false σ).elim }
  rims :=
    { rimBase := fun c => PEmpty.elim c.1
      rimBase_smooth := fun c _ => PEmpty.elim c.1
      rim_fibre := fun c _ => PEmpty.elim c.1
      edge_region := by
        rw [slimOnly_edgeSet_eq_empty Z C Sl D, empty_inter]
        exact (slimOnly_vertical_eq_empty Z C Sl D S (slimOnly_edgeBoundaryRegion_eq_empty_of_slimBoundaryRegion_eq_empty Z C Sl D hM2)).symm
      local_faces := fun c _ => PEmpty.elim c.1 }
  corners :=
    { descent := fun e => PEmpty.elim e.1.1
      rank := fun e => PEmpty.elim e.1.1
      descended := fun e => PEmpty.elim e.1.1 }

end SlimOnly

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
