module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.BoundaryExitsKernel
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.SphereAndSlimLoopExits

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.Topology.ThreeManifold DifferentialGeometry.Topology.ThreeManifold.GraphManifold
open Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration

theorem stageIdentSrc_of_parent_bot {k : ℕ} {W : CompactCarrier.{0}} {Bs : Type}
    [TopologicalSpace Bs] (Q : SmoothSubmersion W k) [IsEmpty Q.Base] (hQ : Q.parent = ⊥)
    (q : W.Carrier → Bs) (ι : Q.Base → Bs) : StageIdentSrc Q q ι ∅ :=
  ⟨Topology.IsEmbedding.of_subsingleton ι, fun x => isEmptyElim (Q.proj x), by
    rw [hQ]
    exact TopologicalSpace.Opens.coe_bot⟩

local instance isEmpty_slimEmptyBaseB :
    IsEmpty (SlimSubmersion.empty zeroW).toSmoothSubmersion.Base :=
  inferInstanceAs (IsEmpty PEmpty.{1})

local instance isEmpty_edgeEmptyBaseB :
    IsEmpty (EdgeHeightSubmersion.empty zeroW).toSmoothSubmersion.Base :=
  inferInstanceAs (IsEmpty PEmpty.{1})

local instance isEmpty_circleEmptyBaseB : IsEmpty (SmoothSubmersion.empty zeroW 2).Base :=
  inferInstanceAs (IsEmpty PEmpty.{1})

local instance isEmpty_edgeEmptyBaseBL :
    IsEmpty (EdgeHeightSubmersion.empty slimWc).toSmoothSubmersion.Base :=
  inferInstanceAs (IsEmpty PEmpty.{1})

local instance isEmpty_circleEmptyBaseBL : IsEmpty (SmoothSubmersion.empty slimWc 2).Base :=
  inferInstanceAs (IsEmpty PEmpty.{1})

def sphereBoundaryData : BoundaryExitsData zeroW PUnit.{1} 0 (Fin 1) where
  q0 := fun _ => PUnit.unit
  q1 := fun _ => PUnit.unit
  q2 := fun _ => PUnit.unit
  src0 := ∅
  src1 := ∅
  src2 := ∅
  eParent := ∅
  base0 := ∅
  base1 := ∅
  height := fun _ => 0
  lvl := 0
  Dset := ∅
  slimPiece := ∅
  edgePiece := ∅
  remainder := ∅
  M₁ := ∅
  M₂ := ∅
  zdom := fun _ => univ
  zdef := fun _ => wholeFunction standardThreeSphere
  cuspCore := fun i => i.elim0
  cuspFront := fun i => i.elim0
  cuspFn := fun i => i.elim0

def sphereBoundaryKernel :
    BoundaryExitsKernel sphereBoundaryData (fun i => i.elim0) where
  Et := BoundaryTori.empty zeroW
  labels_eq := fun i => i.elim0
  zero := zeroDomains
  zero_link := ⟨finCongr rfl, fun _ => ⟨zeroClosedPiece_cover, rfl⟩⟩
  cusp := zeroCusps
  cusp_link := fun i => i.elim0
  slim := SlimSubmersion.empty zeroW
  edge := EdgeHeightSubmersion.empty zeroW
  circle := SmoothSubmersion.empty zeroW 2
  ιslim := fun b => PEmpty.elim b
  ιedge := fun b => PEmpty.elim b
  ιcircle := fun b => PEmpty.elim b
  slim_ident := stageIdentSrc_of_parent_bot _ rfl _ _
  edge_ident := stageIdentSrc_of_parent_bot _ rfl _ _
  circle_ident := stageIdentSrc_of_parent_bot _ rfl _ _
  edge_range := by
    rintro y ⟨b, -⟩
    exact isEmptyElim b
  circle_range := by
    rintro y ⟨b, -⟩
    exact isEmptyElim b
  edge_height := fun x => (CircleRegion.false_of_bot zeroW x).elim
  edge_level := rfl
  cut := sphereCutChoice
  cut_D₃ := image_empty _
  cut_C₂ := (image_empty _).trans (image_empty _).symm
  cut_C₁ := (image_empty _).trans (image_empty _).symm
  comp := @Equiv.equivOfIsEmpty _ _ isEmpty_actualComponent_empty
    isEmpty_actualComponent_empty
  comp_eq := fun c => (isEmpty_actualComponent_empty.false c).elim
  edgePiece_eq := by simp [sphereBoundaryData]
  geometry := sphereCutGeometry
  src1_eq := (empty_inter _).symm
  slimPiece_eq := (empty_inter _).symm
  M₁_eq := by simp [sphereBoundaryData, iUnion_const]
  M₂_eq := (empty_sdiff _).symm
  remainder_eq := (empty_sdiff _).symm
  remainder_sat := (empty_inter _).symm

theorem sphere_boundaryKernel_rows :
    ∃ Rw : Rows zeroW (BoundaryTori.empty zeroW),
      Rw.zero.count = 1 ∧ (∀ k, range (Rw.zero.piece k).map = univ) ∧
      zeroCuspComplement Rw.zero Rw.cusp = ∅ ∧ edgeExcisedRegion Rw.slim Rw.edge = ∅ := by
  obtain ⟨Rw, ⟨σ, hσ⟩, -, -, -, -, h1, -, h3⟩ := sphereBoundaryKernel.rows_link
  exact ⟨Rw, Fin.equiv_iff_eq.1 ⟨σ⟩, fun k => (hσ k).1, h1, h3⟩

theorem empty_inter_inter {α : Type*} (s t : Set α) : (∅ : Set α) = ∅ ∩ s ∩ t := by simp

theorem univ_eq_inter_preimage {α β : Type*} (f : α → β) :
    (univ : Set α) = univ ∩ f ⁻¹' univ := by simp

theorem univ_eq_compl_interior_fin0 {α : Type*} [TopologicalSpace α] (f g : Fin 0 → Set α) :
    (univ : Set α) = (interior ((⋃ k, f k) ∪ ⋃ i, g i))ᶜ := by simp

def slimLoopBoundaryData : BoundaryExitsData slimWc Circle 0 (Fin 0) where
  q0 := fun _ => 1
  q1 := fun _ => 1
  q2 := slimLoopQ
  src0 := ∅
  src1 := ∅
  src2 := univ
  eParent := ∅
  base0 := ∅
  base1 := ∅
  height := fun _ => 0
  lvl := 0
  Dset := univ
  slimPiece := univ
  edgePiece := ∅
  remainder := ∅
  M₁ := univ
  M₂ := ∅
  zdom := fun i => i.elim0
  zdef := fun i => i.elim0
  cuspCore := fun i => i.elim0
  cuspFront := fun i => i.elim0
  cuspFn := fun i => i.elim0

def slimLoopBoundaryKernel :
    BoundaryExitsKernel slimLoopBoundaryData (fun i => i.elim0) where
  Et := BoundaryTori.empty slimWc
  labels_eq := fun i => i.elim0
  zero := slimZero
  zero_link := ⟨finCongr rfl, fun i => i.elim0⟩
  cusp := slimCusps
  cusp_link := fun i => i.elim0
  slim := slimLoopSubmersion
  edge := EdgeHeightSubmersion.empty slimWc
  circle := SmoothSubmersion.empty slimWc 2
  ιslim := id
  ιedge := fun b => PEmpty.elim b
  ιcircle := fun b => PEmpty.elim b
  slim_ident := ⟨Topology.IsEmbedding.id, fun _ => rfl, TopologicalSpace.Opens.coe_top⟩
  edge_ident := stageIdentSrc_of_parent_bot _ rfl _ _
  circle_ident := stageIdentSrc_of_parent_bot _ rfl _ _
  edge_range := by
    rintro y ⟨b, -⟩
    exact isEmptyElim b
  circle_range := by
    rintro y ⟨b, -⟩
    exact isEmptyElim b
  edge_height := fun x => (CircleRegion.false_of_bot slimWc x).elim
  edge_level := rfl
  cut := slimLoopCutChoice
  cut_D₃ := image_id _
  cut_C₂ := (image_empty _).trans (image_empty _).symm
  cut_C₁ := (image_empty _).trans (image_empty _).symm
  comp := Equiv.refl _
  comp_eq := fun _ => image_id _
  edgePiece_eq := empty_inter_inter _ _
  geometry := slimLoopCutGeometry
  src1_eq := (empty_inter _).symm
  slimPiece_eq := univ_eq_inter_preimage _
  M₁_eq := univ_eq_compl_interior_fin0 _ _
  M₂_eq := by
    change (∅ : Set slimWc.Carrier) = univ \ relInt univ univ
    rw [relativeInteriorUniv_c, Set.sdiff_self]
  remainder_eq := (empty_sdiff _).symm
  remainder_sat := (empty_inter _).symm

theorem slimLoop_boundaryKernel_rows :
    ∃ Rw : Rows slimWc (BoundaryTori.empty slimWc),
      Rw.slim.union = univ ∧
      (∃ σ : Fin Rw.slim.count ≃ Component (univ : Set Circle), ∀ j,
        range (Rw.slim.piece j).map = univ ∩ slimLoopQ ⁻¹' (σ j).1) ∧
      zeroCuspComplement Rw.zero Rw.cusp = univ ∧ slimExcisedRegion Rw.slim = ∅ := by
  obtain ⟨Rw, -, -, hs, -, -, h1, h2, -⟩ := slimLoopBoundaryKernel.rows_link
  exact ⟨Rw, hs.1, hs.2, h1, h2⟩

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.Configuration
