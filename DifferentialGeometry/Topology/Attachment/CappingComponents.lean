module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Logic.Relation
public import DifferentialGeometry.Topology.Attachment.Basic

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Function Relation
open scoped Topology

namespace DifferentialGeometry.Topology.Attachment

abbrev CappingSphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

def cappingSphereToClosedCell (z : CappingSphere) : ClosedCell 3 :=
  ⟨z.1, le_of_eq (by simpa only [Metric.mem_sphere, dist_zero_right] using z.2)⟩

private instance cappingSphere_preconnectedSpace : PreconnectedSpace CappingSphere := by
  have : ConnectedSpace CappingSphere := isConnected_iff_connectedSpace.mp
    (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
      (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
  infer_instance

private theorem closedCell_three_preconnectedSpace : PreconnectedSpace (ClosedCell 3) := by
  let e : ClosedCell 3 ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    Homeomorph.setCongr (by
      ext x
      change ‖x‖ ≤ 1 ↔ dist x 0 ≤ 1
      rw [dist_zero_right])
  let _ : ContractibleSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Metric.contractibleSpace_closedBall (by norm_num)
  let _ : ContractibleSpace (ClosedCell 3) := e.contractibleSpace
  infer_instance

structure TubeSystem (M : Type*) [TopologicalSpace M] where
  Index : Type
  finiteIndex : Fintype Index
  core : Set M
  coreBoundarySphere : Index × Bool → C(CappingSphere, core)

attribute [instance] TubeSystem.finiteIndex

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

abbrev Boundary := T.Index × Bool

end TubeSystem

structure Capping {M : Type*} [TopologicalSpace M] (T : TubeSystem M)
    (N : Type*) [TopologicalSpace N] where
  coreInclusion : C(T.core, N)
  coreEmbedding : Topology.IsEmbedding coreInclusion
  cap : T.Boundary → C(ClosedCell 3, N)
  capEmbedding : ∀ b, Topology.IsEmbedding (cap b)
  attaching : T.Boundary → CappingSphere ≃ₜ CappingSphere
  boundary_eq : ∀ b z,
    cap b (cappingSphereToClosedCell z) = coreInclusion (T.coreBoundarySphere b (attaching b z))
  exhaustive : Set.range coreInclusion ∪ (⋃ b, Set.range (cap b)) = univ
  core_cap_intersection : ∀ b,
    Set.range coreInclusion ∩ Set.range (cap b) =
      Set.range (coreInclusion.comp (T.coreBoundarySphere b))
  cap_disjoint : Pairwise fun b b' => Disjoint (Set.range (cap b)) (Set.range (cap b'))

namespace Capping

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    {T : TubeSystem M} (K : Capping T N)

def componentMap : ConnectedComponents T.core → ConnectedComponents N :=
  K.coreInclusion.continuous.connectedComponentsMap

@[simp] theorem componentMap_mk (x : T.core) :
    K.componentMap (ConnectedComponents.mk x) = ConnectedComponents.mk (K.coreInclusion x) := rfl

private noncomputable def spherePoint : CappingSphere :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private theorem coreBoundary_preconnected (b : T.Boundary) :
    IsPreconnected (Set.range (T.coreBoundarySphere b)) :=
  isPreconnected_range (T.coreBoundarySphere b).continuous

private noncomputable def capComponent (b : T.Boundary) : ConnectedComponents T.core :=
  ConnectedComponents.mk (T.coreBoundarySphere b spherePoint)

private theorem coreBoundary_subset_fiber (b : T.Boundary) :
    Set.range (T.coreBoundarySphere b) ⊆
      {z : T.core | ConnectedComponents.mk z = capComponent (T := T) b} := by
  intro z hz
  exact ConnectedComponents.coe_eq_coe'.mpr
    ((coreBoundary_preconnected (T := T) b).subset_connectedComponent
      (⟨spherePoint, rfl⟩ :
        (T.coreBoundarySphere b) spherePoint ∈ Set.range (T.coreBoundarySphere b)) hz)

private theorem capRange_preconnected (b : T.Boundary) :
    IsPreconnected (Set.range (K.cap b)) := by
  let _ : PreconnectedSpace (ClosedCell 3) := closedCell_three_preconnectedSpace
  exact isPreconnected_range (K.cap b).continuous

private noncomputable def piece (D : ConnectedComponents T.core) : Set N :=
  K.coreInclusion '' {z : T.core | ConnectedComponents.mk z = D} ∪
    ⋃ (b : {b : T.Boundary // capComponent (T := T) b = D}), Set.range (K.cap b.1)

private noncomputable def pieceAux (D : ConnectedComponents T.core) :
    Option {b : T.Boundary // capComponent (T := T) b = D} → Set N
  | none => K.coreInclusion '' {z : T.core | ConnectedComponents.mk z = D}
  | some b => Set.range (K.cap b.1)

private theorem cap_range_subset_piece (b : T.Boundary) :
    Set.range (K.cap b) ⊆ piece K (capComponent (T := T) b) := by
  intro n hn
  exact Or.inr (mem_iUnion.mpr ⟨⟨b, rfl⟩, hn⟩)

private theorem coreInclusion_mem_piece_iff {D : ConnectedComponents T.core} {z : T.core} :
    K.coreInclusion z ∈ piece K D ↔ ConnectedComponents.mk z = D := by
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨w, hw, hwz⟩ := h
      have hwz' : w = z := K.coreEmbedding.injective hwz
      rw [← hwz']
      exact hw
    · obtain ⟨⟨b, hb⟩, hbn⟩ := mem_iUnion.mp h
      have hmem : K.coreInclusion z ∈ Set.range K.coreInclusion ∩ Set.range (K.cap b) :=
        ⟨⟨z, rfl⟩, hbn⟩
      rw [K.core_cap_intersection b] at hmem
      obtain ⟨y, hy⟩ := hmem
      have hy' : T.coreBoundarySphere b y = z := K.coreEmbedding.injective hy
      have hz' : ConnectedComponents.mk z = capComponent (T := T) b := by
        rw [← hy']
        exact coreBoundary_subset_fiber (T := T) b ⟨y, rfl⟩
      rw [hz', hb]
  · intro hz
    exact Or.inl ⟨z, hz, rfl⟩

private theorem corePart_preconnected (D : ConnectedComponents T.core) :
    IsPreconnected (K.coreInclusion '' {z : T.core | ConnectedComponents.mk z = D}) := by
  obtain ⟨z₀, rfl⟩ := ConnectedComponents.surjective_coe D
  have hset : {z : T.core | ConnectedComponents.mk z = ConnectedComponents.mk z₀} =
      connectedComponent z₀ := connectedComponents_preimage_singleton
  rw [hset]
  exact isPreconnected_connectedComponent.image _ K.coreInclusion.continuous.continuousOn

private theorem boundaryPoint_mem_corePart (b : T.Boundary) :
    K.coreInclusion (T.coreBoundarySphere b (K.attaching b spherePoint)) ∈
      K.coreInclusion '' {z : T.core | ConnectedComponents.mk z = capComponent (T := T) b} :=
  ⟨_, coreBoundary_subset_fiber (T := T) b ⟨K.attaching b spherePoint, rfl⟩, rfl⟩

private theorem boundaryPoint_mem_capRange (b : T.Boundary) :
    K.coreInclusion (T.coreBoundarySphere b (K.attaching b spherePoint)) ∈ Set.range (K.cap b) :=
  ⟨cappingSphereToClosedCell spherePoint, K.boundary_eq b spherePoint⟩

private theorem pieceAux_link (D : ConnectedComponents T.core)
    (b : {b : T.Boundary // capComponent (T := T) b = D}) :
    (pieceAux K D none ∩ pieceAux K D (some b)).Nonempty := by
  refine ⟨K.coreInclusion (T.coreBoundarySphere b.1 (K.attaching b.1 spherePoint)), ?_, ?_⟩
  · refine ⟨T.coreBoundarySphere b.1 (K.attaching b.1 spherePoint), ?_, rfl⟩
    exact (coreBoundary_subset_fiber (T := T) b.1
      ⟨K.attaching b.1 spherePoint, rfl⟩).trans b.2
  · exact boundaryPoint_mem_capRange K b.1

private theorem piece_preconnected (D : ConnectedComponents T.core) :
    IsPreconnected (piece K D) := by
  have hunion : (⋃ i, pieceAux K D i) = piece K D := by
    rw [iUnion_option, piece]
    simp only [pieceAux]
  have hlink : ∀ i j, ReflTransGen
      (fun i j => (pieceAux K D i ∩ pieceAux K D j).Nonempty) i j := by
    intro i j
    match i, j with
    | none, none => exact ReflTransGen.refl
    | none, some b => exact ReflTransGen.single (pieceAux_link K D b)
    | some b, none =>
      obtain ⟨x, hx⟩ := pieceAux_link K D b
      exact ReflTransGen.single ⟨x, hx.2, hx.1⟩
    | some b, some b' =>
      obtain ⟨x, hx⟩ := pieceAux_link K D b
      exact (ReflTransGen.single (show (pieceAux K D (some b) ∩
        pieceAux K D none).Nonempty from ⟨x, hx.2, hx.1⟩)).tail (pieceAux_link K D b')
  have hpc : IsPreconnected (⋃ i, pieceAux K D i) :=
    IsPreconnected.iUnion_of_reflTransGen
      (fun i => by cases i with
        | none => exact corePart_preconnected K D
        | some b => exact capRange_preconnected K b.1) hlink
  rwa [hunion] at hpc

private theorem piece_isClosed [CompactSpace T.core] [T2Space N]
    (D : ConnectedComponents T.core) : IsClosed (piece K D) := by
  obtain ⟨z₀, rfl⟩ := ConnectedComponents.surjective_coe D
  have hset : {z : T.core | ConnectedComponents.mk z = ConnectedComponents.mk z₀} =
      connectedComponent z₀ := connectedComponents_preimage_singleton
  have hcore : IsClosed (K.coreInclusion '' {z : T.core |
      ConnectedComponents.mk z = ConnectedComponents.mk z₀}) := by
    rw [hset]
    exact (IsCompact.image (isClosed_connectedComponent).isCompact
      K.coreInclusion.continuous).isClosed
  have hfin : ({b : T.Boundary | capComponent (T := T) b = ConnectedComponents.mk z₀}).Finite :=
    Set.toFinite _
  have hcaps : IsClosed (⋃ b ∈
      {b : T.Boundary | capComponent (T := T) b = ConnectedComponents.mk z₀},
      Set.range (K.cap b)) := by
    refine hfin.isClosed_biUnion ?_
    intro b _
    exact (isCompact_range (K.cap b).continuous).isClosed
  rw [piece]
  refine hcore.union ?_
  rw [iUnion_subtype]
  exact hcaps

private theorem piece_cover : ⋃ D, piece K D = univ := by
  refine eq_univ_of_forall ?_
  intro n
  have hn : n ∈ Set.range K.coreInclusion ∪ ⋃ b, Set.range (K.cap b) := by
    rw [K.exhaustive]
    trivial
  rcases hn with hn | hn
  · obtain ⟨z, rfl⟩ := hn
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk z,
      (coreInclusion_mem_piece_iff K).mpr rfl⟩
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hn
    exact mem_iUnion.mpr ⟨capComponent (T := T) b, cap_range_subset_piece K b hb⟩

private theorem piece_pairwise_disjoint : Pairwise (Disjoint on piece K) := by
  intro D D' hne
  rw [Function.onFun, disjoint_left]
  intro n hn hn'
  by_cases hcore : n ∈ Set.range K.coreInclusion
  · obtain ⟨z, rfl⟩ := hcore
    exact hne (((coreInclusion_mem_piece_iff K).mp hn).symm.trans
      ((coreInclusion_mem_piece_iff K).mp hn'))
  · have hnuc : n ∈ ⋃ (b : {b : T.Boundary //
        capComponent (T := T) b = D}), Set.range (K.cap b.1) := by
      rcases hn with hn | hn
      · obtain ⟨w, -, hwn⟩ := hn
        exact absurd ⟨w, hwn⟩ hcore
      · exact hn
    have hnuc' : n ∈ ⋃ (b : {b : T.Boundary //
        capComponent (T := T) b = D'}), Set.range (K.cap b.1) := by
      rcases hn' with hn' | hn'
      · obtain ⟨w, -, hwn⟩ := hn'
        exact absurd ⟨w, hwn⟩ hcore
      · exact hn'
    obtain ⟨⟨b, hb⟩, hbn⟩ := mem_iUnion.mp hnuc
    obtain ⟨⟨b', hb'⟩, hb'n⟩ := mem_iUnion.mp hnuc'
    have hbb' : b ≠ b' := by
      intro hEq
      exact hne (by rw [← hb, ← hb', hEq])
    exact Set.disjoint_left.mp (K.cap_disjoint hbb') hbn hb'n

private theorem rfs_cap_component_bijection [CompactSpace T.core] [LocallyConnectedSpace T.core]
    [T2Space N] : Function.Bijective K.componentMap := by
  constructor
  · intro a b hab
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    have hab' : ConnectedComponents.mk (K.coreInclusion x) =
        ConnectedComponents.mk (K.coreInclusion y) := by
      simpa only [componentMap, Continuous.connectedComponentsMap_mk] using hab
    have hmem : K.coreInclusion y ∈ connectedComponent (K.coreInclusion x) :=
      ConnectedComponents.coe_eq_coe'.mp hab'.symm
    have hx : K.coreInclusion x ∈ piece K (ConnectedComponents.mk x) :=
      (coreInclusion_mem_piece_iff K).mpr rfl
    have hxmem : K.coreInclusion x ∈ connectedComponent (K.coreInclusion x) := mem_connectedComponent
    set v := ⋃ D' ∈ {D' : ConnectedComponents T.core | D' ≠ ConnectedComponents.mk x},
      piece K D' with hv
    have hvc : IsClosed v := by
      rw [hv]
      refine (Set.toFinite
        ({D' : ConnectedComponents T.core | D' ≠ ConnectedComponents.mk x})).isClosed_biUnion ?_
      intro D' _
      exact piece_isClosed K D'
    have hsub : connectedComponent (K.coreInclusion x) ⊆
        piece K (ConnectedComponents.mk x) ∪ v := by
      intro n _
      have hn' : n ∈ ⋃ D', piece K D' := by
        rw [piece_cover K]
        exact mem_univ n
      obtain ⟨D', hD'⟩ := mem_iUnion.mp hn'
      by_cases hD : D' = ConnectedComponents.mk x
      · exact Or.inl (hD ▸ hD')
      · exact Or.inr (mem_iUnion.mpr ⟨D', mem_iUnion.mpr ⟨hD, hD'⟩⟩)
    have hdisj : connectedComponent (K.coreInclusion x) ∩
        (piece K (ConnectedComponents.mk x) ∩ v) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro n ⟨_, hnu, hnv⟩
      obtain ⟨D', hD'⟩ := mem_iUnion.mp hnv
      obtain ⟨hD'ne, hnD'⟩ := mem_iUnion.mp hD'
      exact Set.disjoint_left.mp (piece_pairwise_disjoint K hD'ne) hnD' hnu
    rcases (isPreconnected_iff_subset_of_disjoint_closed.mp
      (isPreconnected_connectedComponent (x := K.coreInclusion x)))
      (piece K (ConnectedComponents.mk x)) v (piece_isClosed K _) hvc hsub hdisj with hCu | hCv
    · exact ((coreInclusion_mem_piece_iff K).mp (hCu hmem)).symm
    · exact absurd (hCv hxmem) (fun hxuv =>
        (Set.eq_empty_iff_forall_notMem.mp hdisj) (K.coreInclusion x) ⟨hxmem, hx, hxuv⟩)
  · intro c
    obtain ⟨n, rfl⟩ := ConnectedComponents.surjective_coe c
    have hn' : n ∈ ⋃ D, piece K D := by
      rw [piece_cover K]
      exact mem_univ n
    obtain ⟨D, hD⟩ := mem_iUnion.mp hn'
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe D
    have hzn : n ∈ piece K (ConnectedComponents.mk z) := hD
    have hzc : K.coreInclusion z ∈ piece K (ConnectedComponents.mk z) :=
      (coreInclusion_mem_piece_iff K).mpr rfl
    have hsame : ConnectedComponents.mk n = ConnectedComponents.mk (K.coreInclusion z) :=
      ConnectedComponents.coe_eq_coe'.mpr
        (((piece_preconnected K (ConnectedComponents.mk z)).subset_connectedComponent
          hzc) hzn)
    exact ⟨ConnectedComponents.mk z, by
      simpa only [componentMap, Continuous.connectedComponentsMap_mk] using hsame.symm⟩

private theorem cap_mem_connectedComponent_boundary
    [CompactSpace T.core] [LocallyConnectedSpace T.core] [T2Space N]
    (b : T.Boundary) (z : ClosedCell 3) (q : CappingSphere) :
    K.cap b z ∈ connectedComponent
      (K.coreInclusion (T.coreBoundarySphere b (K.attaching b q))) := by
  let _ : PreconnectedSpace (ClosedCell 3) := closedCell_three_preconnectedSpace
  have hconn : IsPreconnected (Set.range (K.cap b)) := isPreconnected_range (K.cap b).continuous
  have hbase : K.coreInclusion (T.coreBoundarySphere b (K.attaching b q)) ∈
      Set.range (K.cap b) := ⟨cappingSphereToClosedCell q, K.boundary_eq b q⟩
  exact hconn.subset_connectedComponent hbase (mem_range_self z)

theorem image_connectedComponent_union_eq_connectedComponent
    [CompactSpace T.core] [LocallyConnectedSpace T.core] [T2Space N]
    (x : T.core) (B : Set T.Boundary)
    (hB : ∀ b ∈ B, Set.range (T.coreBoundarySphere b) ⊆ connectedComponent x)
    (hex : ∀ b, (Set.range (T.coreBoundarySphere b) ∩ connectedComponent x).Nonempty →
      b ∈ B) :
    K.coreInclusion '' connectedComponent x ∪ ⋃ b ∈ B, Set.range (K.cap b) =
      connectedComponent (K.coreInclusion x) := by
  let q : CappingSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hcore (y : T.core) :
      K.coreInclusion y ∈ connectedComponent (K.coreInclusion x) ↔
        y ∈ connectedComponent x := by
    constructor
    · intro hy
      apply ConnectedComponents.coe_eq_coe'.mp
      apply K.rfs_cap_component_bijection.injective
      exact ConnectedComponents.coe_eq_coe'.mpr hy
    · intro hy
      exact K.coreInclusion.continuous.mapsTo_connectedComponent x hy
  apply Subset.antisymm
  · rintro y (⟨z, hz, rfl⟩ | hy)
    · exact (hcore z).mpr hz
    · obtain ⟨b, hb, z, rfl⟩ := mem_iUnion₂.mp hy
      have hmem := cap_mem_connectedComponent_boundary K b z q
      have hbq : T.coreBoundarySphere b (K.attaching b q) ∈
          Set.range (T.coreBoundarySphere b) := mem_range_self _
      have hh := (hcore _).mpr (hB b hb hbq)
      exact (connectedComponent_eq hh) ▸ hmem
  · intro y hy
    have hall : y ∈ Set.range K.coreInclusion ∪ ⋃ b, Set.range (K.cap b) := by
      rw [K.exhaustive]
      exact mem_univ y
    rcases hall with ⟨z, rfl⟩ | hall
    · exact Or.inl ⟨z, (hcore z).mp hy, rfl⟩
    · obtain ⟨b, z, rfl⟩ := mem_iUnion.mp hall
      have hm := cap_mem_connectedComponent_boundary K b z q
      have he := ConnectedComponents.coe_eq_coe'.mpr hm
      have hz := ConnectedComponents.coe_eq_coe'.mpr hy
      have hc : K.coreInclusion (T.coreBoundarySphere b (K.attaching b q)) ∈
          connectedComponent (K.coreInclusion x) :=
        ConnectedComponents.coe_eq_coe'.mp (he.symm.trans hz)
      have hbq : T.coreBoundarySphere b (K.attaching b q) ∈
          Set.range (T.coreBoundarySphere b) := mem_range_self _
      exact Or.inr (mem_iUnion₂.mpr
        ⟨b, hex b ⟨T.coreBoundarySphere b (K.attaching b q), hbq, (hcore _).mp hc⟩,
          mem_range_self z⟩)

end Capping

end DifferentialGeometry.Topology.Attachment
