module

public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.ArcResidual
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.TraceRows
public import DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition.HandleEndOwner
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
  {Pr : PreparedGraphManifoldRows W E} {safe : SafeNeighbourhoods Pr.rows}

def AdaptedEdgeRimWithLocalCorners.defIndex (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (G : Pr.rows.slim.ResidualFace) : Fin A.circ.definingCount :=
  A.labelled.globalFaces.faceIndex.symm (Pr.globalFaces.actualFace.symm (.horizontal G))

theorem AdaptedEdgeRimWithLocalCorners.faceOfDefining_defIndex (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (G : Pr.rows.slim.ResidualFace) :
    A.labelled.globalFaces.faceOfDefining (A.defIndex G) = .horizontal G := by
  unfold GlobalFaceLinkWithCorners.faceOfDefining Decomposition.AdaptedEdgeRimWithLocalCorners.defIndex
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem AdaptedEdgeRimWithLocalCorners.mem_traceSet_defIndex_iff {A : AdaptedEdgeRimWithLocalCorners Pr safe}
    {G : Pr.rows.slim.ResidualFace} {c : A.circ.Base} :
    c ∈ A.circ.traceSet (A.defIndex G) ↔
      c ∈ A.circ.cornerBase ∧ A.circ.fibre c ⊆ Pr.rows.slim.residualSet G := by
  rw [A.labelled.globalFaces.mem_traceSet_iff, A.faceOfDefining_defIndex]
  rfl

theorem AdaptedEdgeRimWithLocalCorners.tube_eq (A : AdaptedEdgeRimWithLocalCorners Pr safe) (K : Set A.circ.Base) :
    Subtype.val '' (A.circ.proj ⁻¹' K) = Pr.rows.circle.tube (A.labelled.circleLink.ι '' K) := by
  set Lk := A.labelled.circleLink
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨hx, hpx⟩ := Lk.proj_eq z
    exact ⟨⟨z, hx⟩, ⟨_, hz, hpx.symm⟩, rfl⟩
  · rintro ⟨y, ⟨c, hc, hyc⟩, rfl⟩
    have hyd : (y : W.Carrier) ∈ (A.circ.domain : Set W.Carrier) := by
      rw [Lk.domain_eq]
      exact ⟨y, ⟨c, hyc⟩, rfl⟩
    obtain ⟨hx, hpx⟩ := Lk.proj_eq ⟨y, hyd⟩
    refine ⟨⟨y, hyd⟩, ?_, rfl⟩
    have h1 : Pr.rows.circle.proj ⟨y, hx⟩ = Pr.rows.circle.proj y := rfl
    have : A.circ.proj ⟨y, hyd⟩ = c :=
      Lk.ι_isOpenEmbedding.injective (hpx.symm.trans (h1.trans hyc.symm))
    rw [mem_preimage, this]
    exact hc

theorem AdaptedEdgeRimWithLocalCorners.residualSet_inter_region (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (G : Pr.rows.slim.ResidualFace) :
    Pr.rows.slim.residualSet G ∩ A.circ.region =
      Subtype.val '' (A.circ.proj ⁻¹' A.circ.traceSet (A.defIndex G)) := by
  set Lk := A.labelled.circleLink
  rw [Lk.region_eq, Pr.rows.residualSet_inter_region_eq_tube G, A.tube_eq]
  congr 1
  ext c'
  constructor
  · intro hc'
    have hcb : c' ∈ Pr.rows.circle.cbase := hc'.1
    have hreg : Pr.rows.circle.fibre c' ⊆ Pr.rows.circle.region :=
      Pr.rows.circle.fibre_subset_region hcb
    obtain ⟨x, hx⟩ := Pr.rows.circle.fibre_nonempty_GSAFE c'
    have hxr := hreg hx
    rw [← Lk.region_eq] at hxr
    obtain ⟨z, hz, hzx⟩ := hxr
    obtain ⟨hx', hpx'⟩ := Lk.proj_eq z
    obtain ⟨y, hy, hyx⟩ := hx
    have hzy : (⟨z, hx'⟩ : Pr.rows.circle.domain) = y := Subtype.ext (hzx.trans hyx.symm)
    have hc'eq : Lk.ι (A.circ.proj z) = c' := by
      rw [← hpx', hzy]
      exact hy
    refine ⟨A.circ.proj z, ?_, hc'eq⟩
    rw [AdaptedEdgeRimWithLocalCorners.mem_traceSet_defIndex_iff, A.labelled.globalFaces.mem_cornerBase_iff,
      ← Lk.fibre_eq, hc'eq]
    exact hc'
  · rintro ⟨c, hc, rfl⟩
    rw [AdaptedEdgeRimWithLocalCorners.mem_traceSet_defIndex_iff, A.labelled.globalFaces.mem_cornerBase_iff,
      ← Lk.fibre_eq] at hc
    exact hc

variable {V : VertexLayer W} {vlink : VertexModelLink Pr.rows V} {O : PortLayer W E V}
  {circ' : CircleRegion W} {S : SeamLayer W V circ'} {F : FaceLayer W E V S O}
  {N : Pr.rows.SharedFace → TopologicalSpace.Opens W.Carrier}

def SeamFacesLink.resLabel (sf : SeamFacesLink Pr.rows V vlink O S F N)
    (f : {f : Fin F.faceCount // F.faceKind f = .partitioned}) : Pr.rows.slim.ResidualFace :=
  (sf.exists_residual_of_partitioned f.2).choose

theorem SeamFacesLink.face_eq_resLabel (sf : SeamFacesLink Pr.rows V vlink O S F N)
    (f : {f : Fin F.faceCount // F.faceKind f = .partitioned}) :
    F.face f.1 = Pr.rows.slim.residualSet (sf.resLabel f) :=
  (sf.exists_residual_of_partitioned f.2).choose_spec

theorem AdaptedEdgeRimWithLocalCorners.mem_traceSet_face_iff {A : AdaptedEdgeRimWithLocalCorners Pr safe}
    (sf : SeamFacesLink Pr.rows V vlink O S F N)
    {f : {f : Fin F.faceCount // F.faceKind f = .partitioned}} {c : A.circ.Base} :
    c ∈ A.circ.traceSet (A.defIndex (sf.resLabel f)) ↔
      c ∈ A.circ.cornerBase ∧ A.circ.fibre c ⊆ F.face f.1 := by
  rw [AdaptedEdgeRimWithLocalCorners.mem_traceSet_defIndex_iff, sf.face_eq_resLabel]

theorem AdaptedEdgeRimWithLocalCorners.face_inter_region (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N)
    (f : {f : Fin F.faceCount // F.faceKind f = .partitioned}) :
    F.face f.1 ∩ A.circ.region =
      Subtype.val '' (A.circ.proj ⁻¹' A.circ.traceSet (A.defIndex (sf.resLabel f))) := by
  rw [sf.face_eq_resLabel]
  exact A.residualSet_inter_region _

theorem AdaptedEdgeRimWithLocalCorners.traceSet_disjoint (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N)
    {f f' : {f : Fin F.faceCount // F.faceKind f = .partitioned}} (h : f ≠ f') :
    Disjoint (A.circ.traceSet (A.defIndex (sf.resLabel f)))
      (A.circ.traceSet (A.defIndex (sf.resLabel f'))) := by
  refine Set.disjoint_left.2 fun c hc hc' => h ?_
  rw [AdaptedEdgeRimWithLocalCorners.mem_traceSet_face_iff sf] at hc hc'
  obtain ⟨x, hx⟩ := A.circ.fibre_nonempty c
  exact Subtype.ext (F.eq_of_partitioned_meet f.2 ⟨x, hc.2 hx, hc'.2 hx⟩)

def AdaptedEdgeRimWithLocalCorners.cornerPt (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) : A.circ.Base :=
  A.circ.cornerChart (A.rims.handleCorner h b) (0, 0)

theorem rimBox_two_zero : ((0 : ℝ), (0 : ℝ)) ∈ rimBox 2 := by
  simp [rimBox]

theorem AdaptedEdgeRimWithLocalCorners.defining_first_cornerPt (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    A.circ.defining (A.circ.cornerFirst (A.rims.handleCorner h b)) (A.cornerPt h b) = 0 := by
  unfold Decomposition.AdaptedEdgeRimWithLocalCorners.cornerPt
  rw [A.circ.chart_first _ _ rimBox_two_zero]
  simp

theorem AdaptedEdgeRimWithLocalCorners.defining_second_cornerPt (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    A.circ.defining (A.circ.cornerSecond (A.rims.handleCorner h b)) (A.cornerPt h b) = 0 := by
  unfold Decomposition.AdaptedEdgeRimWithLocalCorners.cornerPt
  rw [A.circ.chart_second _ _ rimBox_two_zero]
  simp

theorem AdaptedEdgeRimWithLocalCorners.cornerPt_mem_cornerBase (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) : A.cornerPt h b ∈ A.circ.cornerBase := by
  rw [A.circ.cornerBase_eq]
  intro l
  by_cases h1 : l = A.circ.cornerFirst (A.rims.handleCorner h b)
  · rw [h1, A.defining_first_cornerPt]
  by_cases h2 : l = A.circ.cornerSecond (A.rims.handleCorner h b)
  · rw [h2, A.defining_second_cornerPt]
  exact (A.circ.chart_other _ l _ h1 h2 rimBox_two_zero).le

theorem AdaptedEdgeRimWithLocalCorners.cornerPt_injective (A : AdaptedEdgeRimWithLocalCorners Pr safe) :
    Injective fun hb : Fin A.edges.handleCount × Bool => A.cornerPt hb.1 hb.2 := by
  intro hb hb' heq
  apply A.rims.handleCorner_bijective.injective
  by_contra hne
  have hd := A.circ.cornerChart_disjoint hne
  have hs : ((0 : ℝ), (0 : ℝ)) ∈ (A.circ.cornerChart (A.rims.handleCorner hb.1 hb.2)).source := by
    rw [A.circ.cornerChart_source]
    exact rimBox_two_zero
  have hs' : ((0 : ℝ), (0 : ℝ)) ∈ (A.circ.cornerChart (A.rims.handleCorner hb'.1 hb'.2)).source := by
    rw [A.circ.cornerChart_source]
    exact rimBox_two_zero
  refine Set.disjoint_left.1 hd ((A.circ.cornerChart _).map_source hs) ?_
  change A.cornerPt hb.1 hb.2 ∈ _
  rw [show A.cornerPt hb.1 hb.2 = A.cornerPt hb'.1 hb'.2 from heq]
  exact (A.circ.cornerChart _).map_source hs'

theorem AdaptedEdgeRimWithLocalCorners.fibre_cornerPt_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (h : Fin A.edges.handleCount) (b : Bool) :
    A.circ.fibre (A.cornerPt h b) ⊆ F.face (HE.handleFace h b) := by
  have hmem : A.cornerPt h b ∈ A.circ.traceSet
      (A.circ.cornerSecond (A.rims.handleCorner h b)) :=
    ⟨A.cornerPt_mem_cornerBase h b, A.defining_second_cornerPt h b⟩
  rw [A.labelled.globalFaces.mem_traceSet_iff, A.labelled.second_label] at hmem
  rw [A.face_handleFace_eq_residualSet vlink sf HE h b]
  exact hmem.2

def HandleEndLayer.pface {H : EdgeLayer W} (HE : HandleEndLayer W V H F)
    (h : Fin H.handleCount) (b : Bool) : {f : Fin F.faceCount // F.faceKind f = .partitioned} :=
  ⟨HE.handleFace h b, HE.handleFace_kind h b⟩

theorem AdaptedEdgeRimWithLocalCorners.cornerPt_mem_traceSet (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (h : Fin A.edges.handleCount) (b : Bool) :
    A.cornerPt h b ∈
      A.circ.traceSet (A.defIndex (sf.resLabel (HE.pface h b))) := by
  rw [AdaptedEdgeRimWithLocalCorners.mem_traceSet_face_iff sf]
  exact ⟨A.cornerPt_mem_cornerBase h b, A.fibre_cornerPt_subset sf HE h b⟩

theorem AdaptedEdgeRimWithLocalCorners.traceBd_cornerPt (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (G : Pr.rows.slim.ResidualFace) (h : Fin A.edges.handleCount) (b : Bool) :
    A.circ.traceBd (A.defIndex G) (A.cornerPt h b) := by
  refine ⟨A.circ.cornerFirst (A.rims.handleCorner h b), fun heq => ?_,
    A.defining_first_cornerPt h b⟩
  have h1 := A.labelled.first_label h b
  rw [heq, A.faceOfDefining_defIndex] at h1
  cases h1

theorem AdaptedEdgeRimWithLocalCorners.exists_handle_of_traceBd (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (f : {f : Fin F.faceCount // F.faceKind f = .partitioned}) {c : A.circ.Base}
    (hc : c ∈ A.circ.traceSet (A.defIndex (sf.resLabel f)))
    (hbd : A.circ.traceBd (A.defIndex (sf.resLabel f)) c) :
    ∃ hb : Fin A.edges.handleCount × Bool,
      c = A.cornerPt hb.1 hb.2 ∧ HE.handleFace hb.1 hb.2 = f.1 := by
  obtain ⟨l, hl, hlc⟩ := hbd
  obtain ⟨k, hk⟩ := A.circ.corner_center c _ l hl.symm hc.2 hlc
  obtain ⟨hb, hhb⟩ := A.rims.handleCorner_bijective.surjective k
  have hck : c = A.cornerPt hb.1 hb.2 := by
    rw [hk, ← hhb]
    rfl
  refine ⟨hb, hck, ?_⟩
  rw [AdaptedEdgeRimWithLocalCorners.mem_traceSet_face_iff sf] at hc
  obtain ⟨x, hx⟩ := A.circ.fibre_nonempty c
  have hx' := hx
  rw [hck] at hx'
  exact (F.eq_of_partitioned_meet f.2
    ⟨x, hc.2 hx, A.fibre_cornerPt_subset sf HE hb.1 hb.2 hx'⟩).symm

theorem AdaptedEdgeRimWithLocalCorners.rimBase_eq (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    Pr.rows.junctions.rimBase (A.labelled.edgeLink.endOfHandle h b).1 =
      A.labelled.circleLink.ι (A.cornerPt h b) := by
  rw [A.labelled.handleEnd_eq_endOfCorner, Decomposition.AdaptedEdgeRimWithLocalCorners.cornerPt, A.labelled.corner_center]

theorem AdaptedEdgeRimWithLocalCorners.edgeRim_eq_fibre (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    Pr.rows.edge.rim (A.labelled.edgeLink.endOfHandle h b).1 =
      A.circ.fibre (A.cornerPt h b) := by
  rw [Pr.rows.junctions.rim_fibre _ (Pr.rows.edge.mem_cbase_of_edgeEnd _), A.rimBase_eq,
    A.labelled.circleLink.fibre_eq]

theorem AdaptedEdgeRimWithLocalCorners.rim_eq_fibre (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    (fun x : ClosedCell 2 => (A.edges.handle h).map (x, iccEnd b)) '' diskRim =
      A.circ.fibre (A.cornerPt h b) := by
  rw [A.labelled.edgeLink.handle_rim h (iccEnd b), ← A.edgeRim_eq_fibre,
    EdgeComponentsLink.endOfHandle, Pr.rows.edgeModels.endpointEquiv_apply]

theorem AdaptedEdgeRimWithLocalCorners.endDisk_inter_region (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (h : Fin A.edges.handleCount) (b : Bool) :
    (A.edges.handle h).endDisk b ∩ A.circ.region = A.circ.fibre (A.cornerPt h b) := by
  set e := A.labelled.edgeLink.endOfHandle h b
  have he : e.1 ∈ Pr.rows.edge.cbase := Pr.rows.edge.mem_cbase_of_edgeEnd e
  rw [A.labelled.edgeLink.endDisk_eq, A.labelled.circleLink.region_eq, ← A.edgeRim_eq_fibre]
  apply Subset.antisymm
  · rintro x ⟨hxd, hxr⟩
    have hxv : x ∈ Pr.rows.edge.edgePiece ∩ Pr.rows.circle.region :=
      ⟨Pr.rows.edge.disk_subset_edgePiece he hxd, hxr⟩
    rw [Pr.rows.junctions.edge_region] at hxv
    obtain ⟨y, ⟨-, hyl⟩, rfl⟩ := hxv
    obtain ⟨y', ⟨hy'e, -⟩, hy'⟩ := hxd
    have hyy : y' = y := Subtype.ext hy'
    subst hyy
    exact ⟨y', ⟨hy'e, hyl⟩, rfl⟩
  · intro x hx
    exact ⟨Pr.rows.edge.rim_subset_disk _ hx, Pr.rows.rim_subset_region he hx⟩

theorem AdaptedEdgeRimWithLocalCorners.face_diff_region_subset (A : AdaptedEdgeRimWithLocalCorners Pr safe)
    (sf : SeamFacesLink Pr.rows V vlink O S F N) (HE : HandleEndLayer W V A.edges F)
    (f : {f : Fin F.faceCount // F.faceKind f = .partitioned}) :
    F.face f.1 \ A.circ.region ⊆
      ⋃ (h : Fin A.edges.handleCount) (b : Bool) (_ : HE.handleFace h b = f.1),
        (A.edges.handle h).endDisk b := by
  rintro x ⟨hxf, hxr⟩
  have hxG := hxf
  rw [sf.face_eq_resLabel] at hxG
  set G := sf.resLabel f
  rw [A.labelled.circleLink.region_eq] at hxr
  have hxB : x ∈ Pr.rows.slim.residualBoundary := mem_iUnion.2 ⟨G, hxG⟩
  have hxrel : x ∈ Topology.relInterior Pr.rows.slim.residualBoundary Pr.rows.edge.horizontalDisks := by
    by_contra hn
    have : x ∈ Pr.rows.circle.region ∩ Pr.rows.slim.residualBoundary := by
      rw [Pr.rows.junctions.region_boundary]
      exact ⟨hxB, hn⟩
    exact hxr this.1
  obtain ⟨y, hy, rfl⟩ := hxrel
  have hyH : (y : W.Carrier) ∈ Pr.rows.edge.horizontalDisks :=
    (interior_subset hy : y ∈ Subtype.val ⁻¹' Pr.rows.edge.horizontalDisks)
  obtain ⟨e₀, he₀⟩ := mem_iUnion.1 hyH
  have hyP : (y : W.Carrier) ∈ Pr.rows.edge.edgePiece ∩ Pr.rows.slim.residualSet G :=
    ⟨Pr.rows.edge.disk_subset_edgePiece (Pr.rows.edge.mem_cbase_of_edgeEnd e₀) he₀, hxG⟩
  rw [Pr.rows.junctions.edge_faces G] at hyP
  obtain ⟨e', hye'⟩ := mem_iUnion.1 hyP
  obtain ⟨he'G, hye'⟩ := mem_iUnion.1 hye'
  set L := A.labelled.edgeLink
  let ib := Pr.rows.edgeModels.endpointEquiv.symm e'
  let h : Fin A.edges.handleCount := L.handleEquiv.symm ib.1
  have hend : L.endOfHandle h ib.2 = e' := by
    change Pr.rows.edgeModels.endpointEquiv (L.handleEquiv (L.handleEquiv.symm ib.1), ib.2) = e'
    rw [Equiv.apply_symm_apply]
    exact Pr.rows.edgeModels.endpointEquiv.apply_symm_apply e'
  have hface : HE.handleFace h ib.2 = f.1 := by
    have h1 := A.face_handleFace_eq_residualSet vlink sf HE h ib.2
    rw [hend, he'G] at h1
    obtain ⟨z, hz⟩ := sf.face_nonempty f.1
    refine (F.eq_of_partitioned_meet f.2 ⟨z, hz, ?_⟩).symm
    rw [h1, ← sf.face_eq_resLabel]
    exact hz
  refine mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨ib.2, mem_iUnion.2 ⟨hface, ?_⟩⟩⟩
  rw [L.endDisk_eq, hend]
  exact hye'

end DifferentialGeometry.Topology.ThreeManifold.GraphManifold.Decomposition
