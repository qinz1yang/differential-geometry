module

public import DifferentialGeometry.Analysis.Calculus.RealInequalities
public import DifferentialGeometry.Topology.ThreeManifold.CutCapTopology
public import DifferentialGeometry.Topology.ThreeManifold.CutCapIncidence
public import DifferentialGeometry.Topology.ThreeManifold.CapCore
public import DifferentialGeometry.Topology.ThreeManifold.CapCoverClassification
public import DifferentialGeometry.Topology.ThreeManifold.SmoothUncapping
public import DifferentialGeometry.Topology.Manifold.ClosedBall.Extension
public import Mathlib.Data.Nat.Find
public import DifferentialGeometry.Topology.Connected.CoverBySides
public import DifferentialGeometry.Topology.ThreeManifold.SphereFilling
public import DifferentialGeometry.Topology.Attachment.CappingComponents

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

local instance : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
local instance : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

namespace SphericalTubeSystem

variable {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M)

@[reducible] def toTopological :
    DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem M.Carrier where
  Index := T.Index
  finiteIndex := T.finiteIndex
  tube := T.tube
  embedding := fun a => (T.smooth a).isEmbedding
  disjoint := T.disjoint

theorem toTopological_core : T.toTopological.core = T.core := rfl

theorem toTopological_boundarySphere (b : T.Boundary) :
    T.toTopological.boundarySphere b = T.boundarySphere b := rfl

theorem toTopological_coreBoundarySphere (b : T.Boundary) :
    T.toTopological.coreBoundarySphere b = T.coreBoundarySphere b := rfl

@[reducible] private def toTopologicalTube :
    DifferentialGeometry.Topology.Attachment.TubeSystem M.Carrier where
  Index := T.Index
  finiteIndex := T.finiteIndex
  core := T.core
  coreBoundarySphere := fun b => T.coreBoundarySphere b

end SphericalTubeSystem

namespace SphericalCapping

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}

def ballHomeomorph :
    Manifold.ThreeBall ≃ₜ ClosedCell 3 :=
  (Handle.closedCellBallHomeo 3).symm

theorem ballHomeomorph_sphereToThreeBall
    (y : DifferentialGeometry.RicciFlow.Surgery.Topology.Sphere 2) :
    ballHomeomorph (Manifold.sphereToThreeBall y) =
      sphereToClosedCell y :=
  Subtype.ext rfl

variable (K : SphericalCapping M N T)

def capMap (b : T.Boundary) :
    C(Manifold.ThreeBall, N.Carrier) :=
  (K.cap b).comp ⟨ballHomeomorph, ballHomeomorph.continuous_toFun⟩

private theorem capMap_coe (b : T.Boundary) :
    ⇑(K.capMap b) = ⇑(K.cap b) ∘ ⇑ballHomeomorph := rfl

theorem range_capMap (b : T.Boundary) :
    Set.range ⇑(K.capMap b) = Set.range ⇑(K.cap b) := by
  rw [capMap_coe, Set.range_comp, ballHomeomorph.surjective.range_eq, Set.image_univ]

theorem iUnion_range_capMap :
    (⋃ b, Set.range ⇑(K.capMap b)) = ⋃ b, Set.range ⇑(K.cap b) :=
  iUnion_congr fun b => range_capMap K b

noncomputable def toTopological :
    DifferentialGeometry.RicciFlow.Surgery.Topology.Capping T.toTopological N.Carrier := by
  letI := K.coreCharts
  letI := K.coreSmooth
  exact
  { coreInclusion := K.coreInclusion
    coreEmbedding := K.core_embedding.isEmbedding
    cap := K.capMap
    capEmbedding := fun b =>
      (K.cap_embedding b).isEmbedding.comp ballHomeomorph.isEmbedding
    attaching := fun b => (K.attaching b).toHomeomorph
    boundary_eq := fun b y =>
      (congrArg (fun p => K.cap b p) (ballHomeomorph_sphereToThreeBall y)).trans
        (K.boundary_eq b y)
    exhaustive :=
      (congrArg (fun s => Set.range ⇑K.coreInclusion ∪ s)
        (iUnion_range_capMap K)).trans K.exhaustive
    core_cap_intersection := fun b =>
      (congrArg (fun s => Set.range ⇑K.coreInclusion ∩ s)
        (range_capMap K b)).trans (K.core_cap_intersection b)
    cap_disjoint := fun b b' hne =>
      (K.cap_disjoint hne).mono (range_capMap K b).subset
        (range_capMap K b').subset }

private noncomputable def toTopologicalCapping :
    DifferentialGeometry.Topology.Attachment.Capping T.toTopologicalTube N.Carrier := by
  letI := K.coreCharts
  letI := K.coreSmooth
  exact
  { coreInclusion := K.coreInclusion
    coreEmbedding := K.core_embedding.isEmbedding
    cap := K.cap
    capEmbedding := fun b => (K.cap_embedding b).isEmbedding
    attaching := fun b => (K.attaching b).toHomeomorph
    boundary_eq := K.boundary_eq
    exhaustive := K.exhaustive
    core_cap_intersection := K.core_cap_intersection
    cap_disjoint := K.cap_disjoint }

theorem toTopological_coreInclusion (x : T.core) :
    K.toTopological.coreInclusion x = K.coreInclusion x := rfl

theorem range_toTopological_cap (b : T.Boundary) :
    Set.range ⇑(K.toTopological.cap b) = Set.range ⇑(K.cap b) :=
  range_capMap K b

theorem iUnion_range_toTopological_cap :
    (⋃ b, Set.range ⇑(K.toTopological.cap b)) = ⋃ b, Set.range ⇑(K.cap b) :=
  iUnion_range_capMap K

def componentMap : ConnectedComponents T.core → ConnectedComponents N.Carrier :=
  K.coreInclusion.continuous.connectedComponentsMap

theorem componentMap_mk (x : T.core) :
    K.componentMap (ConnectedComponents.mk x) =
      ConnectedComponents.mk (K.coreInclusion x) := rfl

theorem rfs_cap_component_bijection
    [T2Space N.Carrier] : Function.Bijective K.componentMap := by
  let _ : CompactSpace T.core := isCompact_iff_compactSpace.mp K.core_compact
  let _ : LocallyConnectedSpace T.core :=
    K.coreCharts.locallyConnectedSpace (EuclideanHalfSpace 3) T.core
  exact DifferentialGeometry.Topology.Attachment.Capping.componentMap_bijective
    K.toTopologicalCapping

noncomputable def componentEquiv
    [T2Space N.Carrier] :
    ConnectedComponents T.core ≃ ConnectedComponents N.Carrier :=
  Equiv.ofBijective K.componentMap (K.rfs_cap_component_bijection)

theorem componentEquiv_apply
    [T2Space N.Carrier] (x : T.core) :
    K.componentEquiv (ConnectedComponents.mk x) =
      ConnectedComponents.mk (K.coreInclusion x) := rfl

theorem component_meets_core
    [T2Space N.Carrier] (c : ConnectedComponents N.Carrier) :
    ∃ x : T.core, ConnectedComponents.mk (K.coreInclusion x) = c := by
  obtain ⟨d, hd⟩ := (K.rfs_cap_component_bijection).surjective c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
  exact ⟨x, hd⟩

end SphericalCapping

namespace SphericalCutCapTransition

variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

noncomputable def toTopological :
    DifferentialGeometry.RicciFlow.Surgery.Topology.CutCapTopology
      M.Carrier Q.Carrier E.discarded.Carrier E.capped.Carrier where
  tubes := E.tubes.toTopological
  capping := E.capping.toTopological
  presentation := E.presentation.toHomeomorph
  nontrivial := E.nontrivial

theorem toTopological_tubes :
    E.toTopological.tubes = E.tubes.toTopological := rfl

theorem toTopological_presentation (x : E.capped.Carrier) :
    E.toTopological.presentation x = E.presentation x := rfl

def coreCutComponents (C : ConnectedComponents M.Carrier) :
    Set (ConnectedComponents E.tubes.core) :=
  {d | continuous_subtype_val.connectedComponentsMap d = C}

theorem mem_coreCutComponents_iff (C : ConnectedComponents M.Carrier)
    (d : ConnectedComponents E.tubes.core) :
    d ∈ E.coreCutComponents C ↔ continuous_subtype_val.connectedComponentsMap d = C :=
  Iff.rfl

theorem coreBoundarySphere_mem_coreCutComponents (C : ConnectedComponents M.Carrier)
    (a : E.cutIndices C) (side : Bool)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ConnectedComponents.mk (E.tubes.coreBoundarySphere (a.1, side) z) ∈
      E.coreCutComponents C := by
  rw [mem_coreCutComponents_iff, Continuous.connectedComponentsMap_mk]
  exact E.mk_coreBoundarySphere_eq C a side z

theorem coreCutComponents_nonempty (C : ConnectedComponents M.Carrier) :
    (E.coreCutComponents C).Nonempty := by
  obtain ⟨x, hx⟩ := E.exists_core_mem_componentSet C
  exact ⟨ConnectedComponents.mk x, by
    rw [mem_coreCutComponents_iff, Continuous.connectedComponentsMap_mk]
    exact hx⟩

theorem componentMap_mem_cappedCutComponents (C : ConnectedComponents M.Carrier)
    {d : ConnectedComponents E.tubes.core} (hd : d ∈ E.coreCutComponents C) :
    E.capping.componentMap d ∈ E.cappedCutComponents C := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe d
  have hxC : ConnectedComponents.mk x.1 = C := by
    have h := hd
    rw [mem_coreCutComponents_iff, ← hx, Continuous.connectedComponentsMap_mk] at h
    exact h
  refine ⟨x, hxC, ?_⟩
  rw [← hx, SphericalCapping.componentMap_mk]

noncomputable def coreToCapped (C : ConnectedComponents M.Carrier)
    (d : E.coreCutComponents C) : E.cappedCutComponents C :=
  ⟨E.capping.componentMap d.1, E.componentMap_mem_cappedCutComponents C d.2⟩

theorem coreToCapped_injective (C : ConnectedComponents M.Carrier) :
    Function.Injective (E.coreToCapped C) := by
  intro d d' h
  refine Subtype.ext ((E.capping.rfs_cap_component_bijection).injective ?_)
  exact congrArg Subtype.val h

theorem coreToCapped_surjective (C : ConnectedComponents M.Carrier) :
    Function.Surjective (E.coreToCapped C) := by
  intro D
  obtain ⟨x, hxC, hxD⟩ := D.2
  refine ⟨⟨ConnectedComponents.mk x, ?_⟩, ?_⟩
  · rw [mem_coreCutComponents_iff, Continuous.connectedComponentsMap_mk]
    exact hxC
  · refine Subtype.ext ?_
    simp only [coreToCapped]
    rw [SphericalCapping.componentMap_mk]
    exact hxD

theorem coreToCapped_bijective (C : ConnectedComponents M.Carrier) :
    Function.Bijective (E.coreToCapped C) :=
  ⟨E.coreToCapped_injective C, E.coreToCapped_surjective C⟩

theorem cappedCutComponents_nonempty (C : ConnectedComponents M.Carrier) :
    (E.cappedCutComponents C).Nonempty := by
  obtain ⟨d, hd⟩ := E.coreCutComponents_nonempty C
  exact ⟨E.coreToCapped C ⟨d, hd⟩, (E.coreToCapped C ⟨d, hd⟩).2⟩

theorem natCard_coreCutComponents_eq_cappedCutComponents (C : ConnectedComponents M.Carrier) :
    Nat.card (E.coreCutComponents C) = Nat.card (E.cappedCutComponents C) :=
  Nat.card_eq_of_bijective _ (E.coreToCapped_bijective C)

theorem ncard_associatedFactors_le_natCard_cappedCutComponents
    (C : ConnectedComponents M.Carrier) :
    (E.associatedFactors C).ncard ≤ Nat.card (E.cappedCutComponents C) := by
  let _ : Finite (E.cappedCutComponents C) := by
    let _ : Finite (ConnectedComponents E.capped.Carrier) :=
      DifferentialGeometry.Topology.ClosedOrientedManifold.finite_components E.capped
    infer_instance
  rw [E.associatedFactors_eq_range_cappedFactor, ← Set.image_univ]
  have h := Set.ncard_image_le (s := (Set.univ : Set (E.cappedCutComponents C)))
    (f := E.cappedFactor C) (Set.toFinite _)
  rwa [Set.ncard_univ] at h

end SphericalCutCapTransition

end DifferentialGeometry.Topology

section

namespace DifferentialGeometry.Topology.SphericalCapping

universe u

variable {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
  (C : SphericalCapping M N T)

private theorem cap_mem_connectedComponent_boundary (b : T.Boundary)
    (z : ClosedCell 3) (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    C.cap b z ∈ connectedComponent
      (C.coreInclusion (T.coreBoundarySphere b (C.attaching b q))) := by
  let _ : PreconnectedSpace (ClosedCell 3) := by
    have hconv : Convex ℝ ({x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1} : Set _) := by
      simpa only [Metric.closedBall, dist_zero_right] using
        (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 : ℝ))
    exact Subtype.preconnectedSpace hconv.isPreconnected
  have hconn : IsPreconnected (range (C.cap b)) := by
    apply isPreconnected_range
    exact (C.cap b).continuous
  have hbase : C.coreInclusion (T.coreBoundarySphere b (C.attaching b q)) ∈
      range (C.cap b) := ⟨sphereToClosedCell q, C.boundary_eq b q⟩
  exact hconn.subset_connectedComponent hbase (mem_range_self z)

theorem image_coreComponent_union_caps_eq_connectedComponent
    (x : T.core) (B : Set T.Boundary)
    (hboundary : ∀ b ∈ B, ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      T.coreBoundarySphere b z ∈ connectedComponent x)
    (hexact : ∀ b : T.Boundary,
      (∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, T.coreBoundarySphere b z ∈ connectedComponent x) → b ∈ B) :
    C.coreInclusion '' connectedComponent x ∪ ⋃ b ∈ B, range (C.cap b) =
      connectedComponent (C.coreInclusion x) := by
  let _ : CompactSpace T.core := isCompact_iff_compactSpace.mp C.core_compact
  let _ : LocallyConnectedSpace T.core :=
    C.coreCharts.locallyConnectedSpace (EuclideanHalfSpace 3) T.core
  have h := DifferentialGeometry.Topology.Attachment.Capping.image_connectedComponent_union_eq_connectedComponent
    (T := T.toTopologicalTube) (N := N.Carrier) C.toTopologicalCapping x B
    (by
      rintro b hb z ⟨q, rfl⟩
      exact hboundary b hb q)
    (by
      rintro b ⟨z, hzrange, hzcomp⟩
      obtain ⟨q, rfl⟩ := hzrange
      exact hexact b ⟨q, hzcomp⟩)
  simpa only [SphericalTubeSystem.toTopologicalTube, SphericalCapping.toTopologicalCapping] using h

theorem image_coreComponent_union_cap_eq_connectedComponent
    (x : T.core) (b : T.Boundary)
    (hboundary : ∀ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      T.coreBoundarySphere b z ∈ connectedComponent x)
    (hunique : ∀ b' : T.Boundary,
      (∃ z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        T.coreBoundarySphere b' z ∈ connectedComponent x) → b' = b) :
    C.coreInclusion '' connectedComponent x ∪ range (C.cap b) =
      connectedComponent (C.coreInclusion x) := by
  simpa only [Set.biUnion_singleton] using
    C.image_coreComponent_union_caps_eq_connectedComponent x {b}
      (fun b' hb' z => Set.mem_singleton_iff.mp hb' ▸ hboundary z)
      (fun b' hb' => Set.mem_singleton_iff.mpr (hunique b' hb'))

open DifferentialGeometry.RicciFlow.Surgery.Topology
open _root_.Metric

local instance : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
local instance : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

theorem exists_cap_partialDiffeomorph (b : T.Boundary) :
    ∃ G : PartialDiffeomorph (𝓡 3) (𝓡 3) ThreeSpace N.Carrier ∞,
      closedBall (0 : ThreeSpace) 1 ⊆ G.source ∧
      (∀ z : ClosedCell 3, G z.val = C.cap b z) ∧
      G '' closedBall (0 : ThreeSpace) 1 = range (C.cap b) ∧
      G '' sphere (0 : ThreeSpace) 1 = range (C.coreInclusion.comp (T.coreBoundarySphere b)) := by
  obtain ⟨G, hG, hGeq⟩ := Manifold.exists_partialDiffeomorph_extension_closedCell
    (C.cap b) (C.cap_embedding b)
  refine ⟨G, hG, hGeq, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, mem_closedBall_zero_iff.mp hz⟩, (hGeq _).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z.val, mem_closedBall_zero_iff.mpr z.property, hGeq z⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      let q : Sphere 2 := ⟨z, hz⟩
      exact ⟨C.attaching b q, (C.boundary_eq b q).symm.trans (hGeq (sphereToClosedCell q)).symm⟩
    · rintro ⟨q, rfl⟩
      exact ⟨((C.attaching b).symm q).val, ((C.attaching b).symm q).property,
        (hGeq (sphereToClosedCell ((C.attaching b).symm q))).trans
          ((C.boundary_eq b _).trans (by simp))⟩

private theorem nonempty_capCore_image_coreInclusion
    {K : Set M.Carrier} (cap : Geometry.Neck.CapCore K) (hK : K ⊆ T.core) :
    Nonempty (Geometry.Neck.CapCore (C.coreInclusion '' (Subtype.val ⁻¹' K : Set T.core))) := by
  obtain ⟨x,hx⟩ := cap.nonempty_carrier
  obtain ⟨F,hFs,_,hF,_⟩ := C.exists_core_neighborhood_partialDiffeomorph ⟨x,hK hx⟩
  have heq : F '' K = C.coreInclusion '' (Subtype.val ⁻¹' K : Set T.core) := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hK hz⟩,hz,(hF ⟨z,hK hz⟩).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.val,hz,hF z⟩
  rw [← heq]
  exact cap.image_of_partialDiffeomorph F (hK.trans hFs)

private theorem isPoincareStandard_component_of_capCore_union_cap
    {K : Set N.Carrier} (cap : Geometry.Neck.CapCore K) (b : T.Boundary)
    (c : ConnectedComponents N.Carrier)
    (hcover : K ∪ range (C.cap b) = N.componentSet c) :
    isPoincareStandard (N.component c).Carrier := by
  let U := N.componentOpen c
  have hKU : K ⊆ U := by
    intro x hx
    change x ∈ N.componentSet c
    rw [← hcover]
    exact Or.inl hx
  have hfU (x : ClosedCell 3) : C.cap b x ∈ U := by
    change C.cap b x ∈ N.componentSet c
    rw [← hcover]
    exact Or.inr (mem_range_self x)
  obtain ⟨capU⟩ := cap.nonempty_preimage_open U hKU
  let f : ClosedCell 3 → U := fun x => ⟨C.cap b x, hfU x⟩
  have hf : IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ f := by
    apply DifferentialGeometry.Topology.isSmoothEmbedding_of_lift_through_localDiffeomorph
      (I := 𝓡∂ 3) (J := 𝓡 3) (N := U) (g := f)
      (DifferentialGeometry.isLocalDiffeomorph_subtype_val U) (C.cap_embedding b)
      ((C.cap b).continuous.subtype_mk hfU)
    intro x
    rfl
  obtain ⟨B, hB, hBf⟩ := Manifold.exists_partialDiffeomorph_extension_closedCell f hf
  have hBimage : B '' Metric.closedBall (0 : ThreeSpace) 1 = range f := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_closedBall_zero_iff.mp hx⟩, (hBf _).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, mem_closedBall_zero_iff.mpr x.property, hBf x⟩
  have hcov : B '' Metric.closedBall (0 : ThreeSpace) 1 ∪
      (Subtype.val ⁻¹' K : Set U) = univ := by
    rw [hBimage]
    apply eq_univ_of_forall
    intro y
    have hy : y.val ∈ K ∪ range (C.cap b) := by
      rw [hcover]
      exact y.property
    rcases hy with hy | ⟨x, hx⟩
    · exact Or.inr hy
    · exact Or.inl ⟨x, Subtype.ext hx⟩
  obtain ⟨W⟩ := nonempty_positiveComponent_of_ball_cap_cover B hB capU hcov
  exact isPoincareStandard_of_positiveComponent W

theorem isPoincareStandard_component_of_capCore_and_cap_cover
    {K : Set M.Carrier} (cap : Geometry.Neck.CapCore K) (hK : K ⊆ T.core)
    (b : T.Boundary) (c : ConnectedComponents N.Carrier)
    (hcover : (C.coreInclusion '' (Subtype.val ⁻¹' K : Set T.core)) ∪
      range (C.cap b) = N.componentSet c) :
    isPoincareStandard (N.component c).Carrier := by
  obtain ⟨capA⟩ := C.nonempty_capCore_image_coreInclusion cap hK
  exact C.isPoincareStandard_component_of_capCore_union_cap capA b c hcover

end DifferentialGeometry.Topology.SphericalCapping

end

section

namespace DifferentialGeometry.Topology.SphericalCutCapTransition

universe u
variable {M Q : ClosedOrientedManifold.{u} 3} (E : SphericalCutCapTransition M Q)

theorem exists_core_presentation_eq_inr_component
    (D : ConnectedComponents E.discarded.Carrier) :
    ∃ (x : E.tubes.core) (d : E.discarded.Carrier),
      ConnectedComponents.mk d = D ∧
        E.presentation (E.capping.coreInclusion x) = Sum.inr d := by
  obtain ⟨d₀,hd₀⟩ := ConnectedComponents.surjective_coe D
  let _ : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  let _ : LocallyConnectedSpace E.tubes.core :=
    E.capping.coreCharts.locallyConnectedSpace (EuclideanHalfSpace 3) E.tubes.core
  obtain ⟨x,hx⟩ := E.capping.component_meets_core
    (ConnectedComponents.mk (E.presentation.symm (Sum.inr d₀)))
  have hc : ConnectedComponents.mk (E.presentation (E.capping.coreInclusion x)) =
      ConnectedComponents.mk (Sum.inr d₀ : Q.Carrier ⊕ E.discarded.Carrier) := by
    have hh := congrArg E.presentation.continuous.connectedComponentsMap hx
    simpa only [Continuous.connectedComponentsMap_mk,E.presentation.apply_symm_apply] using hh
  have hmem : E.presentation (E.capping.coreInclusion x) ∈
      connectedComponent (Sum.inr d₀ : Q.Carrier ⊕ E.discarded.Carrier) :=
    ConnectedComponents.coe_eq_coe'.mp hc
  have hsub : connectedComponent (Sum.inr d₀ : Q.Carrier ⊕ E.discarded.Carrier) ⊆
      range (@Sum.inr Q.Carrier E.discarded.Carrier) :=
    isPreconnected_connectedComponent.subset_isClopen isClopen_range_inr
      ⟨Sum.inr d₀,mem_connectedComponent,⟨d₀,rfl⟩⟩
  obtain ⟨d,hd⟩ := hsub hmem
  let r : Q.Carrier ⊕ E.discarded.Carrier → E.discarded.Carrier := Sum.elim (fun _ => d₀) id
  have hr : Continuous r := continuous_const.sumElim continuous_id
  have hdd : ConnectedComponents.mk d = ConnectedComponents.mk d₀ := by
    have hh := congrArg hr.connectedComponentsMap hc
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,← hd] at hh
    exact hh
  exact ⟨x,d,hdd.trans hd₀,hd.symm⟩

end DifferentialGeometry.Topology.SphericalCutCapTransition

end

namespace DifferentialGeometry.Topology.ThreeManifold

namespace TubeSystem

open Set _root_.Metric
open DifferentialGeometry.RicciFlow.Surgery.Topology
open DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem
open DifferentialGeometry.RicciFlow.Perelman.CanonicalNeighborhood

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [T2Space M] (T : DifferentialGeometry.RicciFlow.Surgery.Topology.TubeSystem M)

omit [ChartedSpace ThreeSpace M] [T2Space M] in
theorem isPreconnected_closedBand_private (a : T.Index) :
    IsPreconnected (T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1}) := by
  let : PreconnectedSpace (Sphere 2) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) 1)
  let : PreconnectedSpace (Icc (-1 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let j : Sphere 2 × Icc (-1 : ℝ) 1 → TubeDomain :=
    fun q => (q.1,⟨q.2.val,by constructor <;> linarith [q.2.property.1,q.2.property.2]⟩)
  have hj : Continuous j := continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hr : range (T.tube a ∘ j) = T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} := by
    ext x
    constructor
    · rintro ⟨q,rfl⟩
      exact ⟨j q,q.2.property,rfl⟩
    · rintro ⟨q,hq,rfl⟩
      exact ⟨(q.1,⟨q.2.val,hq⟩),rfl⟩
  exact hr ▸ isPreconnected_range ((T.tube a).continuous.comp hj)

omit [ChartedSpace ThreeSpace M] [T2Space M] in
theorem central_and_boundary_spheres_subset_of_closedBand_subset_private
    (a : T.Index) {K : Set M}
    (h : T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ K) :
    range (fun z : Sphere 2 => T.tube a (z,⟨0,by norm_num⟩)) ⊆ K ∧
      ∀ side : Bool, range (T.boundarySphere (a,side)) ⊆ K := by
  constructor
  · rintro _ ⟨z,rfl⟩
    exact h (mem_image_of_mem (T.tube a) (by norm_num))
  · intro side
    rintro _ ⟨z,rfl⟩
    apply h
    refine ⟨(z,boundaryLevel side),?_,rfl⟩
    cases side <;> norm_num [boundaryLevel]

omit [ChartedSpace ThreeSpace M] [T2Space M] in
private theorem isPreconnected_band (a : T.Index) (I : Set ℝ) (hI : IsPreconnected I)
    (hsub : I ⊆ Icc (-2 : ℝ) 2) :
    IsPreconnected (T.tube a '' {q : TubeDomain | q.2.val ∈ I}) := by
  let : PreconnectedSpace (Sphere 2) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) 1)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hI
  let j : Sphere 2 × I → TubeDomain := fun q => (q.1, ⟨q.2.val, hsub q.2.property⟩)
  have hj : Continuous j := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have hr : range (T.tube a ∘ j) = T.tube a '' {q : TubeDomain | q.2.val ∈ I} := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨j q, q.2.property, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, ⟨q.2.val, hq⟩), rfl⟩
  exact hr ▸ isPreconnected_range ((T.tube a).continuous.comp hj)

omit [ChartedSpace ThreeSpace M] [T2Space M] in
private theorem band_disjoint_boundary (a : T.Index) (side : Bool) {I : Set ℝ}
    (hI : ∀ s ∈ I, s ≠ (boundaryLevel side).val) :
    Disjoint (T.tube a '' {q : TubeDomain | q.2.val ∈ I})
      (range (T.boundarySphere (a, side))) := by
  rw [disjoint_left]
  rintro x ⟨q, hq, rfl⟩ ⟨z, hz⟩
  have he := congrArg (fun p : TubeDomain => p.2.val) ((T.embedding a).injective hz)
  exact hI q.2.val hq he.symm

omit [ChartedSpace ThreeSpace M] [T2Space M] in
private theorem band_subset_cap_of_center_mem
    (a : T.Index) (side : Bool) {K : Set M} (hfront : frontier K = range (T.boundarySphere (a, side)))
    (q : Sphere 2) (hq : T.tube a (q, ⟨0, by norm_num⟩) ∈ K) :
    T.removedBand a ⊆ interior K ∧ range (T.boundarySphere (a, !side)) ⊆ interior K := by
  let I : Set ℝ := if side then Ico (-1 : ℝ) 1 else Ioc (-1 : ℝ) 1
  have hI : IsPreconnected I := by
    cases side
    · exact isPreconnected_Ioc
    · exact isPreconnected_Ico
  have hsub : I ⊆ Icc (-2 : ℝ) 2 := by
    cases side <;> simp only [I, Bool.false_eq_true, ite_false, ite_true]
    · intro s hs; constructor <;> linarith [hs.1, hs.2]
    · intro s hs; constructor <;> linarith [hs.1, hs.2]
  have havoid : Disjoint (T.tube a '' {p : TubeDomain | p.2.val ∈ I}) (frontier K) := by
    rw [hfront]
    apply band_disjoint_boundary T
    cases side <;> simp only [I, Bool.false_eq_true, ite_false, ite_true, boundaryLevel]
    · intro s hs; linarith [hs.1]
    · intro s hs; linarith [hs.2]
  have hzero : (0 : ℝ) ∈ I := by cases side <;> norm_num [I]
  have hin := isPreconnected_subset_interior_of_meets_of_disjoint_frontier
    (isPreconnected_band T a I hI hsub)
    ⟨T.tube a (q, ⟨0, by norm_num⟩), ⟨(q, ⟨0, by norm_num⟩), hzero, rfl⟩, hq⟩ havoid
  constructor
  · rintro x ⟨z, hz, rfl⟩
    apply hin
    refine ⟨z, ?_, rfl⟩
    cases side <;> simp only [I, Bool.false_eq_true, ite_false, ite_true]
    · exact ⟨hz.1, hz.2.le⟩
    · exact ⟨hz.1.le, hz.2⟩
  · rintro x ⟨z, rfl⟩
    apply hin
    refine ⟨(z, boundaryLevel (!side)), ?_, rfl⟩
    cases side <;> norm_num [I, boundaryLevel]

theorem exists_capCore_cutting_side_of_boundary_spheres_subset
    (a : T.Index) {U : Set M} (cap : Geometry.Neck.CapCore U)
    (hsmooth : ∀ side : Bool, IsSmoothEmbedding SphereModel Manifold.ThreeSpaceModel ∞ (T.boundarySphere (a, side)))
    (hinside : ∀ side : Bool, range (T.boundarySphere (a, side)) ⊆ interior U) :
    ∃ (side : Bool) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior U ∧
      frontier K = range (T.boundarySphere (a, side)) ∧ Disjoint K (T.removedBand a) := by
  classical
  choose K hK hcompact hreg hfront hKU using fun side =>
    Geometry.Neck.CapCore.exists_cap_core_side_of_sphere_embedding cap (T.boundarySphere (a, side)) (hsmooth side) (hinside side)
  let q : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hex : ∃ side : Bool, T.tube a (q, ⟨0, by norm_num⟩) ∉ K side := by
    by_contra h
    push Not at h
    have hf := (band_subset_cap_of_center_mem T a false (hfront false) q (h false)).2
    have ht := (band_subset_cap_of_center_mem T a true (hfront true) q (h true)).2
    have hfrontEmpty : frontier (K false ∪ K true) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rcases frontier_union_subset (K false) (K true) hx with hx' | hx'
      · exact hx.2 (interior_mono subset_union_right (ht (hfront false ▸ hx'.1)))
      · exact hx.2 (interior_mono subset_union_left (hf (hfront true ▸ hx'.2)))
    have hclopen : IsClopen (K false ∪ K true) :=
      isClopen_iff_frontier_eq_empty.mpr hfrontEmpty
    obtain ⟨z, hz⟩ := (hK false).some.nonempty_carrier
    have hsub : U ⊆ K false ∪ K true := cap.isConnected_carrier.isPreconnected.subset_isClopen
      hclopen ⟨z, interior_subset (hKU false hz), Or.inl hz⟩
    obtain ⟨y, hy⟩ := cap.frontier_nonempty
    have hyU := cap.isCompact_carrier.isClosed.frontier_subset hy
    exact hy.2 ((hsub hyU).elim (fun h => hKU false h) (fun h => hKU true h))
  obtain ⟨side, hside⟩ := hex
  refine ⟨side, K side, hK side, hKU side, hfront side, ?_⟩
  have hband : IsPreconnected (T.removedBand a) :=
    isPreconnected_band T a (Ioo (-1 : ℝ) 1) isPreconnected_Ioo
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have havoid : Disjoint (T.removedBand a) (frontier ((K side)ᶜ)) := by
    rw [frontier_compl, hfront side]
    change Disjoint (T.tube a '' {q : TubeDomain | q.2.val ∈ Ioo (-1 : ℝ) 1}) _
    apply band_disjoint_boundary T
    intro z hz
    cases side
    · change z ≠ -1
      linarith [hz.1]
    · change z ≠ 1
      linarith [hz.2]
  have hout := isPreconnected_subset_interior_of_meets_of_disjoint_frontier hband
    ⟨T.tube a (q, ⟨0, by norm_num⟩), ⟨(q, ⟨0, by norm_num⟩), by norm_num, rfl⟩, hside⟩ havoid
  exact disjoint_right.mpr fun x hxband hxK => interior_subset (hout hxband) hxK

theorem exists_capCore_cutting_side_of_closedBand_subset
    (a : T.Index) {U : Set M} (cap : Geometry.Neck.CapCore U)
    (hsmooth : ∀ side : Bool, IsSmoothEmbedding SphereModel Manifold.ThreeSpaceModel ∞ (T.boundarySphere (a, side)))
    (hinside : T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ interior U) :
    ∃ (side : Bool) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior U ∧
      frontier K = range (T.boundarySphere (a, side)) ∧ Disjoint K (T.removedBand a) :=
  exists_capCore_cutting_side_of_boundary_spheres_subset T a cap hsmooth
    (central_and_boundary_spheres_subset_of_closedBand_subset_private T a hinside).2

theorem exists_capCore_in_cutCore_of_boundary_spheres_subset
    (a : T.Index) {U : Set M} (cap : Geometry.Neck.CapCore U)
    (hsmooth : ∀ side : Bool, IsSmoothEmbedding SphereModel Manifold.ThreeSpaceModel ∞ (T.boundarySphere (a, side)))
    (hinside : ∀ side : Bool, range (T.boundarySphere (a, side)) ⊆ interior U)
    (hanchor : ∀ j : T.Index, j ≠ a → ∃ z ∈ T.removedBand j, z ∉ interior U) :
    ∃ (side : Bool) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior U ∧
      frontier K = range (T.boundarySphere (a, side)) ∧ K ⊆ T.core := by
  obtain ⟨side, K, hK, hKU, hfront, havoid⟩ :=
    exists_capCore_cutting_side_of_boundary_spheres_subset T a cap hsmooth hinside
  refine ⟨side, K, hK, hKU, hfront, ?_⟩
  intro x hx hremoved
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hremoved
  by_cases hja : j = a
  · exact disjoint_left.mp havoid hx (hja ▸ hxj)
  have hband : IsPreconnected (T.removedBand j) :=
    isPreconnected_band T j (Ioo (-1 : ℝ) 1) isPreconnected_Ioo
      (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hfrontdis : Disjoint (T.removedBand j) (frontier (Kᶜ)) := by
    rw [frontier_compl, hfront]
    exact (T.disjoint hja).mono (image_subset_range _ _) (by
      rintro y ⟨z, rfl⟩
      exact mem_range_self (z, boundaryLevel side))
  obtain ⟨z, hz, hzU⟩ := hanchor j hja
  have hout := isPreconnected_subset_interior_of_meets_of_disjoint_frontier (R := Kᶜ) hband
    ⟨z, hz, fun hzK => hzU (hKU hzK)⟩ hfrontdis
  exact interior_subset (hout hxj) hx

theorem exists_capCore_in_cutCore_of_single_cut_boundary_spheres_subset
    [Subsingleton T.Index] (a : T.Index) {U : Set M} (cap : Geometry.Neck.CapCore U)
    (hsmooth : ∀ side : Bool, IsSmoothEmbedding SphereModel Manifold.ThreeSpaceModel ∞ (T.boundarySphere (a, side)))
    (hinside : ∀ side : Bool, range (T.boundarySphere (a, side)) ⊆ interior U) :
    ∃ (side : Bool) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior U ∧
      frontier K = range (T.boundarySphere (a, side)) ∧ K ⊆ T.core :=
  exists_capCore_in_cutCore_of_boundary_spheres_subset T a cap hsmooth hinside
    (fun j hja => (hja (Subsingleton.elim j a)).elim)

omit [ChartedSpace ThreeSpace M] [T2Space M] in
private theorem closedBand_subset_interior_of_meets_of_frontier_eq_boundarySphere
    {K : Set M} (b : T.Boundary)
    (hfront : frontier K = range (T.boundarySphere b))
    {j : T.Index} (hjb : j ≠ b.1) (hmeet : (K ∩ T.removedBand j).Nonempty) :
    T.tube j '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1} ⊆ interior K := by
  have hdis : Disjoint
      (T.tube j '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1}) (frontier K) := by
    rw [hfront]
    exact (T.disjoint hjb).mono (image_subset_range _ _) (by
      rintro x ⟨z, rfl⟩
      exact mem_range_self (z, boundaryLevel b.2))
  obtain ⟨x, hxK, q, hq, hqx⟩ := hmeet
  apply isPreconnected_subset_interior_of_meets_of_disjoint_frontier
    (isPreconnected_closedBand_private T j) _ hdis
  exact ⟨x, ⟨q, ⟨hq.1.le, hq.2.le⟩, hqx⟩, hxK⟩

theorem exists_capCore_in_cutCore_of_captured_boundary_spheres
    (a : T.Index) {U : Set M} (cap : Geometry.Neck.CapCore U)
    (hsmooth : ∀ b : T.Boundary, IsSmoothEmbedding SphereModel Manifold.ThreeSpaceModel ∞ (T.boundarySphere b))
    (hinside : ∀ side : Bool, range (T.boundarySphere (a, side)) ⊆ interior U) :
    ∃ (b : T.Boundary) (K : Set M), Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior U ∧
      frontier K = range (T.boundarySphere b) ∧ K ⊆ T.core := by
  classical
  let occupied (K : Set M) : Finset T.Index :=
    Finset.univ.filter (fun j => (K ∩ T.removedBand j).Nonempty)
  let candidate (n : ℕ) : Prop := ∃ (b : T.Boundary) (K : Set M),
    Nonempty (Geometry.Neck.CapCore K) ∧ K ⊆ interior U ∧ frontier K = range (T.boundarySphere b) ∧
      Disjoint K (T.removedBand b.1) ∧ (occupied K).card = n
  have hex : ∃ n, candidate n := by
    obtain ⟨side, K, hK, hKU, hfront, havoid⟩ :=
      exists_capCore_cutting_side_of_boundary_spheres_subset T a cap
        (fun side => hsmooth (a, side)) hinside
    exact ⟨(occupied K).card, (a, side), K, hK, hKU, hfront, havoid, rfl⟩
  obtain ⟨b, K, hK, hKU, hfront, havoid, hcount⟩ := Nat.find_spec hex
  refine ⟨b, K, hK, hKU, hfront, ?_⟩
  intro x hxK hxremoved
  obtain ⟨j, hxj⟩ := mem_iUnion.mp hxremoved
  have hjb : j ≠ b.1 := fun he => disjoint_left.mp havoid hxK (he ▸ hxj)
  have hband := closedBand_subset_interior_of_meets_of_frontier_eq_boundarySphere T
    b hfront hjb ⟨x, hxK, hxj⟩
  obtain ⟨side, K', hK', hK'K, hfront', havoid'⟩ :=
    exists_capCore_cutting_side_of_closedBand_subset T j hK.some
      (fun side => hsmooth (j, side)) hband
  have hsub : occupied K' ⊆ occupied K := by
    intro k hk
    obtain ⟨z, hzK', hzk⟩ := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, interior_subset (hK'K hzK'), hzk⟩
  have hjold : j ∈ occupied K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hxK, hxj⟩
  have hjnew : j ∉ occupied K' := by
    intro hj
    obtain ⟨z, hzK', hzj⟩ := (Finset.mem_filter.mp hj).2
    exact disjoint_left.mp havoid' hzK' hzj
  have hlt : (occupied K').card < (occupied K).card :=
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun he => hjnew (he.symm ▸ hjold)⟩)
  exact Nat.find_min hex (hcount ▸ hlt)
    ⟨(j, side), K', hK', hK'K.trans (interior_subset.trans hKU), hfront', havoid', rfl⟩

end TubeSystem

end DifferentialGeometry.Topology.ThreeManifold
