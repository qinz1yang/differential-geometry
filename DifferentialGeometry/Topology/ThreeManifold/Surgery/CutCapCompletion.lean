module

public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapCompletion
public import DifferentialGeometry.Topology.ThreeManifold.CutCap
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import DifferentialGeometry.Topology.ThreeManifold.CappingCover
public import DifferentialGeometry.Topology.ThreeManifold.Surgery.SmoothCutCapTransition
public import DifferentialGeometry.Topology.ThreeManifold.EventData.Components
public import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion
public import DifferentialGeometry.Topology.Manifold.ImmersionImageNhds

@[expose] public section
section CutCapCompletionChildParent

noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

namespace CutCoreGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ E' G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

end CutCoreGeometry

namespace SmoothCutCapTransition

variable {P Q D N : EventData.OrientedThreeStage.{u}} (E : SmoothCutCapTransition P Q D N)

theorem removedBand_isOpen (a : E.trace.tubes.Index) :
    IsOpen (E.trace.tubes.removedBand a) := by
  let : Fact ((-2 : ℝ) < 2) := ⟨by norm_num⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z, hz, rfl⟩
  apply Topology.immersion_image_mem_nhds
    ((E.tube_smooth a).isImmersion.isImmersionAt z)
  · simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace, Module.finrank_prod]
  · change z ∈ ((𝓡 2).prod (𝓡∂ 1)).interior TubeDomain
    rw [ModelWithCorners.interior_prod]
    exact ⟨BoundarylessManifold.isInteriorPoint,
      Icc_isInteriorPoint_interior ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩
  · exact ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).mem_nhds hz

theorem core_compact : CompactSpace E.trace.tubes.core := by
  apply isCompact_iff_compactSpace.mp
  exact (isOpen_iUnion E.removedBand_isOpen).isClosed_compl.isCompact

theorem core_locallyConnected : LocallyConnectedSpace E.trace.tubes.core := by
  let := E.coreCharts
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) E.trace.tubes.core

def childCoreComponent (c : ConnectedComponents Q.Carrier) :
    ConnectedComponents E.trace.tubes.core :=
  letI := E.core_compact
  letI := E.core_locallyConnected
  E.trace.childCore c

def childParent (c : ConnectedComponents Q.Carrier) : ConnectedComponents P.Carrier :=
  letI := E.core_compact
  letI := E.core_locallyConnected
  E.trace.childParent c

abbrev ChildCore (c : ConnectedComponents Q.Carrier) :=
  ComponentCarrier (E.childCoreComponent c)

abbrev ParentCarrier (c : ConnectedComponents Q.Carrier) := ComponentCarrier (E.childParent c)

abbrev ChildCarrier (c : ConnectedComponents Q.Carrier) := ComponentCarrier c

theorem childCore_mapsTo_child (c : ConnectedComponents Q.Carrier) (x : E.ChildCore c) :
    ∃! y : SmoothCutCapTransition.ChildCarrier c,
      E.trace.presentation (E.trace.capping.coreInclusion x.1) = Sum.inl y.1 := by
  classical
  let := E.core_compact
  let := E.core_locallyConnected
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe c
  have hcore : E.trace.capping.componentMap (E.childCoreComponent c) = E.trace.cappedChild c :=
    E.trace.capping.componentEquiv.apply_symm_apply _
  have hx := (congrArg E.trace.capping.componentMap x.2).trans hcore
  have hpres :
      ConnectedComponents.mk (E.trace.presentation (E.trace.capping.coreInclusion x.1)) =
        ConnectedComponents.mk (Sum.inl q : Q.Carrier ⊕ D.Carrier) := by
    have h := congrArg E.trace.presentation.continuous.connectedComponentsMap hx
    simpa [CutCapTopology.cappedChild, ← hq] using h
  let retraction : Q.Carrier ⊕ D.Carrier → Q.Carrier := Sum.elim id (fun _ => q)
  have hret : Continuous retraction := continuous_sum_dom.2 ⟨continuous_id, continuous_const⟩
  cases hf : E.trace.presentation (E.trace.capping.coreInclusion x.1) with
  | inl y =>
    have hy : ConnectedComponents.mk y = c := by
      have h := congrArg hret.connectedComponentsMap hpres
      simpa [retraction, hf, hq] using h
    refine ⟨⟨y, hy⟩, rfl, ?_⟩
    intro z hz
    apply Subtype.ext
    exact Sum.inl.inj hz.symm
  | inr d =>
    let tag : Q.Carrier ⊕ D.Carrier → Bool := Sum.elim (fun _ => false) (fun _ => true)
    have htag : Continuous tag := continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
    have htagEq : (ConnectedComponents.mk true : ConnectedComponents Bool) =
        ConnectedComponents.mk false := by
      simpa [tag, hf] using congrArg htag.connectedComponentsMap hpres
    have hmem := ConnectedComponents.coe_eq_coe'.mp htagEq
    simp at hmem

def childCoreInclusionFun (c : ConnectedComponents Q.Carrier) : E.ChildCore c → SmoothCutCapTransition.ChildCarrier c :=
  fun x => Classical.choose (E.childCore_mapsTo_child c x)

theorem childCoreInclusionFun_eq (c : ConnectedComponents Q.Carrier) (x : E.ChildCore c) :
    E.trace.presentation (E.trace.capping.coreInclusion x.1) =
      Sum.inl (E.childCoreInclusionFun c x).1 :=
  (Classical.choose_spec (E.childCore_mapsTo_child c x)).1

theorem childCoreInclusion_continuous (c : ConnectedComponents Q.Carrier) :
    Continuous (E.childCoreInclusionFun c) := by
  obtain ⟨q, _⟩ := ConnectedComponents.surjective_coe c
  let retraction : Q.Carrier ⊕ D.Carrier → Q.Carrier := Sum.elim id (fun _ => q)
  have hret : Continuous retraction := continuous_sum_dom.2 ⟨continuous_id, continuous_const⟩
  apply continuous_induced_rng.2
  have h : Continuous (fun x : E.ChildCore c =>
      retraction (E.trace.presentation (E.trace.capping.coreInclusion x.1))) :=
    hret.comp (E.trace.presentation.continuous.comp
      (E.trace.capping.coreInclusion.continuous.comp continuous_subtype_val))
  apply h.congr
  intro x
  rw [E.childCoreInclusionFun_eq c x]
  rfl

def childCoreInclusion (c : ConnectedComponents Q.Carrier) : C(E.ChildCore c, SmoothCutCapTransition.ChildCarrier c) :=
  ⟨E.childCoreInclusionFun c, E.childCoreInclusion_continuous c⟩

theorem childCore_mem_parent (c : ConnectedComponents Q.Carrier) (x : E.ChildCore c) :
    ConnectedComponents.mk (x.1.1 : P.Carrier) = E.childParent c := by
  change continuous_subtype_val.connectedComponentsMap (ConnectedComponents.mk x.1) =
    continuous_subtype_val.connectedComponentsMap (E.childCoreComponent c)
  exact congrArg continuous_subtype_val.connectedComponentsMap x.2

def childCoreIntoParent (c : ConnectedComponents Q.Carrier) : C(E.ChildCore c, E.ParentCarrier c) :=
  ⟨fun x => ⟨x.1.1, E.childCore_mem_parent c x⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩

abbrev ChildCapBoundary (c : ConnectedComponents Q.Carrier) :=
  {b : E.trace.tubes.Boundary // ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
    ConnectedComponents.mk (E.trace.tubes.coreBoundarySphere b y) = E.childCoreComponent c}

theorem childCap_mapsTo_child (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) (x : Topology.Manifold.ThreeBall) :
    ∃! q : SmoothCutCapTransition.ChildCarrier c,
      E.trace.presentation (E.trace.capping.cap b.1 x) = Sum.inl q.1 := by
  classical
  let : ConnectedSpace Topology.Manifold.ThreeBall := isConnected_iff_connectedSpace.mp
    ((convex_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1).isConnected ⟨0, by simp⟩)
  let y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 := ⟨EuclideanSpace.single 0 1, by
    simp [DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere, PiLp.norm_single]⟩
  let z : E.ChildCore c :=
    ⟨E.trace.tubes.coreBoundarySphere b.1 (E.trace.capping.attaching b.1 y), b.2 _⟩
  let q := E.childCoreInclusionFun c z
  have hboundary : E.trace.presentation (E.trace.capping.cap b.1 (Topology.Manifold.sphereToThreeBall y)) =
      Sum.inl q.1 := by
    rw [E.trace.capping.boundary_eq]
    exact E.childCoreInclusionFun_eq c z
  have hball : ConnectedComponents.mk x = ConnectedComponents.mk (Topology.Manifold.sphereToThreeBall y) :=
    Subsingleton.elim _ _
  have hpres : ConnectedComponents.mk (E.trace.presentation (E.trace.capping.cap b.1 x)) =
      ConnectedComponents.mk (Sum.inl q.1 : Q.Carrier ⊕ D.Carrier) := by
    have h := congrArg
      (E.trace.presentation.continuous.comp (E.trace.capping.cap b.1).continuous).connectedComponentsMap
      hball
    exact h.trans (congrArg ConnectedComponents.mk hboundary)
  let retraction : Q.Carrier ⊕ D.Carrier → Q.Carrier := Sum.elim id (fun _ => q.1)
  have hret : Continuous retraction := continuous_sum_dom.2 ⟨continuous_id, continuous_const⟩
  cases hf : E.trace.presentation (E.trace.capping.cap b.1 x) with
  | inl p =>
    have hp : ConnectedComponents.mk p = c := by
      have h := congrArg hret.connectedComponentsMap hpres
      simpa [retraction, hf, q.2] using h
    refine ⟨⟨p, hp⟩, rfl, ?_⟩
    intro w hw
    exact Subtype.ext (Sum.inl.inj hw.symm)
  | inr d =>
    let tag : Q.Carrier ⊕ D.Carrier → Bool := Sum.elim (fun _ => false) (fun _ => true)
    have htag : Continuous tag := continuous_sum_dom.2 ⟨continuous_const, continuous_const⟩
    have htagEq : (ConnectedComponents.mk true : ConnectedComponents Bool) =
        ConnectedComponents.mk false := by
      simpa [tag, hf] using congrArg htag.connectedComponentsMap hpres
    have hmem := ConnectedComponents.coe_eq_coe'.mp htagEq
    simp at hmem

def childCapFun (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Topology.Manifold.ThreeBall → SmoothCutCapTransition.ChildCarrier c := fun x => Classical.choose (E.childCap_mapsTo_child c b x)

theorem childCapFun_eq (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c)
    (x : Topology.Manifold.ThreeBall) : E.trace.presentation (E.trace.capping.cap b.1 x) =
      Sum.inl (E.childCapFun c b x).1 :=
  (Classical.choose_spec (E.childCap_mapsTo_child c b x)).1

theorem childCapFun_continuous (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Continuous (E.childCapFun c b) := by
  obtain ⟨q, _⟩ := ConnectedComponents.surjective_coe c
  let retraction : Q.Carrier ⊕ D.Carrier → Q.Carrier := Sum.elim id (fun _ => q)
  have hret : Continuous retraction := continuous_sum_dom.2 ⟨continuous_id, continuous_const⟩
  apply continuous_induced_rng.2
  have h : Continuous (fun x : Topology.Manifold.ThreeBall => retraction
      (E.trace.presentation (E.trace.capping.cap b.1 x))) :=
    hret.comp (E.trace.presentation.continuous.comp (E.trace.capping.cap b.1).continuous)
  apply h.congr
  intro x
  rw [E.childCapFun_eq c b x]
  rfl

def childCap (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    C(Topology.Manifold.ThreeBall, SmoothCutCapTransition.ChildCarrier c) := ⟨E.childCapFun c b, E.childCapFun_continuous c b⟩

theorem childCap_isEmbedding (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    Topology.IsEmbedding (E.childCap c b) := by
  have hg : Topology.IsEmbedding (fun q : SmoothCutCapTransition.ChildCarrier c =>
      (Sum.inl q.1 : Q.Carrier ⊕ D.Carrier)) :=
    Topology.IsEmbedding.inl.comp Topology.IsEmbedding.subtypeVal
  apply hg.of_comp_iff.mp
  have hf : (fun x : Topology.Manifold.ThreeBall => (Sum.inl (E.childCap c b x).1 : Q.Carrier ⊕ D.Carrier)) =
      E.trace.presentation ∘ E.trace.capping.cap b.1 := by
    funext x
    exact (E.childCapFun_eq c b x).symm
  change Topology.IsEmbedding (fun x : Topology.Manifold.ThreeBall =>
    (Sum.inl (E.childCap c b x).1 : Q.Carrier ⊕ D.Carrier))
  rw [hf]
  exact E.trace.presentation.isEmbedding.comp (E.trace.capping.capEmbedding b.1)

theorem childCap_boundary_eq (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c)
    (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) : E.childCap c b (Topology.Manifold.sphereToThreeBall y) =
      E.childCoreInclusion c
        ⟨E.trace.tubes.coreBoundarySphere b.1 (E.trace.capping.attaching b.1 y), b.2 _⟩ := by
  apply Subtype.ext
  apply Sum.inl.inj (β := D.Carrier)
  change Sum.inl (E.childCapFun c b (Topology.Manifold.sphereToThreeBall y)).1 = _
  rw [← E.childCapFun_eq c b (Topology.Manifold.sphereToThreeBall y), E.trace.capping.boundary_eq]
  exact E.childCoreInclusionFun_eq c
    ⟨E.trace.tubes.coreBoundarySphere b.1 (E.trace.capping.attaching b.1 y), b.2 _⟩

def childCarrierOpenCover (E : SmoothCutCapTransition P Q D N) : Prop :=
  ∀ c : ConnectedComponents Q.Carrier,
    SimplyConnectedSpace (P.component (E.childParent c)).Carrier →
    ∃ (U V : Set (SmoothCutCapTransition.ChildCarrier c)) (x₀ : SmoothCutCapTransition.ChildCarrier c),
      IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ x₀ ∈ U ∧ x₀ ∈ V ∧
      Set.range (E.childCoreInclusion c) ⊆ U ∧
      (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) ⊆ V ∧
      SimplyConnectedSpace U ∧ SimplyConnectedSpace V ∧
      PathConnectedSpace (↑(U ∩ V))

theorem child_simplyConnected_of_childCarrierOpenCover (E : SmoothCutCapTransition P Q D N)
    (h : E.childCarrierOpenCover) (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (P.component (E.childParent c)).Carrier] :
    SimplyConnectedSpace (Q.component c).Carrier := by
  obtain ⟨U, V, x₀, hU, hV, hcov, hxU, hxV, _, _, hSU, hSV, hpc⟩ := h c inferInstance
  exact @DifferentialGeometry.Topology.VanKampen.simplyConnectedSpace_of_open_cover
    (SmoothCutCapTransition.ChildCarrier c) _ U V hU hV hcov x₀ ⟨hxU, hxV⟩ hSU hSV hpc

theorem childCore_compactSpace (c : ConnectedComponents Q.Carrier) : CompactSpace (E.ChildCore c) := by
  let := E.core_compact
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (E.childCoreComponent c)
  have hs : ({y : E.trace.tubes.core | ConnectedComponents.mk y = E.childCoreComponent c} : Set _) =
      connectedComponent x := by
    ext y
    rw [← hx]
    exact ConnectedComponents.coe_eq_coe'
  have hc : IsCompact ({y : E.trace.tubes.core |
      ConnectedComponents.mk y = E.childCoreComponent c} : Set _) := by
    rw [hs]
    exact isClosed_connectedComponent.isCompact
  exact isCompact_iff_compactSpace.mp hc

theorem childCoreInclusion_injective (c : ConnectedComponents Q.Carrier) :
    Function.Injective (E.childCoreInclusion c) := by
  intro x y h
  have hval : (E.childCoreInclusionFun c x).1 = (E.childCoreInclusionFun c y).1 :=
    congrArg Subtype.val h
  have hpres : E.trace.presentation (E.trace.capping.coreInclusion x.1) =
      E.trace.presentation (E.trace.capping.coreInclusion y.1) := by
    rw [E.childCoreInclusionFun_eq c x, E.childCoreInclusionFun_eq c y, hval]
  exact Subtype.ext (E.trace.capping.coreEmbedding.injective (E.trace.presentation.injective hpres))

theorem childCoreInclusion_isEmbedding (c : ConnectedComponents Q.Carrier) :
    Topology.IsEmbedding (E.childCoreInclusion c) := by
  let : CompactSpace (E.ChildCore c) := E.childCore_compactSpace c
  exact (Continuous.isClosedEmbedding (E.childCoreInclusion c).continuous
    (E.childCoreInclusion_injective c)).isEmbedding

theorem childCore_range_isSimplyConnected (c : ConnectedComponents Q.Carrier)
    [SimplyConnectedSpace (E.ChildCore c)] :
    IsSimplyConnected (Set.range (E.childCoreInclusion c)) :=
  ((E.childCoreInclusion_isEmbedding c).toHomeomorph.toHomotopyEquiv).symm.simplyConnectedSpace

theorem childCap_range_isSimplyConnected (c : ConnectedComponents Q.Carrier)
    (b : E.ChildCapBoundary c) :
    IsSimplyConnected (Set.range (E.childCap c b)) :=
  ((E.childCap_isEmbedding c b).toHomeomorph.toHomotopyEquiv).symm.simplyConnectedSpace

theorem range_childCoreInclusion_union_range_childCap
    (c : ConnectedComponents Q.Carrier) :
    Set.range (E.childCoreInclusion c) ∪
      (⋃ b : E.ChildCapBoundary c, Set.range (E.childCap c b)) = univ := by
  classical
  have hball : ConnectedSpace Topology.Manifold.ThreeBall :=
    isConnected_iff_connectedSpace.mp
      ((convex_closedBall (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1).isConnected ⟨0, by simp⟩)
  obtain ⟨q, rfl⟩ := ConnectedComponents.surjective_coe c
  refine Set.eq_univ_of_forall fun v => ?_
  have hv : E.trace.presentation.symm (Sum.inl v.1) ∈
      Set.range E.trace.capping.coreInclusion ∪
        ⋃ b, Set.range (E.trace.capping.cap b) := by
    rw [E.trace.capping.exhaustive]
    trivial
  have hcap0 : E.trace.cappedChild (ConnectedComponents.mk q) =
      ConnectedComponents.mk (E.trace.presentation.symm (Sum.inl q)) := by
    rw [CutCapTopology.cappedChild]
    rfl
  have hcapv : ConnectedComponents.mk (E.trace.presentation.symm (Sum.inl v.1)) =
      ConnectedComponents.mk (E.trace.presentation.symm (Sum.inl q)) := by
    have h := congrArg (E.trace.presentation.symm.continuous.comp continuous_inl).connectedComponentsMap
      (v.2 : ConnectedComponents.mk v.1 = ConnectedComponents.mk q)
    simpa using h
  have hcap : E.trace.cappedChild (ConnectedComponents.mk q) =
      ConnectedComponents.mk (E.trace.presentation.symm (Sum.inl v.1)) :=
    hcap0.trans hcapv.symm
  have hcoreCompact : CompactSpace E.trace.tubes.core := E.core_compact
  have hcoreConnected : LocallyConnectedSpace E.trace.tubes.core := E.core_locallyConnected
  have hNt2 : T2Space N.Carrier := N.hausdorff
  have hcore : E.trace.capping.componentMap
      (E.childCoreComponent (ConnectedComponents.mk q)) =
      E.trace.cappedChild (ConnectedComponents.mk q) :=
    E.trace.capping.componentEquiv.apply_symm_apply _
  rcases hv with hv | hv
  · obtain ⟨x, hx⟩ := hv
    have hpres : E.trace.presentation (E.trace.capping.coreInclusion x) = Sum.inl v.1 := by
      rw [hx, Homeomorph.apply_symm_apply]
    have hcap2 : ConnectedComponents.mk (E.trace.capping.coreInclusion x) =
        E.trace.cappedChild (ConnectedComponents.mk q) := by
      rw [hcap, hx]
    have hchild : ConnectedComponents.mk x = E.childCoreComponent (ConnectedComponents.mk q) := by
      apply (DifferentialGeometry.Topology.Attachment.Capping.componentMap_bijective
        E.trace.capping.toAttachment).injective
      change E.trace.capping.componentMap _ = E.trace.capping.componentMap _
      rw [Capping.componentMap_mk, hcore]
      exact hcap2
    refine Or.inl ⟨⟨x, hchild⟩, ?_⟩
    apply Subtype.ext
    exact Sum.inl.inj ((E.childCoreInclusionFun_eq (ConnectedComponents.mk q)
      ⟨x, hchild⟩).symm.trans hpres)
  · obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hv
    obtain ⟨z, hz⟩ := hb
    have hpres : E.trace.presentation (E.trace.capping.cap b z) = Sum.inl v.1 := by
      rw [hz, Homeomorph.apply_symm_apply]
    have hcap2 : ConnectedComponents.mk (E.trace.capping.cap b z) =
        E.trace.cappedChild (ConnectedComponents.mk q) := by
      rw [hcap, ← hz]
    have hpre : IsPreconnected (Set.range (E.trace.capping.cap b)) :=
      isPreconnected_range (E.trace.capping.cap b).continuous
    have hsame : ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
        ConnectedComponents.mk (E.trace.capping.cap b (Topology.Manifold.sphereToThreeBall y)) =
          ConnectedComponents.mk (E.trace.capping.cap b z) := fun y =>
      ConnectedComponents.coe_eq_coe'.mpr
        (hpre.subset_connectedComponent (Set.mem_range_self z)
          (Set.mem_range_self (Topology.Manifold.sphereToThreeBall y)))
    have hbound : ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
        ConnectedComponents.mk (E.trace.tubes.coreBoundarySphere b y) =
          E.childCoreComponent (ConnectedComponents.mk q) := by
      intro y
      have hpreB : IsPreconnected (Set.range (E.trace.tubes.coreBoundarySphere b)) := by
        have hsphere : ConnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isConnected_iff_connectedSpace.mp
          (isConnected_sphere (by rw [← Module.finrank_eq_rank]; norm_num)
            (0 : EuclideanSpace ℝ (Fin 3)) (by norm_num : (0 : ℝ) ≤ 1))
        exact isPreconnected_range (E.trace.tubes.coreBoundarySphere b).continuous
      have hall : ConnectedComponents.mk (E.trace.tubes.coreBoundarySphere b y) =
          ConnectedComponents.mk (E.trace.tubes.coreBoundarySphere b
            (E.trace.capping.attaching b y)) :=
        ConnectedComponents.coe_eq_coe'.mpr
          (hpreB.subset_connectedComponent
            (Set.mem_range_self (E.trace.capping.attaching b y)) (Set.mem_range_self y))
      have hkey : ConnectedComponents.mk (E.trace.capping.coreInclusion
          (E.trace.tubes.coreBoundarySphere b (E.trace.capping.attaching b y))) =
          E.trace.cappedChild (ConnectedComponents.mk q) := by
        rw [← E.trace.capping.boundary_eq b y]
        exact (hsame y).trans hcap2
      rw [hall]
      apply (DifferentialGeometry.Topology.Attachment.Capping.componentMap_bijective
        E.trace.capping.toAttachment).injective
      change E.trace.capping.componentMap _ = E.trace.capping.componentMap _
      rw [Capping.componentMap_mk, hcore]
      exact hkey
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨b, hbound⟩, ?_⟩)
    refine ⟨z, ?_⟩
    apply Subtype.ext
    exact Sum.inl.inj ((E.childCapFun_eq (ConnectedComponents.mk q) ⟨b, hbound⟩ z).symm.trans hpres)

theorem retainedBoundary_of_mem_childCapBoundary
    (c : ConnectedComponents Q.Carrier) (b : E.ChildCapBoundary c) :
    ∀ y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, E.trace.tubes.coreBoundarySphere b.1 y ∈ E.trace.retainedCore := by
  have hcoreCompact : CompactSpace E.trace.tubes.core := E.core_compact
  have hcoreConnected : LocallyConnectedSpace E.trace.tubes.core := E.core_locallyConnected
  have hNt2 : T2Space N.Carrier := N.hausdorff
  intro y
  exact CutCapTopology.childCore_subset_retainedCore E.trace c (b.2 y)
end SmoothCutCapTransition

namespace SmoothCutCapTransition

theorem childParent_congr {P Q D N P' Q' D' N' : EventData.OrientedThreeStage.{u}}
    (E : SmoothCutCapTransition P Q D N) (F : SmoothCutCapTransition P' Q' D' N')
    (hp : P = P') (hq : Q = Q') (hd : D = D') (hn : N = N') (hEF : HEq E F)
    (c : ConnectedComponents Q.Carrier) :
    (hp ▸ E.childParent c) = F.childParent (hq ▸ c) := by
  cases hp
  cases hq
  cases hd
  cases hn
  cases eq_of_heq hEF
  rfl

end SmoothCutCapTransition

end DifferentialGeometry.Topology.ThreeManifold.Surgery
end
end CutCapCompletionChildParent
section CutCapCompletionCoreCapOppositeSides

set_option autoImplicit false

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

local instance coreCapOppositeSidesCharted : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

local instance coreCapOppositeSidesIsManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

theorem sphereToClosedCell_norm
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ‖(sphereToClosedCell z).1‖ = 1 := by
  have h : dist z.1 (0 : EuclideanSpace ℝ (Fin 3)) = 1 := z.2
  rw [dist_eq_norm, sub_zero] at h
  exact h

theorem image_inter_disjoint_of_core_cap_intersection
    {N A Z S : Type*} (coreInclusion : A → N) (cap : Z → N) (center : S → A)
    (boundary : S → Z) (cellInterior : Set Z)
    (hinter : Set.range coreInclusion ∩ Set.range cap = Set.range (coreInclusion ∘ center))
    (hcap : Function.Injective cap)
    (hboundary : ∀ s, cap (boundary s) = coreInclusion (center s))
    (hsphere : ∀ s, boundary s ∉ cellInterior) :
    cap '' cellInterior ∩ Set.range coreInclusion = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro y ⟨⟨z, hz, rfl⟩, x, hx⟩
  have hmem : cap z ∈ Set.range coreInclusion ∩ Set.range cap :=
    ⟨⟨x, hx⟩, ⟨z, rfl⟩⟩
  rw [hinter] at hmem
  obtain ⟨s, hs⟩ := hmem
  have h1 : cap (boundary s) = cap z := by rw [hboundary s]; exact hs
  exact hsphere s (hcap h1 ▸ hz)

theorem SphericalCapping.cap_interiorImage_disjoint_coreImage
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) (b : T.Boundary) :
    (K.cap b) '' {z : ClosedCell 3 | ‖z.1‖ < 1} ∩ Set.range K.coreInclusion = ∅ :=
  image_inter_disjoint_of_core_cap_intersection
    (fun x => K.coreInclusion x) (fun z => K.cap b z)
    (fun y => T.coreBoundarySphere b y)
    (fun z => sphereToClosedCell ((K.attaching b).symm z))
    {z : ClosedCell 3 | ‖z.1‖ < 1}
    (K.core_cap_intersection b) (K.cap_embedding b).isEmbedding.injective
    (fun z => by rw [K.boundary_eq b ((K.attaching b).symm z), Diffeomorph.apply_symm_apply])
    (fun z => by
      simp only [Set.mem_ofPred_eq]
      rw [sphereToClosedCell_norm]
      norm_num)

theorem SphericalCapping.eq_sphereToClosedCell_of_cap_mem_coreImage
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) (b : T.Boundary) {z : ClosedCell 3}
    (hz : K.cap b z ∈ Set.range K.coreInclusion) :
    ∃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphereToClosedCell w = z := by
  obtain ⟨x, hx⟩ := hz
  have hmem : K.cap b z ∈ Set.range K.coreInclusion ∩ Set.range (K.cap b) :=
    ⟨⟨x, hx⟩, ⟨z, rfl⟩⟩
  rw [K.core_cap_intersection b] at hmem
  obtain ⟨y, hy⟩ := hmem
  refine ⟨(K.attaching b).symm y, ?_⟩
  have hb := K.boundary_eq b ((K.attaching b).symm y)
  rw [Diffeomorph.apply_symm_apply] at hb
  exact (K.cap_embedding b).isEmbedding.injective (hb.trans hy)

theorem SphericalCapping.cap_sphereImage_eq_coreBoundarySphere
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) (b : T.Boundary) :
    (K.cap b) '' Set.range sphereToClosedCell =
      Set.range (K.coreInclusion.comp (T.coreBoundarySphere b)) := by
  ext y
  constructor
  · rintro ⟨z, ⟨w, rfl⟩, rfl⟩
    exact ⟨K.attaching b w, (K.boundary_eq b w).symm⟩
  · rintro ⟨y, rfl⟩
    refine ⟨sphereToClosedCell ((K.attaching b).symm y), ⟨_, rfl⟩, ?_⟩
    rw [K.boundary_eq b ((K.attaching b).symm y), Diffeomorph.apply_symm_apply]
    rfl

theorem SphericalCapping.compl_coreImage_subset_iUnion_capInteriorImage
    {M N : ClosedOrientedManifold.{u} 3} {T : SphericalTubeSystem M}
    (K : SphericalCapping M N T) :
    (Set.range K.coreInclusion)ᶜ ⊆
      ⋃ b, (K.cap b) '' {z : ClosedCell 3 | ‖z.1‖ < 1} := by
  intro y hy
  have hmem : y ∈ Set.range K.coreInclusion ∪ ⋃ b, Set.range (K.cap b) := by
    rw [K.exhaustive]
    trivial
  rcases hmem with h | h
  · exact absurd h hy
  · obtain ⟨b, z, rfl⟩ := Set.mem_iUnion.mp h
    refine Set.mem_iUnion.mpr ⟨b, ⟨z, ?_, rfl⟩⟩
    by_contra hz
    refine hy ?_
    have hw : sphereToClosedCell
        (⟨z.1, Metric.mem_sphere.mpr
          (by rw [dist_eq_norm, sub_zero]; exact le_antisymm z.2 (not_lt.mp hz))⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = z := Subtype.ext rfl
    have hsphere : K.cap b z ∈ Set.range (K.coreInclusion.comp (T.coreBoundarySphere b)) := by
      rw [← K.cap_sphereImage_eq_coreBoundarySphere b]
      exact ⟨z, ⟨_, hw⟩, rfl⟩
    obtain ⟨x, hx⟩ := hsphere
    exact ⟨(T.coreBoundarySphere b) x, hx⟩

def SphericalCapping.corePositiveAtBoundary {M N : ClosedOrientedManifold.{u} 3}
    {T : SphericalTubeSystem M} (K : SphericalCapping M N T) : Prop :=
  letI := K.coreCharts
  letI := K.coreSmooth
  ∀ x : T.core, (𝓡∂ 3).IsBoundaryPoint x →
    ∃ hi : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3)
      (Subtype.val : T.core → M.Carrier) x),
    ∃ hj : Function.Bijective (mfderiv (𝓡∂ 3) (𝓡 3) K.coreInclusion x),
      Orientation.map (Fin 3)
        ((LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3)
          (Subtype.val : T.core → M.Carrier) x).toLinearMap hi).symm.trans
          (LinearEquiv.ofBijective (mfderiv (𝓡∂ 3) (𝓡 3) K.coreInclusion x).toLinearMap hj))
        (M.orientation.orientation x.1) = N.orientation.orientation (K.coreInclusion x)

def SphericalTubeSystem.outwardNormalFirstIsStandardSphereOrientation
    {M : ClosedOrientedManifold.{u} 3} (T : SphericalTubeSystem M) : Prop :=
  ∀ (b : T.Boundary) (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v w : TangentSpace (𝓡 2) z),
    let _ : FiniteDimensional ℝ (TangentSpace (𝓡 3) (T.boundarySphere b z)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    let d := mfderiv (𝓡 2) (𝓡 3) (⇑(T.boundarySphere b)) z
    let e := mfderiv (𝓡 2) (𝓡 3)
      (Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) z
    (0 < ((M.orientation.orientation (T.boundarySphere b z)).someBasis (by
      change Fintype.card (Fin 3) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
      simp)).det
      (Fin.cons (T.outwardVector b z) (Fin.cons (d v) (Fin.cons (d w) ![])))) ↔
      (if b.2 then (1 : ℝ) else -1) *
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
          (Fin.cons z.1 (Fin.cons (e v) (Fin.cons (e w) ![]))) < 0

theorem image_inter_disjoint_of_core_cap_intersection_witness :
    (id : ℝ → ℝ) '' {z : ℝ | z ≠ 0} ∩ Set.range (fun _ : ℝ => (0 : ℝ)) = ∅ :=
  image_inter_disjoint_of_core_cap_intersection
    (fun _ : ℝ => (0 : ℝ)) id id (fun _ : ℝ => (0 : ℝ))
    {z : ℝ | z ≠ 0}
    (by rw [Set.range_id, Set.inter_univ, Function.comp_id])
    Function.injective_id (fun _ => rfl) (fun _ hs => hs rfl)

theorem exists_core_cap_intersection_not_disjoint :
    ∃ (coreInclusion cap center boundary : ℝ → ℝ) (cellInterior : Set ℝ),
      Set.range coreInclusion ∩ Set.range cap = Set.range (coreInclusion ∘ center) ∧
        Function.Injective cap ∧
        (∀ s, cap (boundary s) = coreInclusion (center s)) ∧
        cap '' cellInterior ∩ Set.range coreInclusion ≠ ∅ :=
  ⟨fun _ : ℝ => (0 : ℝ), id, id, fun _ : ℝ => (0 : ℝ), Set.univ,
    by rw [Set.range_id, Set.inter_univ, Function.comp_id],
    Function.injective_id, (fun _ => rfl), by
      intro h
      have h0 : (0 : ℝ) ∈ id '' Set.univ ∩ Set.range (fun _ : ℝ => (0 : ℝ)) :=
        ⟨⟨0, trivial, rfl⟩, ⟨0, rfl⟩⟩
      rw [h] at h0
      exact h0⟩

end DifferentialGeometry.Topology
end
end CutCapCompletionCoreCapOppositeSides

set_option autoImplicit false
noncomputable section
open Bundle Manifold Set Topology
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.Surgery

universe u

local instance : ChartedSpace (EuclideanHalfSpace 3) (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellChartedSpaceSucc 2

local instance : IsManifold (𝓡∂ 3) ∞ (DifferentialGeometry.Topology.ClosedCell 3) :=
  DifferentialGeometry.Topology.Handle.closedCellIsManifold 2

private theorem closedCell_mem_closure_ballInterior (z : DifferentialGeometry.Topology.ClosedCell 3) :
    z ∈ closure {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} := by
  rw [_root_.Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
  have he : (Subtype.val : DifferentialGeometry.Topology.ClosedCell 3 → EuclideanSpace ℝ (Fin 3)) ''
      {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} = Metric.ball 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [Metric.mem_ball, dist_eq_norm, sub_zero]
      exact hy
    · intro hx
      have h : ‖x‖ < 1 := by
        rw [Metric.mem_ball, dist_eq_norm, sub_zero] at hx
        exact hx
      exact ⟨⟨x, h.le⟩, h, rfl⟩
  rw [he, closure_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_preimage,
    Metric.mem_closedBall, dist_eq_norm, sub_zero]
  exact z.property

theorem SmoothCutCapCompletion.retained_complement_of_sphericalCapping
    {P Q D N : EventData.OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (K : DifferentialGeometry.Topology.SphericalCapping P.toClosedOrientedManifold
      N.toClosedOrientedManifold (Defs.SphericalTubeSystem.ofSmoothCutCapTransition X)) :
    (interior {q : Q.Carrier | ∃ x : (Defs.SphericalTubeSystem.ofSmoothCutCapTransition X).core,
      X.presentation (K.coreInclusion x) = Sum.inl q})ᶜ =
      {q : Q.Carrier | ∃ b, ∃ z : DifferentialGeometry.Topology.ClosedCell 3,
        X.presentation (K.cap b z) = Sum.inl q} := by
  classical
  let T := Defs.SphericalTubeSystem.ofSmoothCutCapTransition X
  let e := X.presentation
  let S : Set Q.Carrier := {q | ∃ x : T.core, e (K.coreInclusion x) = Sum.inl q}
  let Tc : Set Q.Carrier := {q | ∃ b : T.Boundary,
    ∃ z : DifferentialGeometry.Topology.ClosedCell 3, e (K.cap b z) = Sum.inl q}
  have hUnion : IsCompact (⋃ b : T.Boundary, range (K.cap b)) :=
    isCompact_iUnion fun b => isCompact_range (K.cap b).continuous
  have hAclosed : IsClosed (e.toHomeomorph ⁻¹'
      (range (Sum.inl : Q.Carrier → Q.Carrier ⊕ D.Carrier))) :=
    (isClopen_range_inl (X := Q.Carrier) (Y := D.Carrier)).isClosed.preimage
      e.toHomeomorph.continuous
  have hTc : Tc = (fun q : Q.Carrier => Sum.inl q) ⁻¹'
      (e.toHomeomorph '' ((⋃ b : T.Boundary, range (K.cap b)) ∩
        (e.toHomeomorph ⁻¹' (range (Sum.inl : Q.Carrier → Q.Carrier ⊕ D.Carrier))))) := by
    ext q
    constructor
    · rintro ⟨b, z, hz⟩
      exact ⟨K.cap b z, ⟨mem_iUnion.mpr ⟨b, mem_range_self z⟩, ⟨q, hz.symm⟩⟩, hz⟩
    · rintro ⟨n, ⟨hnU, hnA⟩, hnq⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp hnU
      obtain ⟨z, rfl⟩ := hb
      exact ⟨b, z, hnq⟩
  have hTc_closed : IsClosed Tc := by
    rw [hTc]
    exact ((hUnion.inter_right hAclosed).image e.toHomeomorph.continuous).isClosed.preimage
      continuous_inl
  have hcover : S ∪ Tc = univ := by
    refine eq_univ_iff_forall.mpr fun q => ?_
    have hmem : e.toHomeomorph.symm (Sum.inl q) ∈
        range K.coreInclusion ∪ ⋃ b : T.Boundary, range (K.cap b) := by
      rw [K.exhaustive]
      trivial
    rcases hmem with h | h
    · left
      obtain ⟨x, hx⟩ := mem_range.mp h
      exact ⟨x, by rw [hx]; exact e.apply_symm_apply (Sum.inl q)⟩
    · right
      obtain ⟨b, hb⟩ := mem_iUnion.mp h
      obtain ⟨z, hz⟩ := mem_range.mp hb
      exact ⟨b, z, by rw [hz]; exact e.apply_symm_apply (Sum.inl q)⟩
  have hsub : Tcᶜ ⊆ interior S := by
    refine interior_maximal (fun q hq => ?_) hTc_closed.isOpen_compl
    have hmem : q ∈ S ∪ Tc := by rw [hcover]; trivial
    rcases hmem with h | h
    · exact h
    · exact absurd h hq
  have hmain : Tc ⊆ (interior S)ᶜ := by
    intro q hqT hqint
    obtain ⟨b, z, hz⟩ := hqT
    have hn : e.toHomeomorph.symm (Sum.inl q) = K.cap b z := by
      rw [← hz]
      exact Homeomorph.symm_apply_apply e.toHomeomorph _
    have hOpenMap1 : IsOpenMap (e.toHomeomorph.symm ∘ (Sum.inl : Q.Carrier → Q.Carrier ⊕ D.Carrier)) :=
      (Homeomorph.isOpenMap e.toHomeomorph.symm).comp isOpenMap_inl
    have hVopen : IsOpen (e.toHomeomorph.symm '' (Sum.inl '' interior S)) := by
      rw [← Set.image_comp]
      exact hOpenMap1 (interior S) isOpen_interior
    have hVsub : e.toHomeomorph.symm '' (Sum.inl '' interior S) ⊆ range K.coreInclusion := by
      rintro n ⟨u, ⟨v, hv, rfl⟩, rfl⟩
      obtain ⟨x, hx⟩ := interior_subset hv
      refine ⟨x, ?_⟩
      rw [← hx]
      exact (Homeomorph.symm_apply_apply e.toHomeomorph _).symm
    have hnV : e.toHomeomorph.symm (Sum.inl q) ∈
        e.toHomeomorph.symm '' (Sum.inl '' interior S) :=
      ⟨Sum.inl q, ⟨q, hqint, rfl⟩, rfl⟩
    have hnint : e.toHomeomorph.symm (Sum.inl q) ∈ interior (range K.coreInclusion) :=
      interior_maximal hVsub hVopen hnV
    have hninter : e.toHomeomorph.symm (Sum.inl q) ∈
        range K.coreInclusion ∩ range (K.cap b) :=
      ⟨interior_subset hnint, ⟨z, hn.symm⟩⟩
    rw [K.core_cap_intersection b] at hninter
    obtain ⟨y, hy⟩ := mem_range.mp hninter
    have hcapz : K.cap b z = K.coreInclusion ((T.coreBoundarySphere b) y) := by
      rw [← hn]
      exact hy.symm
    obtain ⟨w, hw⟩ : ∃ w : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        DifferentialGeometry.Topology.sphereToClosedCell w = z := by
      refine ⟨(K.attaching b).symm y, ?_⟩
      have hb := K.boundary_eq b ((K.attaching b).symm y)
      have hat : K.attaching b ((K.attaching b).symm y) = y :=
        Diffeomorph.apply_symm_apply (K.attaching b) y
      rw [hat] at hb
      exact (K.cap_embedding b).isEmbedding.injective (hb.trans hcapz.symm)
    have hzc : z ∈ closure {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} := by
      rw [← hw]
      exact closedCell_mem_closure_ballInterior _
    have himg : K.cap b z ∈
        closure (K.cap b '' {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1}) :=
      (image_closure_subset_closure_image (K.cap b).continuous) (mem_image_of_mem _ hzc)
    have hsubc : K.cap b '' {w : DifferentialGeometry.Topology.ClosedCell 3 | ‖w.1‖ < 1} ⊆
        (range K.coreInclusion)ᶜ := by
      rintro _ ⟨w, hwlt, rfl⟩
      have hwlt' : ‖w.1‖ < 1 := hwlt
      rintro ⟨x, hx⟩
      have hmem : K.cap b w ∈ range K.coreInclusion ∩ range (K.cap b) :=
        ⟨⟨x, hx⟩, mem_range_self w⟩
      rw [K.core_cap_intersection b] at hmem
      obtain ⟨y', hy'⟩ := mem_range.mp hmem
      have hy'' : K.coreInclusion ((T.coreBoundarySphere b) y') = K.cap b w := by
        simpa only [ContinuousMap.comp_apply] using hy'
      obtain ⟨w', hw'⟩ : ∃ w' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          DifferentialGeometry.Topology.sphereToClosedCell w' = w := by
        refine ⟨(K.attaching b).symm y', ?_⟩
        have hb := K.boundary_eq b ((K.attaching b).symm y')
        have hat : K.attaching b ((K.attaching b).symm y') = y' :=
          Diffeomorph.apply_symm_apply (K.attaching b) y'
        rw [hat] at hb
        exact (K.cap_embedding b).isEmbedding.injective (hb.trans hy'')
      have hnorm : ‖w.1‖ = 1 := by
        rw [← hw']
        exact Topology.sphereToClosedCell_norm w'
      exact absurd hnorm (by linarith)
    have hcl := closure_mono hsubc himg
    rw [closure_compl] at hcl
    have hnint' : K.cap b z ∈ interior (range K.coreInclusion) := by
      rw [← hn]
      exact hnint
    exact hcl hnint'
  refine Set.Subset.antisymm ?_ hmain
  intro q hq
  by_contra hqT
  exact hq (hsub hqT)

theorem SmoothCutCapCompletion.every_component_meets_core_of_sphericalCappingCompletion
    {P Q D N : EventData.OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : SphericalCappingCompletion X) :
    ∀ c : ConnectedComponents Q.Carrier,
      ∃ x : (Defs.SphericalTubeSystem.ofSmoothCutCapTransition X).core, ∃ q : Q.Carrier,
        X.presentation (h.capping.coreInclusion x) = Sum.inl q ∧ ConnectedComponents.mk q = c := by
  intro c
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (X.childCoreComponent c)
  obtain ⟨y, hy, -⟩ := X.childCore_mapsTo_child c ⟨x, hx⟩
  refine ⟨x, y.1, ?_, y.2⟩
  rw [h.coreInclusion_eq x, X.presentation_eq]
  exact hy

theorem SmoothCutCapCompletion.retained_complement_of_sphericalCappingCompletion
    {P Q D N : EventData.OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : SphericalCappingCompletion X) :
    (interior {q : Q.Carrier | ∃ x : (Defs.SphericalTubeSystem.ofSmoothCutCapTransition X).core,
      X.presentation (h.capping.coreInclusion x) = Sum.inl q})ᶜ =
      {q : Q.Carrier | ∃ b, ∃ z : DifferentialGeometry.Topology.ClosedCell 3,
        X.presentation (h.capping.cap b z) = Sum.inl q} :=
  SmoothCutCapCompletion.retained_complement_of_sphericalCapping X h.capping

def SmoothCutCapCompletion.ofSphericalCappingCompletion
    {P Q D N : EventData.OrientedThreeStage.{u}} (X : SmoothCutCapTransition P Q D N)
    (h : SphericalCappingCompletion X) : SmoothCutCapCompletion X where
  toSphericalCappingCompletion := h
  every_component_meets_core :=
    SmoothCutCapCompletion.every_component_meets_core_of_sphericalCappingCompletion X h
  retained_complement :=
    SmoothCutCapCompletion.retained_complement_of_sphericalCappingCompletion X h
  presentation_positive := X.presentation_positive_toSurgery

end DifferentialGeometry.Topology.ThreeManifold.Surgery
