module

public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.ProjIcc
public import DifferentialGeometry.Topology.Manifold.BallCharts.Frontier
public import DifferentialGeometry.Topology.LocallyFinite.Frontier
public import DifferentialGeometry.Topology.OpenPartialHomeomorph.Images
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap

@[expose] public section
section cutCapTopology

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.ThreeManifold

abbrev TubeDomain := DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (-2 : ℝ) 2

theorem exists_boundaryBijection_of_boundarySliceCorrespondence
    (e : DifferentialGeometry.Topology.ClosedCell 3 → TubeDomain) (he : Continuous e)
    {b : Icc (-2 : ℝ) 2}
    (hbd : ∀ z : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, e (DifferentialGeometry.Topology.sphereToClosedCell z) = (z, b)) :
    ∃ φ : DifferentialGeometry.Topology.ClosedCell 3 → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2,
      Continuous φ ∧
        Function.Bijective (φ ∘ DifferentialGeometry.Topology.sphereToClosedCell) := by
  refine ⟨fun x => (e x).1, continuous_fst.comp he, ?_, ?_⟩
  · intro z z' h
    simp only [Function.comp_apply] at h
    rw [hbd z, hbd z'] at h
    exact h
  · intro w
    exact ⟨w, by simp only [Function.comp_apply, hbd w]⟩

structure TubeSystem (M : Type*) [TopologicalSpace M] where
  Index : Type
  finiteIndex : Fintype Index
  tube : Index → C(TubeDomain, M)
  embedding : ∀ a, Topology.IsEmbedding (tube a)
  disjoint : Pairwise fun a b => Disjoint (Set.range (tube a)) (Set.range (tube b))

attribute [instance] TubeSystem.finiteIndex

namespace TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

def removedBand (a : T.Index) : Set M :=
  T.tube a '' {z : TubeDomain | (-1 : ℝ) < z.2.1 ∧ z.2.1 < 1}

def core : Set M := (⋃ a, T.removedBand a)ᶜ

abbrev Boundary := T.Index × Bool

def boundaryLevel (b : Bool) : Icc (-2 : ℝ) 2 :=
  if b then ⟨1, by norm_num⟩ else ⟨-1, by norm_num⟩

def boundarySphere (b : T.Boundary) : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, M) :=
  (T.tube b.1).comp ⟨fun y => (y, boundaryLevel b.2), continuous_id.prodMk continuous_const⟩

theorem boundarySphere_mem_core (b : T.Boundary) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    T.boundarySphere b y ∈ T.core := by
  intro hm
  obtain ⟨a, z, hz, heq⟩ := by
    simpa only [mem_iUnion, removedBand, mem_image] using hm
  have ha : a = b.1 := by
    by_contra hne
    exact Set.disjoint_left.mp (T.disjoint hne)
      (Set.mem_range_self z) ⟨(y, boundaryLevel b.2), heq.symm⟩
  subst a
  have hcoord := congrArg (fun z : TubeDomain => (z.2 : ℝ))
    ((T.embedding b.1).injective heq)
  rcases b with ⟨b, side⟩
  cases side <;> simp [boundaryLevel] at hcoord <;> rcases hz with ⟨hlo, hhi⟩ <;> linarith

def coreBoundarySphere (b : T.Boundary) : C(DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2, T.core) :=
  ⟨fun y => ⟨T.boundarySphere b y, T.boundarySphere_mem_core b y⟩,
    (T.boundarySphere b).continuous.subtype_mk _⟩

theorem coreBoundarySphere_disjoint {M : Type*} [TopologicalSpace M]
    (T : TubeSystem M) {b b' : T.Boundary} (h : b ≠ b') :
    Disjoint (Set.range (T.coreBoundarySphere b)) (Set.range (T.coreBoundarySphere b')) := by
  rcases b with ⟨a, s⟩
  rcases b' with ⟨a', s'⟩
  rw [Set.disjoint_left]
  rintro p ⟨y, rfl⟩ ⟨y', hy'⟩
  have h' : T.boundarySphere (a', s') y' = T.boundarySphere (a, s) y :=
    congrArg (fun q : T.core => (q : M)) hy'
  by_cases ha : a = a'
  · subst ha
    have hcoord : TubeSystem.boundaryLevel s' = TubeSystem.boundaryLevel s := by
      have hinj := (T.embedding a).injective h'
      exact congrArg (fun z : TubeDomain => z.2) hinj
    cases s <;> cases s'
    · exact absurd rfl h
    · norm_num [TubeSystem.boundaryLevel] at hcoord
    · norm_num [TubeSystem.boundaryLevel] at hcoord
    · exact absurd rfl h
  · refine Set.disjoint_left.mp (T.disjoint ha)
      (Set.mem_range_self (f := T.tube a) ⟨y, TubeSystem.boundaryLevel s⟩) ?_
    exact ⟨⟨y', TubeSystem.boundaryLevel s'⟩, h'⟩

theorem coreBoundarySphere_mem_boundary {M : Type*} [TopologicalSpace M]
    (T : TubeSystem M) [ChartedSpace (EuclideanHalfSpace 3) T.core]
    (hcore : (𝓡∂ 3).boundary T.core = ⋃ b, Set.range (T.coreBoundarySphere b))
    (b : T.Boundary) (y : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) :
    T.coreBoundarySphere b y ∈ (𝓡∂ 3).boundary T.core := by
  rw [hcore]
  exact Set.mem_iUnion.mpr ⟨b, Set.mem_range_self y⟩

theorem core_eq_univ_of_isEmpty [IsEmpty T.Index] : T.core = univ := by
  simp [core]

@[reducible] protected def toAttachment :
    DifferentialGeometry.Topology.Attachment.TubeSystem M where
  Index := T.Index
  finiteIndex := T.finiteIndex
  core := T.core
  coreBoundarySphere := T.coreBoundarySphere

theorem isPreconnected_closedBand (a : T.Index) :
    IsPreconnected (T.tube a '' {q : TubeDomain | q.2.val ∈ Icc (-1 : ℝ) 1}) := by
  let : PreconnectedSpace (DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace]))
      (0 : DifferentialGeometry.Topology.Homotopy.LoopModel.ThreeSpace) 1)
  let : PreconnectedSpace (Icc (-1 : ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let j : DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 × Icc (-1 : ℝ) 1 → TubeDomain :=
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

end TubeSystem

abbrev ComponentCarrier {X : Type*} [TopologicalSpace X] (c : ConnectedComponents X) :=
  {x : X // ConnectedComponents.mk x = c}

structure Capping {M : Type*} [TopologicalSpace M] (T : TubeSystem M)
    (N : Type*) [TopologicalSpace N] where
  coreInclusion : C(T.core, N)
  coreEmbedding : Topology.IsEmbedding coreInclusion
  cap : T.Boundary → C(Topology.Manifold.ThreeBall, N)
  capEmbedding : ∀ b, Topology.IsEmbedding (cap b)
  attaching : T.Boundary → DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2 ≃ₜ DifferentialGeometry.Topology.Homotopy.LoopModel.Sphere 2
  boundary_eq : ∀ b y,
    cap b (Topology.Manifold.sphereToThreeBall y) = coreInclusion (T.coreBoundarySphere b (attaching b y))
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

protected def toAttachment : DifferentialGeometry.Topology.Attachment.Capping T.toAttachment N :=
  let e : DifferentialGeometry.Topology.ClosedCell 3 ≃ₜ Topology.Manifold.ThreeBall :=
    Homeomorph.setCongr (s := {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ 1}) (by
      ext x
      change ‖x‖ ≤ 1 ↔ dist x 0 ≤ 1
      rw [dist_zero_right])
  let f : C(DifferentialGeometry.Topology.ClosedCell 3, Topology.Manifold.ThreeBall) :=
    ⟨e, e.continuous⟩
  have hrange (b : T.Boundary) : range ⇑((K.cap b).comp f) = range ⇑(K.cap b) :=
    e.surjective.range_comp (K.cap b)
  { coreInclusion := K.coreInclusion
    coreEmbedding := K.coreEmbedding
    cap := fun b => (K.cap b).comp f
    capEmbedding := fun b => (K.capEmbedding b).comp e.isEmbedding
    attaching := K.attaching
    boundary_eq := K.boundary_eq
    exhaustive :=
      (congrArg (fun s => range ⇑K.coreInclusion ∪ s) (iUnion_congr hrange)).trans K.exhaustive
    core_cap_intersection := fun b =>
      (congrArg (fun s => range ⇑K.coreInclusion ∩ s) (hrange b)).trans
        (K.core_cap_intersection b)
    cap_disjoint := fun b b' hne =>
      (K.cap_disjoint hne).mono (hrange b).subset (hrange b').subset }

def componentEquiv [CompactSpace T.core] [LocallyConnectedSpace T.core] [T2Space N] :
    ConnectedComponents T.core ≃ ConnectedComponents N :=
  Equiv.ofBijective K.componentMap
    (DifferentialGeometry.Topology.Attachment.Capping.componentMap_bijective K.toAttachment)

theorem component_meets_core [CompactSpace T.core] [LocallyConnectedSpace T.core] [T2Space N]
    (c : ConnectedComponents N) :
    ∃ x : T.core, ConnectedComponents.mk (K.coreInclusion x) = c := by
  obtain ⟨d, hd⟩ := (DifferentialGeometry.Topology.Attachment.Capping.componentMap_bijective
    K.toAttachment).surjective c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe d
  exact ⟨x, hd⟩

end Capping

structure CutCapTopology (M Q D N : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace D] [TopologicalSpace N] where
  tubes : TubeSystem M
  capping : Capping tubes N
  presentation : N ≃ₜ Q ⊕ D
  nontrivial : Nonempty tubes.Index ∨ Nonempty D

namespace CutCapTopology

variable {M Q D N : Type*} [TopologicalSpace M] [TopologicalSpace Q]
    [TopologicalSpace D] [TopologicalSpace N] (E : CutCapTopology M Q D N)

def retainedCore : Set E.tubes.core :=
  {x | ∃ q : Q, E.presentation (E.capping.coreInclusion x) = Sum.inl q}

def cappedChild (c : ConnectedComponents Q) : ConnectedComponents N :=
  (E.presentation.symm.continuous.comp continuous_inl).connectedComponentsMap c

def childCore [CompactSpace E.tubes.core] [LocallyConnectedSpace E.tubes.core] [T2Space N]
    (c : ConnectedComponents Q) : ConnectedComponents E.tubes.core :=
  E.capping.componentEquiv.symm (E.cappedChild c)

def childParent [CompactSpace E.tubes.core] [LocallyConnectedSpace E.tubes.core] [T2Space N]
    (c : ConnectedComponents Q) : ConnectedComponents M :=
  continuous_subtype_val.connectedComponentsMap (E.childCore c)

theorem childCore_unique [CompactSpace E.tubes.core] [LocallyConnectedSpace E.tubes.core]
    [T2Space N] (c : ConnectedComponents Q) :
    ∃! d : ConnectedComponents E.tubes.core,
      E.capping.componentMap d = E.cappedChild c := by
  exact (DifferentialGeometry.Topology.Attachment.Capping.componentMap_bijective
    E.capping.toAttachment).existsUnique _

theorem childCore_subset_retainedCore [CompactSpace E.tubes.core]
    [LocallyConnectedSpace E.tubes.core] [T2Space N]
    (c : ConnectedComponents Q) {z : E.tubes.core}
    (hz : ConnectedComponents.mk z = E.childCore c) : z ∈ E.retainedCore := by
  classical
  obtain ⟨q, hq⟩ := ConnectedComponents.surjective_coe c
  have hcore : E.capping.componentMap (E.childCore c) = E.cappedChild c :=
    E.capping.componentEquiv.apply_symm_apply _
  have hx : ConnectedComponents.mk (E.capping.coreInclusion z) = E.cappedChild c := by
    rw [← hcore, ← hz]
    rfl
  have hpres : ConnectedComponents.mk (E.presentation (E.capping.coreInclusion z)) =
      ConnectedComponents.mk (Sum.inl q : Q ⊕ D) := by
    have h := congrArg E.presentation.continuous.connectedComponentsMap hx
    simpa [CutCapTopology.cappedChild, ← hq] using h
  have hmem : E.presentation (E.capping.coreInclusion z) ∈
      connectedComponent (Sum.inl q : Q ⊕ D) :=
    ConnectedComponents.coe_eq_coe'.mp hpres
  have hrange : E.presentation (E.capping.coreInclusion z) ∈ Set.range (Sum.inl : Q → Q ⊕ D) :=
    isClopen_range_inl.connectedComponent_subset (Set.mem_range_self q) hmem
  obtain ⟨q', hq'⟩ := hrange
  exact ⟨q', hq'.symm⟩
end CutCapTopology

end DifferentialGeometry.Topology.ThreeManifold
end
end cutCapTopology

set_option autoImplicit false
noncomputable section
open Set Metric
open DifferentialGeometry.Topology.Homotopy.LoopModel
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology.ThreeManifold.TubeSystem

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem isCompact_closedBand (a : T.Index) :
    IsCompact (T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) := by
  apply IsCompact.image _ (T.tube a).continuous
  apply IsClosed.isCompact
  exact (isClosed_le continuous_const continuous_snd.subtype_val).inter
    (isClosed_le continuous_snd.subtype_val continuous_const)

theorem isCompact_iUnion_closedBand :
    IsCompact (⋃ a, T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) :=
  isCompact_iUnion T.isCompact_closedBand

private theorem closedBand_eq_image_slab (a : T.Index) (e : OpenPartialHomeomorph (Sphere 2 × ℝ) M)
    (hmap : ∀ q : TubeDomain, (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1 →
      T.tube a q = e (q.1, q.2.val)) :
    T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1} =
      e '' (univ ×ˢ Icc (-1 : ℝ) 1) := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1, q.2.val), ⟨mem_univ _, hq⟩, (hmap q hq).symm⟩
  · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    refine ⟨(q, ⟨t, ?_⟩), ht, hmap _ ht⟩
    constructor <;> linarith [ht.1, ht.2]

theorem boundarySphere_mem_iUnion_closedBand (b : T.Boundary) (z : Sphere 2) :
    T.boundarySphere b z ∈ ⋃ a, T.tube a ''
      {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1} := by
  refine mem_iUnion.mpr ⟨b.1, (z, boundaryLevel b.2), ?_, rfl⟩
  cases b with
  | mk a side => cases side <;> norm_num [boundaryLevel]

theorem iUnion_closedBand_inter_core :
    (⋃ a, T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) ∩ T.core =
      ⋃ b : T.Boundary, range (T.boundarySphere b) := by
  ext x
  constructor
  · rintro ⟨hx, hxcore⟩
    obtain ⟨a, q, hq, rfl⟩ := mem_iUnion.mp hx
    have hnot : ¬ ((-1 : ℝ) < q.2.val ∧ q.2.val < 1) := by
      intro h
      exact hxcore (mem_iUnion.mpr ⟨a, q, h, rfl⟩)
    have hends : q.2.val = -1 ∨ q.2.val = 1 := by
      rcases le_or_gt q.2.val (-1) with h | h
      · exact Or.inl (le_antisymm h hq.1)
      · exact Or.inr (le_antisymm hq.2 (not_lt.mp (fun hh => hnot ⟨h,hh⟩)))
    rcases hends with h | h
    · refine mem_iUnion.mpr ⟨(a, false), q.1, ?_⟩
      apply congrArg (T.tube a)
      exact Prod.ext rfl (Subtype.ext (by simpa [boundaryLevel] using h.symm))
    · refine mem_iUnion.mpr ⟨(a, true), q.1, ?_⟩
      apply congrArg (T.tube a)
      exact Prod.ext rfl (Subtype.ext (by simpa [boundaryLevel] using h.symm))
  · intro hx
    obtain ⟨b, z, rfl⟩ := mem_iUnion.mp hx
    exact ⟨T.boundarySphere_mem_iUnion_closedBand b z, T.boundarySphere_mem_core b z⟩

variable [T2Space M]

theorem closure_interior_closedBand_of_openPartialHomeomorph (a : T.Index) (e : OpenPartialHomeomorph (Sphere 2 × ℝ) M)
    (hsource : univ ×ˢ Icc (-1 : ℝ) 1 ⊆ e.source)
    (hmap : ∀ q : TubeDomain, (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1 →
      T.tube a q = e (q.1, q.2.val)) :
    closure (interior (T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1})) =
      T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1} := by
  rw [T.closedBand_eq_image_slab a e hmap]
  apply e.closure_interior_image_of_subset_source hsource
  · rw [interior_prod_eq, interior_univ, interior_Icc, closure_prod_eq,
      closure_univ, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  · rw [← T.closedBand_eq_image_slab a e hmap]
    exact (T.isCompact_closedBand a).isClosed

theorem frontier_closedBand_of_openPartialHomeomorph (a : T.Index) (e : OpenPartialHomeomorph (Sphere 2 × ℝ) M)
    (hsource : univ ×ˢ Icc (-1 : ℝ) 1 ⊆ e.source)
    (hmap : ∀ q : TubeDomain, (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1 →
      T.tube a q = e (q.1, q.2.val)) :
    frontier (T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) =
      range (T.boundarySphere (a, false)) ∪ range (T.boundarySphere (a, true)) := by
  have hc : IsClosed (e '' (univ ×ˢ Icc (-1 : ℝ) 1)) := by
    rw [← T.closedBand_eq_image_slab a e hmap]
    exact (T.isCompact_closedBand a).isClosed
  have hf := e.image_frontier_of_subset_source hsource (isClosed_univ.prod isClosed_Icc) hc
  rw [frontier_univ_prod_eq, frontier_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hf
  rw [T.closedBand_eq_image_slab a e hmap, ← hf]
  have heq (q : Sphere 2) (b : Bool) :
      T.boundarySphere (a, b) q = e (q, (boundaryLevel b).val) := by
    apply hmap
    cases b <;> norm_num [boundaryLevel]
  ext y
  constructor
  · rintro ⟨⟨q, t⟩, ⟨_, ht⟩, rfl⟩
    rcases ht with rfl | rfl
    · exact Or.inl ⟨q, heq q false⟩
    · exact Or.inr ⟨q, heq q true⟩
  · rintro (⟨q, rfl⟩ | ⟨q, rfl⟩)
    · exact ⟨(q, -1), ⟨mem_univ _, Or.inl rfl⟩, (heq q false).symm⟩
    · exact ⟨(q, 1), ⟨mem_univ _, Or.inr rfl⟩, (heq q true).symm⟩

theorem closure_interior_iUnion_closedBand_of_openPartialHomeomorph
    (e : T.Index → OpenPartialHomeomorph (Sphere 2 × ℝ) M)
    (hsource : ∀ a, univ ×ˢ Icc (-1 : ℝ) 1 ⊆ (e a).source)
    (hmap : ∀ a (q : TubeDomain), (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1 →
      T.tube a q = e a (q.1, q.2.val)) :
    closure (interior (⋃ a, T.tube a ''
      {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1})) =
      ⋃ a, T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1} :=
  T.isCompact_iUnion_closedBand.isClosed.closure_interior_iUnion
    (fun a => T.closure_interior_closedBand_of_openPartialHomeomorph a (e a) (hsource a) (hmap a))

theorem frontier_iUnion_closedBand_of_openPartialHomeomorph
    (e : T.Index → OpenPartialHomeomorph (Sphere 2 × ℝ) M)
    (hsource : ∀ a, univ ×ˢ Icc (-1 : ℝ) 1 ⊆ (e a).source)
    (hmap : ∀ a (q : TubeDomain), (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1 →
      T.tube a q = e a (q.1, q.2.val)) :
    frontier (⋃ a, T.tube a '' {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}) =
      ⋃ b : T.Boundary, range (T.boundarySphere b) := by
  let K : T.Index → Set M := fun a => T.tube a ''
    {q : TubeDomain | (-1 : ℝ) ≤ q.2.val ∧ q.2.val ≤ 1}
  have hc (a : T.Index) : IsClosed (K a) := (T.isCompact_closedBand a).isClosed
  have hd : Pairwise (fun a b => Disjoint (closure (K a)) (closure (K b))) := by
    intro a b hab
    rw [(hc a).closure_eq, (hc b).closure_eq]
    exact (T.disjoint hab).mono (image_subset_range _ _) (image_subset_range _ _)
  change frontier (⋃ a, K a) = _
  rw [(locallyFinite_of_finite K).frontier_iUnion_of_disjoint_closure hd]
  have hf (a : T.Index) : frontier (K a) =
      range (T.boundarySphere (a, false)) ∪ range (T.boundarySphere (a, true)) :=
    T.frontier_closedBand_of_openPartialHomeomorph a (e a) (hsource a) (hmap a)
  simp only [hf]
  ext y
  constructor
  · intro hy
    obtain ⟨a, ha⟩ := mem_iUnion.mp hy
    rcases ha with ha | ha
    · exact mem_iUnion.mpr ⟨(a, false), ha⟩
    · exact mem_iUnion.mpr ⟨(a, true), ha⟩
  · intro hy
    obtain ⟨⟨a, b⟩, ha⟩ := mem_iUnion.mp hy
    apply mem_iUnion.mpr
    cases b
    · exact ⟨a, Or.inl ha⟩
    · exact ⟨a, Or.inr ha⟩

omit [T2Space M] in
theorem boundarySphere_eq_iff (b c : T.Boundary) (z w : Sphere 2) :
    T.boundarySphere b z = T.boundarySphere c w ↔ b = c ∧ z = w := by
  constructor
  · intro h
    have hi : b.1 = c.1 := by
      by_contra hn
      exact (disjoint_left.mp (T.disjoint hn))
        (mem_range_self (z,boundaryLevel b.2)) ⟨(w,boundaryLevel c.2),h.symm⟩
    have he : T.tube c.1 (z,boundaryLevel b.2) = T.tube c.1 (w,boundaryLevel c.2) := by
      change T.tube b.1 (z,boundaryLevel b.2) = _ at h
      rwa [hi] at h
    have hzw := (T.embedding c.1).injective he
    have ht := congrArg (fun p : TubeDomain => p.2.val) hzw
    have hs : b.2 = c.2 := by
      cases hb : b.2 <;> cases hc : c.2
      · rfl
      · norm_num [boundaryLevel,hb,hc] at ht
      · norm_num [boundaryLevel,hb,hc] at ht
      · rfl
    exact ⟨Prod.ext hi hs,congrArg Prod.fst hzw⟩
  · rintro ⟨rfl,rfl⟩
    rfl

omit [T2Space M] in
theorem pairwise_disjoint_range_boundarySphere :
    Pairwise (fun b c : T.Boundary => Disjoint (range (T.boundarySphere b))
      (range (T.boundarySphere c))) := by
  intro b c hbc
  rw [disjoint_left]
  rintro x ⟨z,hz⟩ ⟨w,hw⟩
  exact hbc ((T.boundarySphere_eq_iff b c z w).mp (hz.trans hw.symm)).1

section

variable {M : Type*} [TopologicalSpace M] (T : TubeSystem M)

theorem boundarySphere_mem_closure_removedBand (b : T.Boundary) (q : Sphere 2) :
    T.boundarySphere b q ∈ closure (T.removedBand b.1) := by
  let f : ℝ → M := fun t => T.tube b.1 (q, Set.projIcc (-2 : ℝ) 2 (by norm_num) t)
  have hf : Continuous f := (T.tube b.1).continuous.comp
    (continuous_const.prodMk continuous_projIcc)
  have hlevel : (boundaryLevel b.2).val ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    cases b with
    | mk a side => cases side <;> norm_num [boundaryLevel]
  have himage : f '' Ioo (-1 : ℝ) 1 ⊆ T.removedBand b.1 := by
    rintro y ⟨t, ht, rfl⟩
    have ht2 : t ∈ Icc (-2 : ℝ) 2 := by constructor <;> linarith [ht.1, ht.2]
    refine ⟨(q, Set.projIcc (-2 : ℝ) 2 (by norm_num) t), ?_, rfl⟩
    change -1 < (Set.projIcc (-2 : ℝ) 2 (by norm_num) t).val ∧
      (Set.projIcc (-2 : ℝ) 2 (by norm_num) t).val < 1
    rw [Set.projIcc_of_mem (by norm_num : (-2 : ℝ) ≤ 2) ht2]
    exact ht
  have hh := closure_mono himage (mem_closure_image hf.continuousAt hlevel)
  have heq : f (boundaryLevel b.2).val = T.boundarySphere b q := by
    dsimp [f]
    rw [Set.projIcc_of_mem (by norm_num : (-2 : ℝ) ≤ 2) (boundaryLevel b.2).property]
    rfl
  exact heq ▸ hh

theorem eq_of_boundarySphere_mem_of_frontier_eq
    {K : Set M} (hcore : K ⊆ T.core) (b : T.Boundary)
    (hfront : frontier K = range (T.boundarySphere b))
    {b' : T.Boundary} {q : Sphere 2} (hq : T.boundarySphere b' q ∈ K) : b' = b := by
  have hnot : T.boundarySphere b' q ∉ interior K := by
    intro hint
    have hh := T.boundarySphere_mem_closure_removedBand b' q
    have hn := (mem_closure_iff_nhds.mp hh) (interior K)
      (isOpen_interior.mem_nhds hint)
    obtain ⟨y, hyint, hyband⟩ := hn
    exact hcore (interior_subset hyint) (mem_iUnion.mpr ⟨b'.1, hyband⟩)
  have hf : T.boundarySphere b' q ∈ frontier K := (mem_frontier_iff_notMem_interior hq).mpr hnot
  obtain ⟨z, hz⟩ := hfront ▸ hf
  have hidx : b'.1 = b.1 := by
    by_contra hne
    exact (disjoint_left.mp (T.disjoint hne))
      (mem_range_self (q, boundaryLevel b'.2)) ⟨(z, boundaryLevel b.2), hz⟩
  apply Prod.ext hidx
  have he : T.tube b.1 (q, boundaryLevel b'.2) = T.tube b.1 (z, boundaryLevel b.2) := by
    have hh : T.tube b.1 (z, boundaryLevel b.2) = T.tube b'.1 (q, boundaryLevel b'.2) := hz
    rw [hidx] at hh
    exact hh.symm
  have hcoord := congrArg (fun p : TubeDomain => p.2.val) ((T.embedding b.1).injective he)
  revert hcoord
  cases hb' : b'.2 <;> cases hb : b.2
  · intro _; rfl
  · norm_num [boundaryLevel]
  · norm_num [boundaryLevel]
  · intro _; rfl

theorem closedBand_subset_connectedComponent_of_cylinder
    (b : T.Boundary) (R : Sphere 2 × ℝ → M)
    (hR : ContinuousOn R (univ ×ˢ Icc (0 : ℝ) 1))
    (hRzero : ∀ q : Sphere 2, R (q,0) = T.boundarySphere b q)
    (q : Sphere 2) :
    T.tube b.1 '' {p : TubeDomain | p.2.val ∈ Icc (-1 : ℝ) 1} ⊆
      connectedComponent (R (q,1)) := by
  let _ : PreconnectedSpace (Sphere 2) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank (by simp [ThreeSpace]))
      (0 : ThreeSpace) 1)
  have hconn : IsPreconnected (R '' (univ ×ˢ Icc (0 : ℝ) 1)) :=
    (isPreconnected_univ.prod isPreconnected_Icc).image R hR
  have hR0 : R (q,0) ∈ R '' (univ ×ˢ Icc (0 : ℝ) 1) :=
    ⟨(q,0),⟨mem_univ _,by norm_num⟩,rfl⟩
  have hR1 : R (q,1) ∈ R '' (univ ×ˢ Icc (0 : ℝ) 1) :=
    ⟨(q,1),⟨mem_univ _,by norm_num⟩,rfl⟩
  have h01 : T.boundarySphere b q ∈ connectedComponent (R (q,1)) :=
    hRzero q ▸ hconn.subset_connectedComponent hR1 hR0
  have hqband : T.boundarySphere b q ∈
      T.tube b.1 '' {p : TubeDomain | p.2.val ∈ Icc (-1 : ℝ) 1} := by
    refine ⟨(q,boundaryLevel b.2),?_,rfl⟩
    cases b.2 <;> norm_num [boundaryLevel]
  intro y hy
  have hy0 := (T.isPreconnected_closedBand b.1).subset_connectedComponent hqband hy
  rwa [← connectedComponent_eq h01] at hy0

end

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M] [T2Space M] (T : TubeSystem M)

private theorem frontier_punctured_subset {Ω : Set M}
    (s : Finset T.Boundary) (B : T.Boundary → PartialDiffeomorph (𝓡 3) (𝓡 3) ThreeSpace M ∞)
    (hB : ∀ b ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (B b).source) :
    frontier (Ω \ ⋃ b ∈ s, B b '' ball (0 : ThreeSpace) 1) ⊆
      frontier Ω ∪ ⋃ b ∈ s, B b '' sphere (0 : ThreeSpace) 1 :=
  DifferentialGeometry.Topology.frontier_sdiff_iUnion_image_ball_subset Ω B s hB

theorem boundary_incidence_of_finite_ball_complement_component
    {Ω : Set M} (hΩ : IsClosed Ω) (outer : T.Boundary)
    (hfront : frontier Ω = range (T.boundarySphere outer))
    (s : Finset T.Boundary) (B : T.Boundary → PartialDiffeomorph (𝓡 3) (𝓡 3) ThreeSpace M ∞)
    (hB : ∀ b ∈ s, closedBall (0 : ThreeSpace) 1 ⊆ (B b).source)
    (hinside : ∀ b ∈ s, B b '' closedBall (0 : ThreeSpace) 1 ⊆ interior Ω)
    (hdis : (s : Set T.Boundary).Pairwise (fun b c =>
      Disjoint (B b '' closedBall (0 : ThreeSpace) 1) (B c '' closedBall (0 : ThreeSpace) 1)))
    (hsphere : ∀ b ∈ s, B b '' sphere (0 : ThreeSpace) 1 = range (T.boundarySphere b))
    (x : T.core)
    (hcomponent : Ω \ ⋃ b ∈ s, B b '' ball (0 : ThreeSpace) 1 =
      (Subtype.val : T.core → M) '' connectedComponent x) :
    (∀ b : T.Boundary, b = outer ∨ b ∈ s →
      ∀ q : Sphere 2, T.coreBoundarySphere b q ∈ connectedComponent x) ∧
    (∀ b : T.Boundary, (∃ q : Sphere 2, T.coreBoundarySphere b q ∈ connectedComponent x) →
      b = outer ∨ b ∈ s) := by
  classical
  let K := Ω \ ⋃ b ∈ s, B b '' ball (0 : ThreeSpace) 1
  have hcomp : K = (Subtype.val : T.core → M) '' connectedComponent x := hcomponent
  have hKcore : K ⊆ T.core := by
    intro y hy
    obtain ⟨z,_,hz⟩ := hcomp ▸ hy
    exact hz ▸ z.property
  have hKmem {y : T.core} (hy : y.val ∈ K) : y ∈ connectedComponent x := by
    obtain ⟨z,hz,hzy⟩ := hcomp ▸ hy
    exact (Subtype.ext hzy : z = y) ▸ hz
  constructor
  · intro b hb q
    apply hKmem
    rcases hb with hbo | hb
    · subst b
      have hqf : T.boundarySphere outer q ∈ frontier Ω := hfront.symm ▸ mem_range_self q
      refine ⟨hΩ.frontier_subset hqf,?_⟩
      intro hyU
      obtain ⟨c,hc,hy⟩ := mem_iUnion₂.mp hyU
      exact hqf.2 (hinside c hc (image_mono ball_subset_closedBall hy))
    · have hqs : T.boundarySphere b q ∈ B b '' sphere (0 : ThreeSpace) 1 :=
        (hsphere b hb).symm ▸ mem_range_self q
      refine ⟨interior_subset (hinside b hb (image_mono sphere_subset_closedBall hqs)),?_⟩
      intro hqU
      obtain ⟨c,hc,z,hz,hzq⟩ := mem_iUnion₂.mp hqU
      by_cases hbc : b = c
      · subst c
        obtain ⟨w,hw,hwq⟩ := hqs
        have he := (B b).injOn (hB b hb (ball_subset_closedBall hz))
          (hB b hb (sphere_subset_closedBall hw)) (hzq.trans hwq.symm)
        exact (mem_ball_zero_iff.mp (he ▸ hz)).ne (mem_sphere_zero_iff_norm.mp hw)
      · exact disjoint_left.mp (hdis hb hc hbc) (image_mono sphere_subset_closedBall hqs)
          ⟨z,ball_subset_closedBall hz,hzq⟩
  · intro b hb
    obtain ⟨q,hq⟩ := hb
    have hqK : T.boundarySphere b q ∈ K := hcomp.symm ▸ mem_image_of_mem Subtype.val hq
    have hn : T.boundarySphere b q ∉ interior K := by
      intro hi
      have hm := (mem_closure_iff_nhds.mp (T.boundarySphere_mem_closure_removedBand b q))
        (interior K) (isOpen_interior.mem_nhds hi)
      obtain ⟨y,hy,hyband⟩ := hm
      exact hKcore (interior_subset hy) (mem_iUnion.mpr ⟨b.1,hyband⟩)
    have hf : T.boundarySphere b q ∈ frontier K := (mem_frontier_iff_notMem_interior hqK).mpr hn
    rcases frontier_punctured_subset T s B hB hf with ho | hi
    · obtain ⟨z,hz⟩ := hfront ▸ ho
      exact Or.inl ((T.boundarySphere_eq_iff b outer q z).mp hz.symm).1
    · obtain ⟨c,hc,hq'⟩ := mem_iUnion₂.mp hi
      obtain ⟨z,hz⟩ := hsphere c hc ▸ hq'
      have he : b = c := ((T.boundarySphere_eq_iff b c q z).mp hz.symm).1
      exact Or.inr (he.symm ▸ hc)

end

end DifferentialGeometry.Topology.ThreeManifold.TubeSystem
