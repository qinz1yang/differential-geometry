module

public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Geometry.Manifold.Diffeomorph
public import DifferentialGeometry.Topology.Manifold.ClosedThreeBall
public import DifferentialGeometry.Topology.Attachment.CappingComponents
public import DifferentialGeometry.Topology.ThreeManifold.CutCap

@[expose] public section

noncomputable section

open Set Function Relation
open scoped Manifold ContDiff

namespace DifferentialGeometry.RicciFlow.Surgery.Topology

abbrev TubeDomain := Sphere 2 × Icc (-2 : ℝ) 2

theorem exists_boundaryBijection_of_boundarySliceCorrespondence
    (e : DifferentialGeometry.Topology.ClosedCell 3 → TubeDomain) (he : Continuous e)
    {b : Icc (-2 : ℝ) 2}
    (hbd : ∀ z : Sphere 2, e (DifferentialGeometry.Topology.sphereToClosedCell z) = (z, b)) :
    ∃ φ : DifferentialGeometry.Topology.ClosedCell 3 → Sphere 2,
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

def boundarySphere (b : T.Boundary) : C(Sphere 2, M) :=
  (T.tube b.1).comp ⟨fun y => (y, boundaryLevel b.2), continuous_id.prodMk continuous_const⟩

theorem boundarySphere_mem_core (b : T.Boundary) (y : Sphere 2) :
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

def coreBoundarySphere (b : T.Boundary) : C(Sphere 2, T.core) :=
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
    (b : T.Boundary) (y : Sphere 2) :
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

end TubeSystem

abbrev ComponentCarrier {X : Type*} [TopologicalSpace X] (c : ConnectedComponents X) :=
  {x : X // ConnectedComponents.mk x = c}

structure Capping {M : Type*} [TopologicalSpace M] (T : TubeSystem M)
    (N : Type*) [TopologicalSpace N] where
  coreInclusion : C(T.core, N)
  coreEmbedding : Topology.IsEmbedding coreInclusion
  cap : T.Boundary → C(Topology.Manifold.ThreeBall, N)
  capEmbedding : ∀ b, Topology.IsEmbedding (cap b)
  attaching : T.Boundary → Sphere 2 ≃ₜ Sphere 2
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
    Homeomorph.setCongr (by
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

end DifferentialGeometry.RicciFlow.Surgery.Topology
