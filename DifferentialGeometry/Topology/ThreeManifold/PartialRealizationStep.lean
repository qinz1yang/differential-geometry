module

public import DifferentialGeometry.Geometry.Boundary.Model.EuclideanHalfSpace
public import DifferentialGeometry.Topology.Connected.Sigma
public import DifferentialGeometry.Topology.Manifold.DisjointUnion
public import DifferentialGeometry.Topology.Manifold.SmoothEmbeddingCompositionBoundarySource
public import DifferentialGeometry.Topology.ThreeManifold.PartialRealizationAnalytic
public import DifferentialGeometry.Topology.ThreeManifold.PoincareStandardComponentwise

@[expose] public section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology

universe u

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

def vertexBlock (S : Finset G.Edge) (v : G.Vertex) : Finset G.Vertex := by
  classical
  exact Finset.univ.filter fun v' => (G.processedGraph S).Reachable v v'

def vertexBlockList (S : Finset G.Edge) (v : G.Vertex) :
    List (ConnectedClosedOrientedManifold.{u} 3) :=
  (G.vertexBlock S v).toList.map G.vertexManifold

theorem vertexBlockList_eq (S : Finset G.Edge) (v : G.Vertex) :
    G.vertexBlockList S v = (G.vertexBlock S v).toList.map G.vertexManifold := rfl

theorem mem_vertexBlock (S : Finset G.Edge) (v v' : G.Vertex) :
    v' ∈ G.vertexBlock S v ↔ (G.processedGraph S).Reachable v v' := by
  classical
  simp only [vertexBlock, Finset.mem_filter, Finset.mem_univ, true_and]

theorem vertexBlock_eq_univ_of_preconnected (S : Finset G.Edge) (v : G.Vertex)
    (h : (G.processedGraph S).Preconnected) : G.vertexBlock S v = Finset.univ := by
  ext v'
  rw [mem_vertexBlock]
  exact ⟨fun _ => Finset.mem_univ v', fun _ => h v v'⟩

theorem vertexBlockList_eq_univ_toList_of_preconnected (S : Finset G.Edge) (v : G.Vertex)
    (h : (G.processedGraph S).Preconnected) :
    G.vertexBlockList S v =
      (Finset.univ : Finset G.Vertex).toList.map G.vertexManifold := by
  rw [vertexBlockList, vertexBlock_eq_univ_of_preconnected G S v h]

theorem vertexBlock_empty (v : G.Vertex) : G.vertexBlock ∅ v = {v} := by
  ext v'
  rw [mem_vertexBlock, show G.processedGraph ∅ = (⊥ : SimpleGraph G.Vertex) from
    Finset.sup_empty, SimpleGraph.reachable_bot, Finset.mem_singleton]
  exact eq_comm

theorem vertexBlockList_empty (v : G.Vertex) :
    G.vertexBlockList ∅ v = [G.vertexManifold v] := by
  rw [vertexBlockList, vertexBlock_empty, Finset.toList_singleton, List.map_cons, List.map_nil]

theorem vertexBlock_insert_of_reachable (S : Finset G.Edge) (e : G.Edge)
    (h : (G.processedGraph S).Reachable (G.source e) (G.target e)) (v : G.Vertex) :
    G.vertexBlock (insert e S) v = G.vertexBlock S v := by
  ext v'
  rw [mem_vertexBlock, mem_vertexBlock, G.processedGraph_reachable_insert]
  constructor
  · rintro (h' | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact h'
    · exact h₁.trans (h.trans h₂.symm)
    · exact h₁.trans (h.symm.trans h₂.symm)
  · exact fun h' => Or.inl h'

theorem vertexBlockList_insert_of_reachable (S : Finset G.Edge) (e : G.Edge)
    (h : (G.processedGraph S).Reachable (G.source e) (G.target e)) (v : G.Vertex) :
    G.vertexBlockList (insert e S) v = G.vertexBlockList S v := by
  rw [vertexBlockList, vertexBlockList, vertexBlock_insert_of_reachable G S e h v]

theorem vertexBlock_insert_of_not_reachable [DecidableEq G.Vertex] (S : Finset G.Edge)
    (e : G.Edge) (h : ¬ (G.processedGraph S).Reachable (G.source e) (G.target e)) :
    G.vertexBlock (insert e S) (G.source e) =
      G.vertexBlock S (G.source e) ∪ G.vertexBlock S (G.target e) := by
  ext v'
  rw [mem_vertexBlock, Finset.mem_union, mem_vertexBlock, mem_vertexBlock,
    G.processedGraph_reachable_insert]
  constructor
  · rintro (h' | ⟨-, h₂⟩ | ⟨h₁, h₂⟩)
    · exact Or.inl h'
    · exact Or.inr h₂.symm
    · exact absurd h₁ h
  · rintro (h' | h')
    · exact Or.inl h'
    · exact Or.inr (Or.inl ⟨SimpleGraph.Reachable.refl _, h'.symm⟩)

theorem disjoint_vertexBlock_of_not_reachable (S : Finset G.Edge) (e : G.Edge)
    (h : ¬ (G.processedGraph S).Reachable (G.source e) (G.target e)) :
    Disjoint (G.vertexBlock S (G.source e)) (G.vertexBlock S (G.target e)) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  exact h (((mem_vertexBlock G S (G.source e) v).mp hv).trans
    (((mem_vertexBlock G S (G.target e) v).mp hv').symm))

theorem vertexBlockList_insert_of_not_reachable (S : Finset G.Edge) (e : G.Edge)
    (h : ¬ (G.processedGraph S).Reachable (G.source e) (G.target e)) :
    List.Perm (G.vertexBlockList (insert e S) (G.source e))
      (G.vertexBlockList S (G.source e) ++ G.vertexBlockList S (G.target e)) := by
  classical
  have huni : G.vertexBlock (insert e S) (G.source e) =
      G.vertexBlock S (G.source e) ∪ G.vertexBlock S (G.target e) :=
    vertexBlock_insert_of_not_reachable G S e h
  have hperm : List.Perm
      ((G.vertexBlock S (G.source e) ∪ G.vertexBlock S (G.target e)).toList)
      ((G.vertexBlock S (G.source e)).toList ++ (G.vertexBlock S (G.target e)).toList) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ?_).mpr fun a => ?_
    · refine List.Nodup.append (Finset.nodup_toList _) (Finset.nodup_toList _) ?_
      rw [List.disjoint_left]
      intro a ha ha'
      exact (Finset.disjoint_left.mp
        (disjoint_vertexBlock_of_not_reachable G S e h)) (Finset.mem_toList.mp ha)
        (Finset.mem_toList.mp ha')
    · simp only [Finset.mem_toList, Finset.mem_union, List.mem_append]
  rw [vertexBlockList, huni, vertexBlockList, vertexBlockList]
  simpa using hperm.map G.vertexManifold

theorem removedBallSet_eq_empty_of_not_endpoint (S : Finset G.Edge) (v : G.Vertex)
    (h : ∀ (e : G.Edge) (b : Bool), G.endpoint e b ≠ v) : G.removedBallSet S v = ∅ := by
  ext x
  constructor
  · rintro ⟨e, -, b, hv, -⟩
    exact (h e b) hv
  · intro hx
    exact (Set.notMem_empty x hx).elim

theorem removedBallSet_empty (v : G.Vertex) : G.removedBallSet ∅ v = ∅ := by
  ext x
  constructor
  · rintro ⟨e, he, -, -, -⟩
    exact (Finset.notMem_empty e he).elim
  · intro hx
    exact (Set.notMem_empty x hx).elim

theorem nonempty_puncturedCarrier (S : Finset G.Edge) (v : G.Vertex) :
    Nonempty (G.puncturedCarrier S v) := by
  classical
  by_cases h : ∃ (e : G.Edge) (b : Bool), G.endpoint e b = v
  · obtain ⟨e, b, hv⟩ := h
    exact ⟨hv ▸ G.flagBoundaryPoint S e b sphereBasePoint⟩
  · refine ⟨⟨Classical.choice (inferInstance : Nonempty (G.vertexManifold v).Carrier), ?_⟩⟩
    rw [removedBallSet_eq_empty_of_not_endpoint G S v fun e b hv => h ⟨e, b, hv⟩]
    exact Set.notMem_empty _

end MarkedManifoldGraph

namespace PartialRealization

variable {G : MarkedManifoldGraph.{u}} {S : Finset G.Edge}

theorem preconnectedSpace_of_isConnectedSumPresentable (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3))
    (h : P.IsConnectedSumPresentable Z Vlist) : PreconnectedSpace P.realization.Carrier := by
  obtain ⟨b, ⟨ρ⟩⟩ := h
  have hcs : ConnectedSpace P.realization.Carrier :=
    (ρ.1.toHomeomorph.connectedSpace_iff).mpr inferInstance
  exact hcs.toPreconnectedSpace

theorem not_isPartialInvariant_of_not_reachable (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{u} 3)) {v v' : G.Vertex}
    (hv : ¬ (G.processedGraph S).Reachable v v')
    (y : G.puncturedCarrier S v) (y' : G.puncturedCarrier S v') :
    ¬ P.IsPartialInvariant Z Vlist := by
  rintro ⟨hpres, hcorr⟩
  have := preconnectedSpace_of_isConnectedSumPresentable P Z Vlist hpres
  exact hv ((hcorr v v' y y').mp (Subsingleton.elim _ _))

def HasBlockPresentation (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  ∃ b : G.Vertex → ℕ,
    (∀ v v' : G.Vertex, (G.processedGraph S).Reachable v v' → b v = b v') ∧
    ∀ (v : G.Vertex) (y : G.puncturedCarrier S v),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
        (P.realization.component
          (ConnectedComponents.mk (P.vertexPiece v y))).toClosedOrientedManifold
        (finiteConnectedSum
          (G.vertexBlockList S v ++ List.replicate (b v) Z)).toClosedOrientedManifold)

def CylinderComponentCovering (P : PartialRealization G S) : Prop :=
  ∀ x : P.realization.Carrier, ∃ (v : G.Vertex) (y : G.puncturedCarrier S v),
    ConnectedComponents.mk x = ConnectedComponents.mk (P.vertexPiece v y)

def IsBlockInvariant (P : PartialRealization G S)
    (Z : ConnectedClosedOrientedManifold.{u} 3) : Prop :=
  P.componentCorrespondence ∧ P.HasBlockPresentation Z ∧ P.CylinderComponentCovering

end PartialRealization

structure BlockStepLaw (G : MarkedManifoldGraph.{u})
    (Z : ConnectedClosedOrientedManifold.{u} 3) : Prop where
  initial : ∃ P : PartialRealization G ∅, P.IsBlockInvariant Z
  step : ∀ (S : Finset G.Edge) (P : PartialRealization G S) (e : G.Edge), e ∉ S →
    P.IsBlockInvariant Z → ∃ P' : PartialRealization G (insert e S), P'.IsBlockInvariant Z

theorem exists_blockInvariant_of_stepLaw {G : MarkedManifoldGraph.{u}}
    {Z : ConnectedClosedOrientedManifold.{u} 3} (h : BlockStepLaw G Z)
    (S : Finset G.Edge) : ∃ P : PartialRealization G S, P.IsBlockInvariant Z := by
  induction S using Finset.induction_on with
  | empty => exact h.initial
  | insert e S he ih =>
    obtain ⟨P, hP⟩ := ih
    exact h.step S P e he hP

theorem exists_connectedSumPresentation_of_blockStepLaw {G : MarkedManifoldGraph.{u}}
    {Z : ConnectedClosedOrientedManifold.{u} 3} (h : BlockStepLaw G Z) (v₀ : G.Vertex)
    (hconn : (G.processedGraph Finset.univ).Preconnected) :
    ∃ (P : PartialRealization G Finset.univ) (b : ℕ),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
        (finiteConnectedSum ((Finset.univ : Finset G.Vertex).toList.map G.vertexManifold ++
          List.replicate b Z)).toClosedOrientedManifold) := by
  obtain ⟨P, hcorr, hpres, hland⟩ := exists_blockInvariant_of_stepLaw h Finset.univ
  obtain ⟨b, -, hb⟩ := hpres
  have hpre : PreconnectedSpace P.realization.Carrier := by
    rw [preconnectedSpace_iff_connectedComponent]
    intro x
    rw [eq_univ_iff_forall]
    intro z
    rw [← ConnectedComponents.coe_eq_coe']
    obtain ⟨v, y, hv⟩ := hland x
    obtain ⟨v', y', hv'⟩ := hland z
    rw [hv', hv]
    exact ((hcorr v v' y y').mpr (hconn v v')).symm
  have hbl :=
    MarkedManifoldGraph.vertexBlockList_eq_univ_toList_of_preconnected G Finset.univ v₀ hconn
  obtain ⟨y₀⟩ := MarkedManifoldGraph.nonempty_puncturedCarrier G Finset.univ v₀
  obtain ⟨ρ⟩ := hb v₀ y₀
  rw [hbl] at ρ
  exact ⟨P, b v₀, ⟨(ClosedOrientedManifold.componentOrientedDiffeomorph P.realization
    (ConnectedComponents.mk (P.vertexPiece v₀ y₀))).symm.trans ρ⟩⟩

theorem orientedDiffeomorph_connectedSum_finiteConnectedSum_append
    (L K : List (ConnectedClosedOrientedManifold.{u} 3)) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum (finiteConnectedSum L) (finiteConnectedSum K)).toClosedOrientedManifold
      (finiteConnectedSum (L ++ K)).toClosedOrientedManifold) :=
  (finiteConnectedSum_append_orientedDiffeomorph L K).elim fun e => ⟨e.symm⟩

theorem orientedDiffeomorph_finiteConnectedSum_append_replicate
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (Z : ConnectedClosedOrientedManifold.{u} 3) (b b' : ℕ) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (finiteConnectedSum (L ++ List.replicate (b + b') Z)).toClosedOrientedManifold
      (connectedSum (finiteConnectedSum (L ++ List.replicate b Z))
        (finiteConnectedSum (List.replicate b' Z))).toClosedOrientedManifold) := by
  rw [List.replicate_add, ← List.append_assoc]
  exact finiteConnectedSum_append_orientedDiffeomorph (L ++ List.replicate b Z) (List.replicate b' Z)

theorem orientedDiffeomorph_connectedSum_finiteConnectedSum_replicate_succ
    (L : List (ConnectedClosedOrientedManifold.{u} 3))
    (Z : ConnectedClosedOrientedManifold.{u} 3) (b : ℕ) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum (finiteConnectedSum (L ++ List.replicate b Z)) Z).toClosedOrientedManifold
      (finiteConnectedSum (L ++ List.replicate (b + 1) Z)).toClosedOrientedManifold) := by
  rw [List.replicate_succ', ← List.append_assoc]
  obtain ⟨e⟩ := finiteConnectedSum_append_orientedDiffeomorph (L ++ List.replicate b Z) [Z]
  exact ⟨by simpa only [finiteConnectedSum_singleton] using e.symm⟩

theorem perm_append_comm_blocks (L L' : List (ConnectedClosedOrientedManifold.{u} 3))
    (Z : ConnectedClosedOrientedManifold.{u} 3) (b b' : ℕ) :
    List.Perm ((L ++ List.replicate b Z) ++ (L' ++ List.replicate b' Z))
      ((L ++ L') ++ List.replicate (b + b') Z) := by
  rw [List.replicate_add, List.append_assoc, List.append_assoc]
  exact List.Perm.append_left L
    (List.perm_append_comm_assoc (List.replicate b Z) L' (List.replicate b' Z))

theorem orientedDiffeomorph_connectedSum_finiteConnectedSum_merge
    (L L' : List (ConnectedClosedOrientedManifold.{u} 3))
    (Z : ConnectedClosedOrientedManifold.{u} 3) (b b' : ℕ) :
    Nonempty (ClosedOrientedManifold.OrientedDiffeomorph
      (connectedSum (finiteConnectedSum (L ++ List.replicate b Z))
        (finiteConnectedSum (L' ++ List.replicate b' Z))).toClosedOrientedManifold
      (finiteConnectedSum ((L ++ L') ++ List.replicate (b + b') Z)).toClosedOrientedManifold) :=
  (finiteConnectedSum_append_orientedDiffeomorph (L ++ List.replicate b Z) (L' ++ List.replicate b' Z)).elim
    fun e => (finiteConnectedSum_perm
      (perm_append_comm_blocks L L' Z b b')).elim fun f => ⟨e.symm.trans f⟩

namespace MarkedManifoldGraph

theorem oneVertexBlockStepLaw (N : ConnectedClosedOrientedManifold.{u} 3)
    (Z : ConnectedClosedOrientedManifold.{u} 3) : BlockStepLaw (oneVertex N) Z where
  initial := ⟨PartialRealization.oneVertexEmpty N,
    PartialRealization.componentCorrespondence_oneVertexEmpty N,
    ⟨fun _ => 0, fun _ _ _ => rfl, fun v y => by
      rw [vertexBlockList_empty, List.replicate_zero, List.append_nil,
        finiteConnectedSum_singleton]
      exact ⟨ClosedOrientedManifold.componentOrientedDiffeomorph N.toClosedOrientedManifold
        (ConnectedComponents.mk ((PartialRealization.oneVertexEmpty N).vertexPiece v y))⟩⟩,
    fun x => ⟨PUnit.unit,
      ⟨x, by rw [removedBallSet_empty]; exact Set.notMem_empty x⟩, rfl⟩⟩
  step := fun _ _ e _ _ => PEmpty.elim e

theorem exists_connectedSumPresentation_oneVertex_of_blockStepLaw
    (N : ConnectedClosedOrientedManifold.{u} 3)
    (Z : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ (P : PartialRealization (oneVertex N) Finset.univ) (b : ℕ),
      Nonempty (ClosedOrientedManifold.OrientedDiffeomorph P.realization
        (finiteConnectedSum ((Finset.univ : Finset PUnit).toList.map (oneVertex N).vertexManifold ++
          List.replicate b Z)).toClosedOrientedManifold) :=
  exists_connectedSumPresentation_of_blockStepLaw (oneVertexBlockStepLaw N Z) PUnit.unit
    (fun _ _ => SimpleGraph.Reachable.of_subsingleton)

abbrev twoVertexEmpty (N N' : ConnectedClosedOrientedManifold.{0} 3) :
    MarkedManifoldGraph.{0} where
  Vertex := Bool
  Edge := PEmpty.{1}
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  edgeDecidableEq := inferInstance
  endpoint := fun e => PEmpty.elim e
  vertexManifold := fun b => if b then N' else N
  flag := fun e => PEmpty.elim e
  flag_neighborhood_disjoint := fun _ f => PEmpty.elim f.1.1
  attach := fun e => PEmpty.elim e
  attach_eq := fun e => PEmpty.elim e

theorem not_reachable_twoVertexEmpty_empty (N N' : ConnectedClosedOrientedManifold.{0} 3) :
    ¬ ((twoVertexEmpty N N').processedGraph (∅ : Finset PEmpty.{1})).Reachable false true := by
  rw [show (twoVertexEmpty N N').processedGraph (∅ : Finset PEmpty.{1}) = ⊥ from
    Finset.sup_empty, SimpleGraph.reachable_bot]
  exact Bool.false_ne_true

theorem not_isPartialInvariant_twoVertexEmpty (N N' : ConnectedClosedOrientedManifold.{0} 3)
    (Z : ConnectedClosedOrientedManifold.{0} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{0} 3)) :
    ¬ ∃ P : PartialRealization (twoVertexEmpty N N') ∅, P.IsPartialInvariant Z Vlist := by
  rintro ⟨P, hP⟩
  refine PartialRealization.not_isPartialInvariant_of_not_reachable
    (v := false) (v' := true) P Z Vlist (not_reachable_twoVertexEmpty_empty N N') ?_ ?_ hP
  · exact Classical.choice (nonempty_puncturedCarrier (twoVertexEmpty N N') ∅ false)
  · exact Classical.choice (nonempty_puncturedCarrier (twoVertexEmpty N N') ∅ true)

theorem not_partialStepLaw_twoVertexEmpty (N N' : ConnectedClosedOrientedManifold.{0} 3)
    (Z : ConnectedClosedOrientedManifold.{0} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{0} 3)) :
    ¬ PartialStepLaw (twoVertexEmpty N N') Z Vlist :=
  fun h => not_isPartialInvariant_twoVertexEmpty N N' Z Vlist h.initial

theorem not_isPartialInvariant_twoVertex (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold)
    (Z : ConnectedClosedOrientedManifold.{0} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{0} 3)) :
    ¬ ∃ P : PartialRealization (twoVertex N B B') ∅, P.IsPartialInvariant Z Vlist := by
  rintro ⟨P, hP⟩
  refine PartialRealization.not_isPartialInvariant_of_not_reachable
    (v := false) (v' := true) P Z Vlist ?_ ?_ ?_ hP
  · rw [show (twoVertex N B B').processedGraph ∅ = ⊥ from Finset.sup_empty,
      SimpleGraph.reachable_bot]
    exact Bool.false_ne_true
  · exact Classical.choice (nonempty_puncturedCarrier (twoVertex N B B') ∅ false)
  · exact Classical.choice (nonempty_puncturedCarrier (twoVertex N B B') ∅ true)

theorem not_partialStepLaw_twoVertex (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold)
    (Z : ConnectedClosedOrientedManifold.{0} 3)
    (Vlist : List (ConnectedClosedOrientedManifold.{0} 3)) :
    ¬ PartialStepLaw (twoVertex N B B') Z Vlist :=
  fun h => not_isPartialInvariant_twoVertex N B B' Z Vlist h.initial

end MarkedManifoldGraph

end DifferentialGeometry.Topology

end

noncomputable section

open Bundle Manifold Set Topology TopologicalSpace
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

universe u

private theorem disjoint_sigmaMk_image_of_ne {ι : Type u} {M : ι → Type u} {i i' : ι}
    (h : i ≠ i') (A : Set (M i)) (B : Set (M i')) :
    Disjoint (Sigma.mk i '' A) (Sigma.mk i' '' B) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    hx.elim fun _ ha => hy.elim fun _ hb => h (congrArg Sigma.fst (ha.2.trans hb.2.symm))

private theorem disjoint_sigmaMk_image {ι : Type u} {M : ι → Type u} {i : ι}
    {A B : Set (M i)} (h : Disjoint A B) :
    Disjoint (Sigma.mk i '' A) (Sigma.mk i '' B) :=
  Set.disjoint_left.mpr fun _ hx hy =>
    hx.elim fun _ ha => hy.elim fun _ hb =>
      Set.disjoint_left.mp h ha.1 (sigma_mk_injective (ha.2.trans hb.2.symm) ▸ hb.1)

private theorem disjoint_sigmaMk_image_of_eq {ι : Type u} {M : ι → Type u} {i i' : ι}
    (h : i = i') {A : Set (M i)} {B : Set (M i')} (hd : Disjoint A (h ▸ B)) :
    Disjoint (Sigma.mk i '' A) (Sigma.mk i' '' B) := by
  cases h
  exact disjoint_sigmaMk_image hd

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u

local instance localClosedCellCharted : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2
local instance localClosedCellIsManifold : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

abbrev vertexSum : ClosedOrientedManifold.{u} 3 :=
  closedOrientedUnion fun v => (G.vertexManifold v).toClosedOrientedManifold

theorem vertexSum_carrier :
    (vertexSum G).Carrier = (Σ v, (G.vertexManifold v).Carrier) := rfl

theorem vertexSum_orientation (v : G.Vertex) (y : (G.vertexManifold v).Carrier) :
    (vertexSum G).orientation.orientation (⟨v, y⟩ : Σ w, (G.vertexManifold w).Carrier) =
      (G.vertexManifold v).orientation.orientation y := rfl

def flagMarkedBall (e : G.Edge) : MarkedBall (vertexSum G) where
  ball x := (⟨G.endpoint e false, (G.flag e false).ball x⟩ : (vertexSum G).Carrier)
  ball_embedding :=
    IsSmoothEmbedding.comp_of_smoothBoundary
      (isSmoothEmbedding_sigmaMk
        (M := fun v => (G.vertexManifold v).Carrier)
        (I := 𝓡 3) (n := ∞) (G.endpoint e false))
      (G.flag e false).ball_embedding
  neighborhood := Sigma.mk (G.endpoint e false) '' (G.flag e false).neighborhood
  isOpen_neighborhood :=
    (IsOpenEmbedding.sigmaMk (i := G.endpoint e false)).isOpenMap _ (G.flag e false).isOpen_neighborhood
  range_ball_subset_neighborhood := by
    rintro _ ⟨x, rfl⟩
    exact ⟨(G.flag e false).ball x,
      (G.flag e false).range_ball_subset_neighborhood (mem_range_self x), rfl⟩

theorem flagMarkedBall_ball (e : G.Edge) (x : ClosedCell 3) :
    (flagMarkedBall G e).ball x =
      (⟨G.endpoint e false, (G.flag e false).ball x⟩ : (vertexSum G).Carrier) := rfl

theorem flagMarkedBall_neighborhood (e : G.Edge) :
    (flagMarkedBall G e).neighborhood =
      Sigma.mk (G.endpoint e false) '' (G.flag e false).neighborhood := rfl

theorem flagMarkedBall_neighborhood_disjoint (e e' : G.Edge) (h : e ≠ e') :
    Disjoint (flagMarkedBall G e).neighborhood (flagMarkedBall G e').neighborhood := by
  rw [flagMarkedBall_neighborhood, flagMarkedBall_neighborhood]
  by_cases hv : G.endpoint e false = G.endpoint e' false
  · refine disjoint_sigmaMk_image_of_eq hv ?_
    refine G.flag_neighborhood_disjoint (G.endpoint e false) ⟨(e, false), rfl⟩ ⟨(e', false), hv.symm⟩ ?_
    intro heq
    exact h (Prod.mk.inj (Subtype.ext_iff.mp heq)).1
  · exact disjoint_sigmaMk_image_of_ne hv _ _

end MarkedManifoldGraph

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u

open ClosedOrientedManifold

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

def initialPartialRealization : PartialRealization G ∅ where
  realization := vertexSum G
  vertexPiece v :=
    ⟨fun y => (⟨v, y.1⟩ : (vertexSum G).Carrier),
      continuous_sigmaMk.comp continuous_subtype_val⟩
  cylinderPiece e he := (Finset.notMem_empty e he).elim
  survivingFlag e _ := flagMarkedBall G e
  covers x := Or.inl ⟨x.1,
    ⟨x.2, by rw [removedBallSet_empty]; exact Set.notMem_empty x.2⟩, Sigma.eta x⟩
  survivingFlag_neighborhood_disjoint e e' _ _ hne := flagMarkedBall_neighborhood_disjoint G e e' hne

theorem componentCorrespondence_initialPartialRealization :
    (initialPartialRealization G).componentCorrespondence := by
  intro v v' y y'
  rw [show G.processedGraph ∅ = (⊥ : SimpleGraph G.Vertex) from Finset.sup_empty,
    SimpleGraph.reachable_bot]
  exact connectedComponents_mk_sigmaMk_eq_iff
    (M := fun w => (G.vertexManifold w).Carrier) y.1 y'.1

theorem cylinderComponentCovering_initialPartialRealization :
    (initialPartialRealization G).CylinderComponentCovering :=
  fun x => ⟨x.1, ⟨x.2, by rw [removedBallSet_empty]; exact Set.notMem_empty x.2⟩,
    (congrArg ConnectedComponents.mk (Sigma.eta x)).symm⟩

end MarkedManifoldGraph

def HasSummandComponentDiffeomorph : Prop :=
  ∀ (ι : Type u) [Fintype ι] (M : ι → ClosedOrientedManifold.{u} 3) (i : ι)
    (y : (M i).Carrier),
    Nonempty (OrientedDiffeomorph
      ((closedOrientedUnion M).component
        (ConnectedComponents.mk (⟨i, y⟩ : (closedOrientedUnion M).Carrier))).toClosedOrientedManifold
      ((M i).component (ConnectedComponents.mk y)).toClosedOrientedManifold)

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

theorem hasBlockPresentation_initialPartialRealization (h : HasSummandComponentDiffeomorph.{u})
    (Z : ConnectedClosedOrientedManifold.{u} 3) :
    (initialPartialRealization G).HasBlockPresentation Z := by
  refine ⟨fun _ => 0, fun _ _ _ => rfl, fun v y => ?_⟩
  rw [vertexBlockList_empty, List.replicate_zero, List.append_nil, finiteConnectedSum_singleton]
  obtain ⟨e⟩ := h (G.Vertex) (fun w => (G.vertexManifold w).toClosedOrientedManifold) v y.1
  exact ⟨e.trans (ClosedOrientedManifold.componentOrientedDiffeomorph
    (G.vertexManifold v).toClosedOrientedManifold (ConnectedComponents.mk y.1))⟩

theorem isBlockInvariant_initialPartialRealization (h : HasSummandComponentDiffeomorph.{u})
    (Z : ConnectedClosedOrientedManifold.{u} 3) :
    (initialPartialRealization G).IsBlockInvariant Z :=
  ⟨componentCorrespondence_initialPartialRealization G,
    hasBlockPresentation_initialPartialRealization G h Z,
    cylinderComponentCovering_initialPartialRealization G⟩

theorem exists_initial_of_hasSummandComponentDiffeomorph (h : HasSummandComponentDiffeomorph.{u})
    (Z : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ P : PartialRealization G ∅, P.IsBlockInvariant Z :=
  ⟨initialPartialRealization G, isBlockInvariant_initialPartialRealization G h Z⟩

end MarkedManifoldGraph

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u

namespace MarkedManifoldGraph

variable (G : MarkedManifoldGraph.{u})

theorem hasBlockPresentation_of_blockStepLaw {Z : ConnectedClosedOrientedManifold.{u} 3}
    (h : BlockStepLaw G Z) :
    ∃ P : PartialRealization G ∅, P.HasBlockPresentation Z :=
  h.initial.imp fun _ hP => hP.2.1

theorem isBlockInvariant_iff_hasBlockPresentation {Z : ConnectedClosedOrientedManifold.{u} 3} :
    (initialPartialRealization G).IsBlockInvariant Z ↔
      (initialPartialRealization G).HasBlockPresentation Z :=
  ⟨fun h => h.2.1, fun h => ⟨componentCorrespondence_initialPartialRealization G, h,
    cylinderComponentCovering_initialPartialRealization G⟩⟩

theorem blockStepLaw_of_hasSummandComponentDiffeomorph (h : HasSummandComponentDiffeomorph.{u})
    {Z : ConnectedClosedOrientedManifold.{u} 3}
    (hstep : ∀ (S : Finset G.Edge) (P : PartialRealization G S) (e : G.Edge), e ∉ S →
      P.IsBlockInvariant Z → ∃ P' : PartialRealization G (insert e S), P'.IsBlockInvariant Z) :
    BlockStepLaw G Z :=
  ⟨exists_initial_of_hasSummandComponentDiffeomorph G h Z, hstep⟩

end MarkedManifoldGraph

namespace MarkedManifoldGraph

theorem exists_initial_oneVertex (N : ConnectedClosedOrientedManifold.{u} 3)
    (Z : ConnectedClosedOrientedManifold.{u} 3) :
    ∃ P : PartialRealization (oneVertex N) ∅, P.IsBlockInvariant Z :=
  (oneVertexBlockStepLaw N Z).initial

end MarkedManifoldGraph

end DifferentialGeometry.Topology

namespace DifferentialGeometry.Topology

universe u

namespace MarkedManifoldGraph

theorem exists_initial_of_hasSummandComponentDiffeomorph_twoVertex
    (h : HasSummandComponentDiffeomorph.{0}) (N : ConnectedClosedOrientedManifold.{0} 3)
    (B B' : MarkedBall N.toClosedOrientedManifold)
    (Z : ConnectedClosedOrientedManifold.{0} 3) :
    ∃ P : PartialRealization (twoVertex N B B') ∅, P.IsBlockInvariant Z :=
  exists_initial_of_hasSummandComponentDiffeomorph (twoVertex N B B') h Z

theorem initialPartialRealization_twoVertex_componentCorrespondence
    (N : ConnectedClosedOrientedManifold.{0} 3) (B B' : MarkedBall N.toClosedOrientedManifold) :
    (initialPartialRealization (twoVertex N B B')).componentCorrespondence :=
  componentCorrespondence_initialPartialRealization (twoVertex N B B')

theorem initialPartialRealization_twoVertex_cylinderComponentCovering
    (N : ConnectedClosedOrientedManifold.{0} 3) (B B' : MarkedBall N.toClosedOrientedManifold) :
    (initialPartialRealization (twoVertex N B B')).CylinderComponentCovering :=
  cylinderComponentCovering_initialPartialRealization (twoVertex N B B')

end MarkedManifoldGraph

end DifferentialGeometry.Topology

end
