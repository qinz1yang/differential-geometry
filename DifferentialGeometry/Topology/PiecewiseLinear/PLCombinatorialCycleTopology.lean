/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import DifferentialGeometry.Topology.PiecewiseLinear.CyclicBallUnion
public import DifferentialGeometry.Topology.PiecewiseLinear.IncidentEdges

@[expose] public section

section FaceVertexCycleBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

universe u

variable {Ea : Type} [NormedAddCommGroup Ea] [NormedSpace ℝ Ea] [FiniteDimensional ℝ Ea]
  {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {U : Set M} {𝒦 𝒦' : LocallyFinitePLPieceIn Ea 3 M U}

theorem exists_face_vertex_cycle
    (hsubdiv : IsSubdivision 𝒦'.complex 𝒦.complex) (hmap : 𝒦'.map = 𝒦.map)
    (ends : EdgeIndex 𝒦 𝒦' → VertexIndex 𝒦 𝒦' × VertexIndex 𝒦 𝒦')
    (hends : ∀ e, (e.1 : Set Ea) = ((ends e).1.1 : Set Ea) ∪ ((ends e).2.1 : Set Ea))
    (s : SimplexIndex 𝒦 3) :
    ∃ (n : ℕ) (v : Fin (n + 3) → VertexIndex 𝒦 𝒦'),
      Function.Injective v ∧ (∀ w, Incident w.1 s.1 ↔ ∃ i, v i = w) ∧
      ∀ i j, i ≠ j → ((SimpleGraph.cycleGraph (n + 3)).Adj i j ↔
        ∃ e : EdgeIndex 𝒦 𝒦',
          (v i = (ends e).1 ∧ v j = (ends e).2) ∨
            (v i = (ends e).2 ∧ v j = (ends e).1)) := by
  classical
  set R : Set Ea := ⋃ u ∈ s.1, convexHull ℝ ((s.1.erase u : Finset Ea) : Set Ea)
  have hRs : R ⊆ convexHull ℝ (s.1 : Set Ea) :=
    iUnion₂_subset fun u _ => convexHull_mono (Finset.coe_subset.mpr (Finset.erase_subset u s.1))
  have hs𝒦 : convexHull ℝ (s.1 : Set Ea) ⊆ 𝒦.complex.space :=
    𝒦.complex.convexHull_subset_space s.2.1
  have hsp' : 𝒦'.complex.space = 𝒦.complex.space := hsubdiv.1
  have hRsph : IsPLSphere 1 R := isPLSphere_biUnion_erase s.1 (𝒦.complex.indep s.2.1) s.2.2
  have hL₀ : (restrict 𝒦.complex R).space = R := by
    refine Subset.antisymm (restrict_space_subset _ _) fun x hx => ?_
    obtain ⟨u, hu, hxu⟩ := mem_iUnion₂.mp hx
    have hcard : (s.1.erase u).card = 2 := by rw [Finset.card_erase_of_mem hu, s.2.2]
    exact (restrict 𝒦.complex R).convexHull_subset_space
      ⟨𝒦.complex.down_closed s.2.1 (Finset.erase_subset u s.1) (Finset.card_pos.mp (by omega)),
        subset_iUnion₂ (s := fun u (_ : u ∈ s.1) =>
          convexHull ℝ ((s.1.erase u : Finset Ea) : Set Ea)) u hu⟩ hxu
  set L := restrict 𝒦'.complex R
  have hLsub : IsSubdivision L (restrict 𝒦.complex R) := by
    have := hsubdiv.restrict (restrict 𝒦.complex R) (restrict_faces_subset _ _)
    rwa [hL₀] at this
  have hLsp : L.space = R := hLsub.1.trans hL₀
  have hRc : IsCompact R := hRsph.isPolyhedron.isCompact
  have hLfin : L.faces.Finite := by
    refine (𝒦'.finite_faces_inter_of_isCompact hRc ((hRs.trans hs𝒦).trans hsp'.ge)).subset ?_
    rintro σ ⟨hσ, hσR⟩
    obtain ⟨q, hq⟩ := 𝒦'.complex.nonempty_of_mem_faces hσ
    exact ⟨hσ, q, subset_convexHull ℝ _ (Finset.mem_coe.mpr hq),
      hσR (subset_convexHull ℝ _ (Finset.mem_coe.mpr hq))⟩
  have : Finite L.faces := hLfin.to_subtype
  have hLman : IsCombinatorialManifold 1 L :=
    IsPLSphere.isCombinatorialManifold (n := 0) (by rw [hLsp]; exact hRsph)
  have hLconn : (SimplicialComplex.edgeGraph L).Connected :=
    edgeGraph_connected_of_isConnected_space L (by rw [hLsp]; exact hRsph.isConnected)
  let _ : Fintype L.vertices := (SimplicialComplex.finite_vertices L).fintype
  have hdeg : ∀ v, ((SimplicialComplex.edgeGraph L).neighborSet v).ncard = 2 :=
    ncard_neighborSet_edgeGraph_eq_two hLman
  have hgraphR : ∀ x ∈ R, 𝒦'.map x ∈ graphSkeletonSpace 𝒦 := fun x hx => by
    rw [hmap]
    exact map_mem_graphSkeletonSpace_of_mem_biUnion_convexHull_erase s hx
  have hRof : ∀ σ : Finset Ea, σ ∈ 𝒦'.complex.faces →
      simplexBody 𝒦' σ ⊆ graphSkeletonSpace 𝒦 → (σ : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea) →
        convexHull ℝ (σ : Set Ea) ⊆ R := by
    intro σ hσ hσg hσs y hy
    have hy𝒦 : y ∈ 𝒦.complex.space := hsp'.le (𝒦'.complex.convexHull_subset_space hσ hy)
    have hys : y ∈ convexHull ℝ (s.1 : Set Ea) := convexHull_min hσs (convex_convexHull ℝ _) hy
    have hyg : 𝒦.map y ∈ graphSkeletonSpace 𝒦 := by
      rw [← hmap]
      exact hσg ⟨y, hy, rfl⟩
    exact mem_biUnion_convexHull_erase_of_map_mem_graphSkeletonSpace s hy𝒦 hys hyg
  have hvR : ∀ v : L.vertices, (v : Ea) ∈ R := fun v =>
    v.2.2 (subset_convexHull ℝ _ (by simp))
  let wv : L.vertices → VertexIndex 𝒦 𝒦' := fun v =>
    ⟨{(v : Ea)}, v.2.1, Finset.card_singleton _, by
      rintro _ ⟨y, hy, rfl⟩
      exact hgraphR y (v.2.2 hy)⟩
  have hwv : ∀ v : L.vertices, (wv v).1 = {(v : Ea)} := fun _ => rfl
  have hwvinj : Function.Injective wv := by
    intro v v' hvv
    have h1 := congrArg Subtype.val hvv
    rw [hwv, hwv, Finset.singleton_inj] at h1
    exact Subtype.ext h1
  have hwvinc : ∀ v : L.vertices, Incident (wv v).1 s.1 := by
    intro v
    change ((({(v : Ea)} : Finset Ea)) : Set Ea) ⊆ convexHull ℝ (s.1 : Set Ea)
    rw [Finset.coe_singleton, singleton_subset_iff]
    exact hRs (hvR v)
  have hwvsurj : ∀ w : VertexIndex 𝒦 𝒦', Incident w.1 s.1 →
      ∃ v : L.vertices, wv v = w := by
    intro w hw
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp w.2.2.1
    have haR : convexHull ℝ (({a} : Finset Ea) : Set Ea) ⊆ R := by
      rw [← ha]
      exact hRof w.1 w.2.1 w.2.2.2 hw
    have haL : ({a} : Finset Ea) ∈ L.faces := ⟨ha ▸ w.2.1, haR⟩
    exact ⟨⟨a, haL⟩, Subtype.ext ha.symm⟩
  have hadj : ∀ v v' : L.vertices, v ≠ v' →
      ((SimplicialComplex.edgeGraph L).Adj v v' ↔
        ∃ e : EdgeIndex 𝒦 𝒦',
          (wv v = (ends e).1 ∧ wv v' = (ends e).2) ∨
            (wv v = (ends e).2 ∧ wv v' = (ends e).1)) := by
    intro v v' hvv
    have hww : wv v ≠ wv v' := fun he => hvv (hwvinj he)
    constructor
    · rintro ⟨-, hvL⟩
      have hcard : ({(v : Ea), (v' : Ea)} : Finset Ea).card = 2 :=
        Finset.card_pair fun he => hvv (Subtype.ext he)
      let e : EdgeIndex 𝒦 𝒦' :=
        ⟨{(v : Ea), (v' : Ea)}, hvL.1, hcard, by
          rintro _ ⟨y, hy, rfl⟩
          exact hgraphR y (hvL.2 hy)⟩
      have hve : (wv v).1 ⊆ e.1 := by
        change ({(v : Ea)} : Finset Ea) ⊆ {(v : Ea), (v' : Ea)}
        simp
      have hv'e : (wv v').1 ⊆ e.1 := by
        change ({(v' : Ea)} : Finset Ea) ⊆ {(v : Ea), (v' : Ea)}
        simp
      have h₁ := eq_or_eq_of_vertexIndex_subset e (hends e) hve
      have h₂ := eq_or_eq_of_vertexIndex_subset e (hends e) hv'e
      refine ⟨e, ?_⟩
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
      · exact (hww (h₁.trans h₂.symm)).elim
      · exact Or.inl ⟨h₁, h₂⟩
      · exact Or.inr ⟨h₁, h₂⟩
      · exact (hww (h₁.trans h₂.symm)).elim
    · rintro ⟨e, he⟩
      have hew : (e.1 : Set Ea) = ((wv v).1 : Set Ea) ∪ ((wv v').1 : Set Ea) := by
        rcases he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₁, h₂]
          exact hends e
        · rw [h₁, h₂, union_comm]
          exact hends e
      have hepair : e.1 = {(v : Ea), (v' : Ea)} := by
        apply Finset.coe_injective
        rw [hew, hwv, hwv]
        simp [Set.pair_comm]
      refine ⟨hvv, ?_⟩
      rw [← hepair]
      refine ⟨e.2.1, hRof e.1 e.2.1 e.2.2.2 ?_⟩
      rw [hepair, Finset.coe_pair]
      exact insert_subset_iff.mpr ⟨hRs (hvR v), singleton_subset_iff.mpr (hRs (hvR v'))⟩
  obtain ⟨g⟩ := (SimplicialComplex.edgeGraph L).exists_cycleGraphIsoOfConnectedDegreeTwo hLconn hdeg
  have h3 := (SimplicialComplex.edgeGraph L).three_le_card_of_connected_degree_two hLconn hdeg
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card L.vertices = m + 3 :=
    ⟨Fintype.card L.vertices - 3, by omega⟩
  rw [hm] at g
  refine ⟨m, fun i => wv (g i), hwvinj.comp g.injective, ?_, ?_⟩
  · intro w
    constructor
    · intro hw
      obtain ⟨v, hv⟩ := hwvsurj w hw
      obtain ⟨i, rfl⟩ := g.surjective v
      exact ⟨i, hv⟩
    · rintro ⟨i, rfl⟩
      exact hwvinc (g i)
  · intro i j hij
    rw [← g.map_adj_iff]
    exact hadj (g i) (g j) (fun he => hij (g.injective he))

end DifferentialGeometry.Topology.PiecewiseLinear

end FaceVertexCycleBody

section DualCutCells_SolidTorusNecklaceBody

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private def ballIntersectionGraph {n : ℕ} (B : Fin n → Set E3) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (B i ∩ B j).Nonempty
  symm := ⟨by
    rintro i j ⟨hij, hne⟩
    exact ⟨hij.symm, by rwa [Set.inter_comm]⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1 rfl⟩

private theorem ballIntersectionGraph_preconnected {n : ℕ} (B : Fin n → Set E3)
    (hB : ∀ i, IsPLBall 3 (B i)) (hconn : IsConnected (⋃ i, B i)) :
    (ballIntersectionGraph B).Preconnected := by
  classical
  have hclosed (i : Fin n) : IsClosed (B i) := (hB i).isPolyhedron.isClosed
  intro i j
  by_contra hnot
  let S : Set (Fin n) := {k | (ballIntersectionGraph B).Reachable i k}
  have hiS : i ∈ S := SimpleGraph.Reachable.refl i
  have hjS : j ∉ S := hnot
  let U : Set E3 := ⋃ k ∈ S, B k
  let V : Set E3 := ⋃ k ∈ Sᶜ, B k
  have hUclosed : IsClosed U :=
    (Set.toFinite S).isClosed_biUnion fun k _ => hclosed k
  have hVclosed : IsClosed V :=
    (Set.toFinite Sᶜ).isClosed_biUnion fun k _ => hclosed k
  have hcover : (⋃ k, B k) ⊆ U ∪ V := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases hkS : k ∈ S
    · exact Or.inl (mem_iUnion₂.mpr ⟨k, hkS, hk⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨k, hkS, hk⟩)
  have hdisj : (⋃ k, B k) ∩ (U ∩ V) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨-, hxU, hxV⟩
    obtain ⟨k, hkS, hxk⟩ := mem_iUnion₂.mp hxU
    obtain ⟨l, hlS, hxl⟩ := mem_iUnion₂.mp hxV
    by_cases hkl : k = l
    · exact hlS (hkl ▸ hkS)
    · exact hlS (hkS.trans (SimpleGraph.Adj.reachable
        (show (ballIntersectionGraph B).Adj k l from ⟨hkl, ⟨x, hxk, hxl⟩⟩)))
  have hUne : ((⋃ k, B k) ∩ U).Nonempty := by
    obtain ⟨x, hx⟩ := (hB i).nonempty
    exact ⟨x, mem_iUnion.mpr ⟨i, hx⟩, mem_iUnion₂.mpr ⟨i, hiS, hx⟩⟩
  have hVne : ((⋃ k, B k) ∩ V).Nonempty := by
    obtain ⟨x, hx⟩ := (hB j).nonempty
    exact ⟨x, mem_iUnion.mpr ⟨j, hx⟩, mem_iUnion₂.mpr ⟨j, hjS, hx⟩⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn.isPreconnected
      U V hUclosed hVclosed hcover hdisj with hU | hV
  · obtain ⟨x, hx, hxV⟩ := hVne
    exact (Set.eq_empty_iff_forall_notMem.mp hdisj) x ⟨hx, ⟨hU hx, hxV⟩⟩
  · obtain ⟨x, hx, hxU⟩ := hUne
    exact (Set.eq_empty_iff_forall_notMem.mp hdisj) x ⟨hx, ⟨hxU, hV hx⟩⟩


private theorem ballIntersectionGraph_connected {n : ℕ} (B : Fin n → Set E3)
    (hB : ∀ i, IsPLBall 3 (B i)) (hconn : IsConnected (⋃ i, B i)) :
    (ballIntersectionGraph B).Connected := by
  have hpre : (ballIntersectionGraph B).Preconnected :=
    ballIntersectionGraph_preconnected B hB hconn
  have hne : Nonempty (Fin n) := by
    obtain ⟨x, hx⟩ := hconn.nonempty
    obtain ⟨i, -⟩ := mem_iUnion.mp hx
    exact ⟨i⟩
  exact { preconnected := hpre, nonempty := hne }

private theorem ballIntersectionGraph_neighborSet_ncard {n : ℕ} {B : Fin n → Set E3}
    (hdeg : ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (B i ∩ B j).Nonempty ∧
      (B i ∩ B k).Nonempty ∧
      ∀ l, (B i ∩ B l).Nonempty → l = i ∨ l = j ∨ l = k) (i : Fin n) :
    ((ballIntersectionGraph B).neighborSet i).ncard = 2 := by
  classical
  obtain ⟨j, k, hji, hki, hjk, hneij, hneik, hcover⟩ := hdeg i
  have hset : (ballIntersectionGraph B).neighborSet i = {j, k} := by
    ext l
    constructor
    · intro hl
      change (ballIntersectionGraph B).Adj i l at hl
      have hl' : i ≠ l ∧ (B i ∩ B l).Nonempty := by
        simpa only [ballIntersectionGraph] using hl
      rcases hcover l hl'.2 with rfl | hlj | hlk
      · exact (hl'.1 rfl).elim
      · simp only [hlj, mem_insert_iff, mem_singleton_iff, true_or]
      · simp only [hlk, mem_insert_iff, mem_singleton_iff, or_true]
    · intro hl
      simp only [mem_insert_iff, mem_singleton_iff] at hl
      rcases hl with rfl | rfl
      · exact ⟨hji.symm, hneij⟩
      · exact ⟨hki.symm, hneik⟩
  rw [hset]
  exact Set.ncard_pair hjk

theorem exists_cycle_equiv_of_connected_ballIntersections {n : ℕ} {B : Fin n → Set E3}
    (hB : ∀ i, IsPLBall 3 (B i))
    (hdeg : ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (B i ∩ B j).Nonempty ∧
      (B i ∩ B k).Nonempty ∧
      ∀ l, (B i ∩ B l).Nonempty → l = i ∨ l = j ∨ l = k)
    (hconn : IsConnected (⋃ i, B i)) :
    ∃ σ : Fin n ≃ Fin n, ∀ i j, i ≠ j →
      ((B (σ i) ∩ B (σ j)).Nonempty ↔ (SimpleGraph.cycleGraph n).Adj i j) := by
  classical
  let G := ballIntersectionGraph B
  have hGconn : G.Connected := ballIntersectionGraph_connected B hB hconn
  have hdegree (i : Fin n) : (G.neighborSet i).ncard = 2 :=
    ballIntersectionGraph_neighborSet_ncard hdeg i
  obtain ⟨g⟩ := G.exists_cycleGraphIsoOfConnectedDegreeTwo hGconn hdegree
  rw [Fintype.card_fin] at g
  let e : SimpleGraph.cycleGraph n ≃g G := g
  refine ⟨e.toEquiv, ?_⟩
  intro i j hij
  constructor
  · intro hne
    exact e.map_adj_iff.mp ⟨fun h => hij (e.injective h), hne⟩
  · intro hadj
    exact (e.map_adj_iff.mpr hadj).2

theorem isCombinatorialSolidTorus_iUnion_of_ballCycle {n : ℕ} {B : Fin n → Set E3}
    (hB : ∀ i, IsPLBall 3 (B i))
    (hinter : ∀ i j, i ≠ j → IsPLBall 2 (B i ∩ B j) ∨ Disjoint (B i) (B j))
    (htriple : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → B i ∩ B j ∩ B k = ∅)
    (hdeg : ∀ i, ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ (B i ∩ B j).Nonempty ∧
      (B i ∩ B k).Nonempty ∧
      ∀ l, (B i ∩ B l).Nonempty → l = i ∨ l = j ∨ l = k)
    (hconn : IsConnected (⋃ i, B i)) :
    ∃ σ : Fin n ≃ Fin n, IsCombinatorialSolidTorus (⋃ i, B i) ∧
      ∀ i j, i ≠ j → ((B (σ i) ∩ B (σ j)).Nonempty ↔
        (SimpleGraph.cycleGraph n).Adj i j) := by
  classical
  obtain ⟨σ, hσ⟩ := exists_cycle_equiv_of_connected_ballIntersections hB hdeg hconn
  have hn : 3 ≤ n := by
    simpa [Fintype.card_fin] using
      (ballIntersectionGraph B).three_le_card_of_connected_degree_two
        (ballIntersectionGraph_connected B hB hconn)
        (fun i => ballIntersectionGraph_neighborSet_ncard hdeg i)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  let C : Fin (m + 3) → Set E3 := fun i => B (σ i)
  have hC : ∀ i, IsPLBall 3 (C i) := fun i => hB (σ i)
  have hnext : ∀ i j, (SimpleGraph.cycleGraph (m + 3)).Adj i j →
      IsPLBall 2 (C i ∩ C j) := by
    intro i j hij
    have hnon : (C i ∩ C j).Nonempty := (hσ i j (SimpleGraph.Adj.ne hij)).mpr hij
    rcases hinter (σ i) (σ j) (fun h => (SimpleGraph.Adj.ne hij) (σ.injective h)) with h | h
    · exact h
    · obtain ⟨x, hxi, hxj⟩ := hnon
      exact (Set.disjoint_left.mp h hxi hxj).elim
  have hdis : ∀ i j, i ≠ j → ¬(SimpleGraph.cycleGraph (m + 3)).Adj i j →
      Disjoint (C i) (C j) := by
    intro i j hij hnot
    exact Set.disjoint_left.mpr fun x hxi hxj =>
      hnot ((hσ i j hij).mp ⟨x, hxi, hxj⟩)
  have htriple' : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      C i ∩ C j ∩ C k = ∅ := by
    intro i j k hij hik hjk
    exact htriple (σ i) (σ j) (σ k)
      (fun h => hij (σ.injective h)) (fun h => hik (σ.injective h))
      (fun h => hjk (σ.injective h))
  have hsolid : IsCombinatorialSolidTorus (⋃ i, C i) :=
    isCombinatorialSolidTorus_iUnion_of_cycle C hC hnext hdis htriple'
  have hunion : (⋃ i, C i) = ⋃ i, B i := σ.surjective.iUnion_comp B
  exact ⟨σ, hunion ▸ hsolid, hσ⟩

end DifferentialGeometry.Topology.PiecewiseLinear

end DualCutCells_SolidTorusNecklaceBody
