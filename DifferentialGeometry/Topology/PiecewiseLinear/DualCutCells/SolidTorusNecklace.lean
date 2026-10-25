/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.CyclicBallUnion
import DifferentialGeometry.Topology.PiecewiseLinear.OneManifoldClassification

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
