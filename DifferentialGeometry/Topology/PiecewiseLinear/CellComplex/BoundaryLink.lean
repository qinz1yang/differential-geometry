/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonCircleParametrization

open Set

namespace DifferentialGeometry.Topology.PiecewiseLinear

theorem exists_boundaryLink_cycle
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hdim : Module.finrank ℝ E = 3) (hK : IsCombinatorialManifoldWithBoundary 3 K) {u : E}
    (huK : ({u} : Finset E) ∈ K.faces) (hub : u ∈ frontier K.space) :
    ∃ (m : ℕ) (v : Fin (m + 2) → E), 1 ≤ m ∧ Function.Injective v ∧ (∀ k, v k ≠ u) ∧
      (∀ k, ∃ τ ∈ K.faces, convexHull ℝ (τ : Set E) ⊆ frontier K.space ∧ u ∈ τ ∧
        v (k - 1) ∈ τ ∧ v k ∈ τ) ∧
      (∀ τ ∈ K.faces, convexHull ℝ (τ : Set E) ⊆ frontier K.space → τ.card = 3 → u ∈ τ →
        ∃ k, v (k - 1) ∈ τ ∧ v k ∈ τ) ∧
      ∀ z : E, z ≠ u → ∀ τ ∈ K.faces, convexHull ℝ (τ : Set E) ⊆ frontier K.space →
        u ∈ τ → z ∈ τ → ∃ k, z = v k := by
  let _ : DecidableEq E := Classical.decEq E
  let _ : Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hfr : frontier K.space = (boundaryComplex 3 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (n := 2) (by simpa using hdim) K hK
  have hLK := boundaryComplex_faces_subset 3 K
  have hL : IsCombinatorialManifold 2 (boundaryComplex 3 K) :=
    isCombinatorialManifold_boundaryComplex (n := 2) K hK
  have hLb : ∀ s ∈ (boundaryComplex 3 K).faces,
      convexHull ℝ (s : Set E) ⊆ frontier K.space := fun s hs => by
    rw [hfr]
    exact (boundaryComplex 3 K).convexHull_subset_space hs
  have hbL : ∀ s ∈ K.faces, convexHull ℝ (s : Set E) ⊆ frontier K.space →
      s ∈ (boundaryComplex 3 K).faces := fun s hs hsb =>
    mem_faces_of_mem_openSimplex_of_mem_space hLK hs
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces hs))
      (by rw [← hfr]; exact hsb (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs)))
  have huL : ({u} : Finset E) ∈ (boundaryComplex 3 K).faces := hbL _ huK (by
    rw [Finset.coe_singleton, convexHull_singleton, singleton_subset_iff]
    exact hub)
  let Lk := SimplicialComplex.geometricLink (boundaryComplex 3 K) {u}
  let _ : Finite Lk.faces := ((boundaryComplex_faces_finite 3 K).subset
    (geometricLink_faces_subset (boundaryComplex 3 K) {u})).to_subtype
  have hmemLk : ∀ t : Finset E, t ∈ Lk.faces ↔
      t.Nonempty ∧ Disjoint {u} t ∧ {u} ∪ t ∈ (boundaryComplex 3 K).faces := fun t =>
    mem_geometricLink_faces_iff (boundaryComplex 3 K)
  have hsphere : IsPLSphere 1 Lk.space := hL u huL
  have hLk1 : IsCombinatorialManifold 1 Lk := by
    rw [isCombinatorialManifold_one_iff]
    refine ⟨fun s hs => ?_, fun v hv => ?_⟩
    · obtain ⟨-, hdisj, hU⟩ := (hmemLk s).mp hs
      have h1 := hL.card_le (boundaryComplex 3 K) hU
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at h1
      omega
    · obtain ⟨-, hdisj, hU⟩ := (hmemLk {v}).mp hv
      have hcard : ({u} ∪ {v} : Finset E).card = 1 + 1 := by
        rw [Finset.card_union_of_disjoint hdisj]
        simp
      obtain ⟨a, b, hab, hset⟩ := hL.codimension_one_cofaces (boundaryComplex 3 K) hU hcard
      refine ⟨a, b, hab, ?_⟩
      rw [← hset]
      ext x
      simp only [mem_ofPred_eq]
      have heq : ({u} ∪ {v, x} : Finset E) = insert x ({u} ∪ {v}) := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
      constructor
      · rintro ⟨hxv, hx⟩
        obtain ⟨-, hdx, hUx⟩ := (hmemLk {v, x}).mp hx
        refine ⟨fun hx' => ?_, by rw [← heq]; exact hUx⟩
        rcases Finset.mem_union.mp hx' with h | h
        · exact Finset.disjoint_left.mp hdx h (by simp)
        · exact hxv (Finset.mem_singleton.mp h)
      · rintro ⟨hx', hx⟩
        refine ⟨fun h => hx' (Finset.mem_union_right _ (by rw [h]; simp)), ?_⟩
        refine (hmemLk {v, x}).mpr ⟨Finset.insert_nonempty _ _, ?_, by rw [heq]; exact hx⟩
        rw [Finset.disjoint_singleton_left]
        intro hu
        rcases Finset.mem_insert.mp hu with h | h
        · exact Finset.disjoint_singleton_left.mp hdisj (by rw [← h]; simp)
        · exact hx' (Finset.mem_union_left _ (by rw [Finset.mem_singleton.mp h]; simp))
  let _ : Fintype Lk.vertices := (SimplicialComplex.finite_vertices Lk).fintype
  have hconn := edgeGraph_connected_of_isConnected_space Lk hsphere.isConnected
  have hdeg := ncard_neighborSet_edgeGraph_eq_two hLk1
  obtain ⟨g⟩ := (SimplicialComplex.edgeGraph Lk).exists_cycleGraphIsoOfConnectedDegreeTwo hconn hdeg
  have h3 := (SimplicialComplex.edgeGraph Lk).three_le_card_of_connected_degree_two hconn hdeg
  generalize Fintype.card Lk.vertices = N at g h3
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  have hvert : ∀ k : Fin (m + 2), ({(g k : E)} : Finset E) ∈ Lk.faces := fun k => (g k).2
  have hvu : ∀ k : Fin (m + 2), (g k : E) ≠ u := fun k h => by
    obtain ⟨-, hdisj, -⟩ := (hmemLk _).mp (hvert k)
    exact Finset.disjoint_singleton.mp hdisj h.symm
  have hadj : ∀ k l : Fin (m + 2), (SimplicialComplex.edgeGraph Lk).Adj (g k) (g l) ↔
      k - l = 1 ∨ l - k = 1 := fun k l => by
    rw [g.map_adj_iff]
    exact SimpleGraph.cycleGraph_adj
  refine ⟨m, fun k => (g k : E), by omega, fun k l h => g.injective (Subtype.ext h), hvu,
    fun k => ?_, fun τ hτ hτb hτ3 huτ => ?_, fun z hzu τ hτ hτb huτ hzτ => ?_⟩
  · obtain ⟨-, -, hU⟩ := (hmemLk _).mp ((hadj (k - 1) k).mpr (Or.inr (sub_sub_cancel k 1))).2
    refine ⟨_, hLK hU, hLb _ hU, Finset.mem_union_left _ (Finset.mem_singleton_self u),
      Finset.mem_union_right _ (Finset.mem_insert_self _ _),
      Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  · have hτL := hbL τ hτ hτb
    have hcardt : (τ.erase u).card = 2 := by
      rw [Finset.card_erase_of_mem huτ, hτ3]
    obtain ⟨a, b, hab, hteq⟩ := Finset.card_eq_two.mp hcardt
    have htLk : ({a, b} : Finset E) ∈ Lk.faces := by
      rw [← hteq]
      refine (hmemLk _).mpr ⟨?_, ?_, ?_⟩
      · rw [hteq]
        exact Finset.insert_nonempty _ _
      · rw [Finset.disjoint_singleton_left]
        exact Finset.notMem_erase u τ
      · rw [← Finset.insert_eq, Finset.insert_erase huτ]
        exact hτL
    have haτ : a ∈ τ := Finset.mem_of_mem_erase (by rw [hteq]; simp)
    have hbτ : b ∈ τ := Finset.mem_of_mem_erase (by rw [hteq]; simp)
    have ha : ({a} : Finset E) ∈ Lk.faces := Lk.down_closed htLk (by simp)
      (Finset.singleton_nonempty a)
    have hb : ({b} : Finset E) ∈ Lk.faces := Lk.down_closed htLk (by simp)
      (Finset.singleton_nonempty b)
    obtain ⟨ka, hka⟩ := g.surjective ⟨a, ha⟩
    obtain ⟨kb, hkb⟩ := g.surjective ⟨b, hb⟩
    have hga : (g ka : E) = a := by rw [hka]
    have hgb : (g kb : E) = b := by rw [hkb]
    have hadjab : (SimplicialComplex.edgeGraph Lk).Adj (g ka) (g kb) := by
      rw [hka, hkb]
      exact ⟨fun h => hab (congrArg Subtype.val h), htLk⟩
    rcases (hadj ka kb).mp hadjab with h | h
    · refine ⟨ka, ?_, by change (g ka : E) ∈ τ; rw [hga]; exact haτ⟩
      have hkb' : kb = ka - 1 := by rw [← h, sub_sub_cancel]
      change (g (ka - 1) : E) ∈ τ
      rw [← hkb', hgb]
      exact hbτ
    · refine ⟨kb, ?_, by change (g kb : E) ∈ τ; rw [hgb]; exact hbτ⟩
      have hka' : ka = kb - 1 := by rw [← h, sub_sub_cancel]
      change (g (kb - 1) : E) ∈ τ
      rw [← hka', hga]
      exact haτ
  · have hτL := hbL τ hτ hτb
    have hzLk : ({z} : Finset E) ∈ Lk.faces := by
      refine (hmemLk _).mpr ⟨Finset.singleton_nonempty z, Finset.disjoint_singleton.mpr hzu.symm,
        (boundaryComplex 3 K).down_closed hτL ?_
          ⟨u, Finset.mem_union_left _ (Finset.mem_singleton_self u)⟩⟩
      intro q hq
      rcases Finset.mem_union.mp hq with hq | hq
      · rw [Finset.mem_singleton.mp hq]
        exact huτ
      · rw [Finset.mem_singleton.mp hq]
        exact hzτ
    obtain ⟨k, hk⟩ := g.surjective ⟨z, hzLk⟩
    exact ⟨k, by change z = (g k : E); rw [hk]⟩
end DifferentialGeometry.Topology.PiecewiseLinear
