/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DifferentialGeometry contributors
-/
module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.LocalAtTarget
public import DifferentialGeometry.Topology.PiecewiseLinear.FreeFaceArc
public import DifferentialGeometry.Topology.Connected.FinitePartition
public import DifferentialGeometry.Topology.PiecewiseLinear.PLBall

@[expose] public section

open Set Topology

namespace DifferentialGeometry.Topology.PiecewiseLinear

local notation "E3" => EuclideanSpace ℝ (Fin 3)

open Classical in
theorem IsTube.interior_dualCell_disjoint_splitDisk
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {v : E3} (hv : v ∈ K.vertices)
    {e : Finset E3} (he : e ∈ K.faces) (hc : e.card = 2) :
    Disjoint (interior (C v)) (D e) := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
  have ha : a ∈ K.vertices :=
    K.down_closed he (Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self a {b})) (Finset.singleton_nonempty a)
  have hDa : D {a, b} ⊆ C a :=
    (ht.splitDisk_subset_frontier ha he (Finset.card_pair hab)
      (Finset.mem_insert_self a {b})).trans
      (ht.dualBall a ha).isPolyhedron.isClosed.frontier_subset
  apply disjoint_left.mpr
  intro x hxint hxD
  have hfr : x ∈ frontier (C v) := by
    by_cases hva : v = a
    · subst v
      exact ht.splitDisk_subset_frontier ha he (Finset.card_pair hab)
        (Finset.mem_insert_self a {b}) hxD
    · exact ht.dualCell_inter_subset_frontier hv ha hva
        ⟨interior_subset hxint, hDa hxD⟩
  exact disjoint_left.mp disjoint_interior_frontier hxint hfr

open Classical in
theorem IsTube.connected_dualCell_sdiff_splitDisks
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {v : E3} (hv : v ∈ K.vertices) :
    IsConnected (C v \
      ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e) ∧
    closure (C v \
      ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e) = C v := by
  let E : Set E3 :=
    ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e
  have hDE : E ∩ C v ⊆ frontier (C v) := by
    intro x hx
    refine ⟨subset_closure hx.2, ?_⟩
    intro hxint
    obtain ⟨e, ⟨he, hc⟩, hxe⟩ := mem_iUnion₂.mp hx.1
    exact disjoint_left.mp (ht.interior_dualCell_disjoint_splitDisk hv he hc) hxint hxe
  have hdim : Module.finrank ℝ E3 = 2 + 1 := by
    simp
  have h := IsPLBall.isConnected_sdiff_of_subset_frontier (n := 2) hdim
    (ht.dualBall v hv) hDE
  rw [Set.sdiff_inter_self_eq_sdiff] at h
  simpa [E] using h
open Classical in
theorem IsTube.vertex_notMem_splitDisk
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {v : E3} (hv : v ∈ K.vertices)
    {e : Finset E3} (he : e ∈ K.faces) (hc : e.card = 2) :
    v ∉ D e := by
  have hcent : v ≠ e.centroid ℝ id := by
    intro h
    have hx : e.centroid ℝ id ∈ convexHull ℝ (({v} : Finset E3) : Set E3) := by
      rw [← h]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_singleton_self v))
    have hsub := face_subset_of_mem_openSimplex_of_mem_convexHull K he hv
      (centroid_mem_openSimplex (K.nonempty_of_mem_faces he)) hx
    have hle := Finset.card_le_card hsub
    rw [hc, Finset.card_singleton] at hle
    omega
  intro hvD
  have hmem : v ∈ D e ∩ K.space :=
    ⟨hvD, Geometry.SimplicialComplex.vertices_subset_space hv⟩
  rw [ht.splitMidpoint he hc] at hmem
  exact hcent (mem_singleton_iff.mp hmem)

open Classical in
theorem IsTube.dualCell_inter_subset_splitDisks
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {u v : E3}
    (hu : u ∈ K.vertices) (hv : v ∈ K.vertices) (huv : u ≠ v) :
    C u ∩ C v ⊆
      ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e := by
  intro x hx
  by_cases he : ({u, v} : Finset E3) ∈ K.faces
  · rw [ht.interEdge hu hv huv he] at hx
    exact mem_iUnion₂.mpr ⟨{u, v}, ⟨he, Finset.card_pair huv⟩, hx⟩
  · rw [ht.interNonEdge hu hv huv he] at hx
    simp at hx

open Classical in
theorem IsTube.connectedComponentIn_splitDisk_complement
    {K : Geometry.SimplicialComplex ℝ E3} {N N' : Set E3}
    {C : E3 → Set E3} {D Dbd : Finset E3 → Set E3} {h : E3 → E3}
    (ht : IsTube K N C D Dbd h N') {v : E3} (hv : v ∈ K.vertices) :
    connectedComponentIn
      (N \ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e) v =
        C v \ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e ∧
    closure (connectedComponentIn
      (N \ ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e) v) = C v := by
  let E : Set E3 :=
    ⋃ e ∈ {e : Finset E3 | e ∈ K.faces ∧ e.card = 2}, D e
  let X : Set E3 := N \ E
  let _ : Finite K.vertices := ht.finite_vertices.to_subtype
  let P : K.vertices → Set E3 := fun w => C w
  have hcover : X = ⋃ w : K.vertices, P w ∩ X := by
    ext x
    constructor
    · intro hx
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp (ht.unionEq ▸ hx.1)
      exact mem_iUnion.mpr ⟨⟨w, hw⟩, hxw, hx⟩
    · intro hx
      obtain ⟨w, hw⟩ := mem_iUnion.mp hx
      exact hw.2
  have hclosed : ∀ w : K.vertices, IsClosed (P w) :=
    fun w => (ht.dualBall w w.property).isPolyhedron.isClosed
  have hdisj : ∀ w z : K.vertices, w ≠ z →
      Disjoint (P w ∩ X) (P z ∩ X) := by
    intro w z hwz
    apply disjoint_left.mpr
    intro x hxw hxz
    have hxE : x ∈ E :=
      ht.dualCell_inter_subset_splitDisks w.property z.property
        (fun h => hwz (Subtype.ext h)) ⟨hxw.1, hxz.1⟩
    exact hxw.2.2 hxE
  have hconn : ∀ w : K.vertices, IsConnected (P w ∩ X) := by
    intro w
    have heq : P w ∩ X = C w \ E := by
      ext x
      constructor
      · rintro ⟨hxC, hxX⟩
        exact ⟨hxC, hxX.2⟩
      · rintro ⟨hxC, hxE⟩
        exact ⟨hxC, ⟨ht.dualCell_subset w.property hxC, hxE⟩⟩
    rw [heq]
    exact (ht.connected_dualCell_sdiff_splitDisks w.property).1
  have hvX : v ∈ X := by
    refine ⟨ht.dualCell_subset hv (ht.mem_dualCell hv), ?_⟩
    rintro hvE
    obtain ⟨e, ⟨he, hc⟩, hve⟩ := mem_iUnion₂.mp hvE
    exact ht.vertex_notMem_splitDisk hv he hc hve
  have hvP : v ∈ P ⟨v, hv⟩ ∩ X := ⟨ht.mem_dualCell hv, hvX⟩
  have hcomp := DifferentialGeometry.Topology.connectedComponentIn_eq_of_finite_closed_partition
    hcover hclosed hdisj hconn ⟨v, hv⟩ hvP
  have heq : P ⟨v, hv⟩ ∩ X = C v \ E := by
    ext x
    constructor
    · rintro ⟨hxC, hxX⟩
      exact ⟨hxC, hxX.2⟩
    · rintro ⟨hxC, hxE⟩
      exact ⟨hxC, ⟨ht.dualCell_subset hv hxC, hxE⟩⟩
  rw [heq] at hcomp
  exact ⟨hcomp, by rw [hcomp]; exact
    (ht.connected_dualCell_sdiff_splitDisks hv).2⟩

end DifferentialGeometry.Topology.PiecewiseLinear
